"""Independent arithmetic and consistency checks for the calibration, screen and observed outputs."""
from common import *
from collections import Counter
from scipy.stats import binomtest
from PIL import Image
import scipy
import matplotlib
import platform
from rules import Design
print('Environment',sys.executable,platform.python_version(),'numpy',np.__version__,'scipy',scipy.__version__,'matplotlib',matplotlib.__version__)
print('nice',os.nice(0),'BLAS',os.environ.get('OPENBLAS_NUM_THREADS'),'OMP',os.environ.get('OMP_NUM_THREADS'),'input SHA256',hashlib.sha256(DATA.read_bytes()).hexdigest())
assert os.nice(0)>=10 and hashlib.sha256(DATA.read_bytes()).hexdigest()==SHA
assert os.environ['OMP_NUM_THREADS']==os.environ['OPENBLAS_NUM_THREADS']=='1'
cells=read('screen_cells.csv')
summary=read('screen_summary.csv')
balls=read('real_balls.csv')
axes=read('real_centres.csv')
scenarios=read('real_scenarios.csv')
assert len(cells)==len({tuple(r[k] for k in ['config','level','method','direction','length']) for r in cells})==6144
assert len(summary)==64 and len(balls)==16 and len(axes)==120 and len(scenarios)==80
def match(rows,key,level,method):
    return [r for r in rows if (r['config'],int(r['level']),r['method'])==(key,level,method)]
def same(a,b,atol=1e-10):
    np.testing.assert_allclose(a,b,rtol=0,atol=atol)
for key in CONFIGS:
    rows,se,r,x,y=load(key)
    d=len(r)
    if key.startswith('B'):
        assert [v['wave_end'][5:] for v in rows]==['01-11','02-01','02-22','03-01','03-22','04-05','04-19','05-10'][:d]
    des=Design(key)
    # Independent evaluation of all rules on additional draws. Direct posterior tail for both mixtures.
    gen=np.random.default_rng([237312,d])
    X=gen.standard_normal((10000,d))
    Y=gen.standard_normal(X.shape)*r+gen.uniform(0,9,(len(X),1))/np.sqrt(d)
    U=gen.standard_normal(X.shape)
    Yeq=Y+U*np.sqrt(r.max()**2-r**2)
    raw=np.sum((Y-X)**2,axis=1)
    equal=np.sum((Yeq-X)**2,axis=1)
    R2={}
    for lev,m,e2,rad2 in des.batch(X,Y,U):
        P=params(key,lev)
        if m.startswith('trusted'):
            C=X
        elif m=='gated':
            w=np.where(raw<=P['G'],P['w'],P['a']/raw)[:,None]
            C=(1-w)*X+w*Y
            same(rad2,np.where(raw<=P['G'],P['k'],P['c2']))
        elif m in ['precision_pool','test_then_pool']:
            C=(X*r**2+Y)/(1+r**2)
            if m=='test_then_pool':
                use=np.sum((Y-X)**2/(1+r**2),axis=1)<=P['q']
                C=np.where(use[:,None],C,X)
                same(rad2,np.where(use,P['pool_sq'],P['q']))
        elif m=='bias_tolerance':
            C=(X*r.max()**2+Yeq)/(1+r.max()**2)
            V=r.max()**2/(1+r.max()**2)
            same(stats.ncx2.cdf(rad2/V,d,(1-V)**2*.25*P['q']/V),lev/100)
        else:
            V=r.max()**2
            pi=float(m[-2:])/100
            ev1=pi*np.exp(-equal/(2*(1+V)))/(1+V)**(d/2)
            ev2=(1-pi)*np.exp(-equal/20)/10**(d/2)
            post=(ev1/(ev1+ev2))[:,None]
            C1=(X*V+Yeq)/(1+V)
            C2=(9*X+Yeq)/10
            C=post*C1+(1-post)*C2
            total=0.
            for mu,var,wt in [(C1,V/(1+V),post[:,0]),(C2,.9,1-post[:,0])]:
                nc=np.sum((mu-C)**2,axis=1)/var
                total+=wt*stats.ncx2.cdf(rad2/var,d,nc)
            same(total,np.full_like(total,lev/100),atol=2.e-9)
        same(e2,np.sum(C*C,axis=1))
    print('Verified all 8 centres and mixture posterior masses on 10000 extra draws for',key)
    for level in LEVELS:
        p=level/100
        P=params(key,level)
        same(stats.chi2.cdf(P['q'],d),p)
        same(stats.chi2.cdf(P['c2'],d),levels(level)[-1])
        assert P['G']>P['a'] and P['k']<P['q']<P['c2']
        # More elementary near-identical bound: drop the null F0 factor. It is numerically 1 at these roots.
        k=P['prior_k']
        vi=1-1/((1+k)*(1+r*r))
        # Independent gamma density via Fourier inversion of the characteristic function.
        from scipy.integrate import quad
        def tail(x):
            def integrand(t):
                return np.imag(np.exp(-1j*t*x)*np.prod((1-2j*t*vi)**(-.5)))/t if t else sum(vi)-x
            j=quad(integrand,0,400,limit=5000,epsabs=1e-10)[0]
            return .5+j/np.pi
        evidence=tail(P['lower_sq'])*stats.chi2.cdf(P['q']/(1+k),d)
        assert abs(evidence-(1-p))<2.e-8,(evidence,1-p)
        group=[z for z in read('conditional_bounds.csv') if z['config']==key and int(z['level'])==level]
        assert float(group[0]['s_lo'])==0 and min(float(z['lower']) for z in group)>p
        assert all(u['s_hi']==v['s_lo'] for u,v in zip(group,group[1:]))
        edge=float(group[-1]['s_hi'])-np.sqrt(P['q'])
        assert edge>np.sqrt(P['G']) and np.sqrt(P['q'])+P['a']/edge<np.sqrt(P['c2'])
        for m in METHODS:
            g=match(cells,key,level,m)
            z,=match(summary,key,level,m)
            assert len(g)==96 and len(set(t['direction'] for t in g))==3
            assert all(int(t['draws'])==300000 and float(t['coverage'])==int(t['covered'])/300000 for t in g)
            c=min(int(t['covered']) for t in g)
            lo=binomtest(c,300000).proportion_ci().low
            same(lo,float(z['lower95']))
            assert (lo>=p)==(z['decision']=='pass')==bool(match(balls,key,level,m))
            if m=='gated':
                assert min(float(t['joint_lower95']) for t in g if float(t['length'])==0)>=p
            if z['decision']=='fail':continue
            b,=match(balls,key,level,m)
            a=match(axes,key,level,m)
            s=match(scenarios,key,level,m)
            assert len(a)==d and len(s)==5
            t2=np.sum((x-y)**2)
            w=0 if m=='trusted_buffer' else P['w'] if t2<=P['G'] else min(1,P['a']/t2)
            C=(1-w)*x+w*y
            same([float(z['centre_percent']) for z in a],100*se*C)
            same([float(z['semiaxis_pp']) for z in a],100*se*float(b['radius_se']))
            for z in s:
                benchmark=np.array([float(v[z['scenario']]) for v in rows])
                dist=np.sqrt(np.sum(((benchmark-C*se)/se)**2))
                same(dist,float(z['distance_se']))
                assert (dist<=float(b['radius_se']))==bool(int(z['inside']))==bool(int(b['in_'+z['scenario']]))
                assert z['rounding']!='unresolved'
        print(key,level,'validated calibration, compact intervals, tail, lower bound, eligibility, centres and scenario distances')
print('Rounding',Counter((v['level'],v['rounding']) for v in scenarios))
assert all(v['rounding']=='can_flip' for v in scenarios if v['level']=='95' and v['scenario']=='bench')
with Image.open('real_protection.png') as im:
    print('real PNG',im.size)
    im.verify()
assert Path('real_protection.pdf').read_bytes()[:5]==b'%PDF-'
print('PASS')
