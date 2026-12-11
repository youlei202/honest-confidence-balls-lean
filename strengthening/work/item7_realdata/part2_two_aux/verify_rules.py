"""Pre-simulation equivalence checks. Uses only artificial Gaussian observations."""
from experiment import *
import scipy,cvxpy
print('python',sys.version,'numpy',np.__version__,'scipy',scipy.__version__,'cvxpy',cvxpy.__version__)
print('nice',os.nice(0),'OMP_NUM_THREADS',os.getenv('OMP_NUM_THREADS'),'OPENBLAS_NUM_THREADS',os.getenv('OPENBLAS_NUM_THREADS'))
print('verified',SHA,len(rows()),'input rows')
for d in DIMS:
    c=Config(d)
    print('dates',c.dates,'gamma',c.gamma.diagonal(),'extra SD',c.extra.tolist())
    rng=np.random.default_rng([SEED,d,91])
    m=2000
    z=c.noise(rng,m)
    z[:,:,1:]+=rng.standard_normal((m,d,2))*rng.uniform(0,10,(m,1,1))
    z[:200]=c.noise(rng,200)
    z[:2]=0
    z[1,:,1]=1e-8
    balls,meta=evaluate(c,z)
    original=ref.evaluate(z,c.gamma,ALPHA)
    for name in (SCREEN,HULL,HYB):
        r2,mu=balls[name]
        out=np.array([r2,norm2(mu)])
        base=original['hybrid' if name==HYB else name]
        print(name,'max absolute [r2, norm2 error] differences',abs(out-base).max(axis=1))
        np.testing.assert_allclose(out,base,rtol=2e-7,atol=1e-9)
        assert np.array_equal(out[0]>=out[1],base[0]>=base[1])
    for i in list(range(50))+list(range(200,250)):
        result,mdata=two_auxiliary_contact_ball(z[i],c.gamma,1,math.log(1/ALPHA),return_metadata=True)
        assert mdata==dict(passed=[],candidate='trusted')
        np.testing.assert_array_equal(result.center,balls[CONTACT][1][i])
        np.testing.assert_allclose(result.radius**2,c.contact2,rtol=2e-15)
    print('100 manuscript calls matched the d<14 fallback and d<16 selection guard')
    print('trusted reference squared cutoffs no slack and with slack',chi2.isf(ALPHA,d),c.tr2)
    print('contact squared cutoff',c.contact2,'exact Gaussian fallback probability',chi2.cdf(c.contact2,d))
    print('screen cutoffs',ref.cutoffs(d,.1*ALPHA,'screen'),'hull cutoffs',ref.cutoffs(d,ALPHA,'hull'),ref.cutoffs(d,.5*ALPHA,'hull'))
print('PASS')
