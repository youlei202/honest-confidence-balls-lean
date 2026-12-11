"""Semi-synthetic output integrity checks and independent replay of a full-bias slice."""
from common import *
from PIL import Image
a=read('semi_synthetic_gain.csv')
assert len(a)==len({tuple(r[k] for k in ['config','level','method','lambda_factor']) for r in a})==3328
assert all(r['experiment']=='semi-synthetic' and int(r['draws'])==50000 for r in a)
for key in CONFIGS:
    rr,se,r,x,y=load(key)
    b=y-np.array([float(z['bench']) for z in rr])/se
    rng=np.random.default_rng([237311,CONFIGS.index(key),0])
    X=rng.normal(size=(50000,len(rr)))
    Y=rng.normal(size=X.shape)*r+b
    for level in LEVELS:
        P=params(key,level)
        for method in METHODS:
            g=[v for v in a if (v['config'],int(v['level']),v['method'])==(key,level,method)]
            assert len(g)==52 and min(float(z['lambda_factor']) for z in g)==0
            for row in g:
                n=int(row['covered'])
                assert float(row['coverage'])==n/50000 and float(row['p_smaller'])==int(row['smaller'])/50000
                assert int(row['real_bias_marker'])==(float(row['lambda_factor'])==1)
                assert abs(float(row['bias_length'])-float(row['lambda_factor'])*np.linalg.norm(b))<1e-11
                if n:
                    assert float(row['covered_ratio_median'])<=float(row['covered_ratio_p95'])
                else:
                    assert row['covered_ratio_median']==row['covered_ratio_p95']==''
                if method=='gated':
                    assert float(row['p_smaller'])==float(row['p_smaller_buffer'])
                    both=round(float(row['p_smaller_and_covered'])*50000)
                    for q,col in [(.5,'covered_ratio_median'),(.95,'covered_ratio_p95')]:
                        target=np.sqrt((P['k'] if both>=np.ceil(q*n) else P['c2'])/P['q'])
                        assert abs(target-float(row[col]))<1e-10
            if method=='gated':
                z,=[v for v in g if int(v['real_bias_marker'])]
                D=np.sum((Y-X)**2,axis=1)
                inner=D<=P['G']
                W=np.where(inner,P['w'],P['a']/D)[:,None]
                hit=np.sum(((1-W)*X+W*Y)**2,axis=1)<=np.where(inner,P['k'],P['c2'])
                assert int(z['smaller'])==inner.sum() and int(z['covered'])==hit.sum()
                print('semi-synthetic full-bias replay',key,level,'covered',hit.sum(),'smaller',inner.sum())
with Image.open('semi_synthetic_gain.png') as im:
    print('semi-synthetic PNG',im.size)
    im.verify()
assert Path('semi_synthetic_gain.pdf').read_bytes()[:5]==b'%PDF-'
print('PASS semi-synthetic',len(a),'rows. Empty covered quantile pairs',sum(int(k['covered'])==0 for k in a))
