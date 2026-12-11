"""Audit selected matched rows, grid completeness, lower limits, centers and distances."""
from experiment import *
from scipy.stats import binomtest
from coverage import run
def main():
    print('Checking',LEVEL,'input hash',SHA)
    expected=['2021-01-11','2021-02-01','2021-02-22','2021-03-01','2021-03-22','2021-04-05','2021-04-19','2021-05-10']
    assert [r['wave_end'] for r in chosen()]==expected
    for r in chosen():
        for j in 'AB':
            f=lambda key: float(r[key])
            assert abs(f(f'aux{j}_est')-f(f'aux{j}_bench_own_date')+f('bench')-f(f'aux{j}_aligned'))<1e-13
    grid=read('coverage_single.csv')+read('coverage_both.csv')
    ix={(int(r['d']),r['case'],r['direction'],float(r['length']),r['rule']):r for r in grid}
    assert len(grid)==len(ix)==3060
    for d in DIMS:
        for label in LABELS:
            for direction in DIRECTIONS:
                for length in LENGTHS:
                    for name in RULES+DIAGNOSTICS:
                        r=ix[d,label,direction,length,name]
                        assert int(r['draws'])==N and float(r['lower95'])<=float(r['estimate'])<=float(r['upper95'])
                        assert int(r['hits'])/N==float(r['estimate'])
    replay=set()
    for g in read('gate.csv'):
        d=int(g['d'])
        rule=g['rule']
        candidates=[r for k,r in ix.items() if k[0]==d and k[-1]==rule and k[1]!='both_biased'
            and (k[3]==0 or not rule.startswith('revealed_'+k[1][0]))]
        assert len(candidates)==int(g['cells'])
        assert min(float(r['lower95']) for r in candidates)==float(g['lower95'])
        assert (float(g['lower95'])>=LEVEL/100)==(g['decision']=='pass')
        if rule in RULES[:4]:
            replay.add((d,g['case'],g['direction'],float(g['length'])))
    print('Replaying all 250000 draws at the main-rule gate minima',sorted(replay))
    for cell in sorted(replay):
        for row in run(cell):
            assert int(ix[cell+(row['rule'],)]['hits'])==row['hits']
    print('Exact replay of minimum cells passed')
    balls=read('real_balls.csv')
    scenarios=read('real_scenarios.csv')
    centres=read('real_centres.csv')
    assert (len(balls),len(scenarios),len(centres))==(14,70,84)
    for d in DIMS:
        c=Config(d)
        assert set(eligible(d))==set(RULES)
        for arr in c.dirs.values(): np.testing.assert_allclose(np.linalg.norm(arr,axis=0),1,rtol=1e-14)
        valid_rows=lambda D,r:[a for a in D if int(a['d'])==d and a['rule']==r]
        cov=c.noise(np.random.default_rng([SEED,d,777]),100000)
        flat=cov.reshape(-1,3)/np.sqrt(np.diag(c.gamma))
        gram=flat.T@flat/len(flat)
        print('d',d,'Gaussian whitened second moment',gram)
        assert np.max(abs(gram-np.eye(3)))<.012
        z=c.real()[0]
        for rule in RULES:
            rec,=valid_rows(balls,rule)
            radius=float(rec['radius'])
            vec=valid_rows(centres,rule)
            assert [v['wave_end'] for v in vec]==expected[:d]
            centre=np.array([float(v['centre_uptake']) for v in vec])/c.se
            np.testing.assert_allclose(centre,[float(v['centre_SE']) for v in vec],rtol=5e-15)
            if rule in (RA,RB,SCREEN,HYB):
                k=1 if rule==RA else 2
                weights=np.linalg.solve(c.gamma[np.ix_([0,k],[0,k])],np.ones(2))
                np.testing.assert_allclose(z[:,[0,k]]@(weights/weights.sum()),centre,atol=1e-13)
            if rule in (TR,CONTACT): np.testing.assert_allclose(centre,z[:,0],atol=1e-13)
            scen=valid_rows(scenarios,rule)
            assert len(scen)==5
            for j,r in enumerate(scen):
                dist=math.dist(centre,c.bench[j])
                assert r['scenario']==SCENARIOS[j] and abs(dist-float(r['distance']))<1e-12
                assert str(dist<=radius)==r['inside']==rec['inside_'+SCEN_IDS[j]]
                # Translation equivariance lets the reference return directly check distances.
                if rule in (SCREEN,HULL,HYB):
                    original=ref.evaluate((z-c.bench[j,:,None])[None],c.gamma,ALPHA)
                    direct=original['hybrid' if rule==HYB else rule][:,0]
                    np.testing.assert_allclose([radius**2,dist**2],direct,atol=1e-10,rtol=1e-8)
        print('d',d,'all real vectors, scenarios and original-rule distances checked')
    print('PASS')
if __name__=='__main__': main()
