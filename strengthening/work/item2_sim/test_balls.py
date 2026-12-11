"""Numerical, deterministic-stream and finite-sample smoke checks."""
import math
import unittest
from unittest.mock import patch
import numpy as np
from design import GAMMA, configurations, covariance, stream
from stats_mc import binomial, summarize
from auxiliary_confidence_balls import (_chi_upper, correlated_study_ball, many_study_ball,
    original_observations_ball, two_auxiliary_contact_ball, two_study_ball)
from finite_sample import finish_raw,pilot_sizes
from studies import many,normal_summary,revealed_label_baselines,simulate


class Balls(unittest.TestCase):
    def test_gaussian_dimensions_and_fallback(self):
        for d in (1,5,16):
            z=np.zeros((d,3))
            base=correlated_study_ball(z,GAMMA,1.,3.,[{0,1},{0,2}])
            self.assertEqual(base.radius,math.sqrt(_chi_upper(d,3+math.log(2))))
            check,meta=two_auxiliary_contact_ball(z,GAMMA,1.,3.,return_metadata=True)
            self.assertEqual(meta['passed'],[])
            self.assertTrue(np.all(check.center==0))
        with self.assertRaises(ValueError):
            two_auxiliary_contact_ball(np.zeros((10,2)),np.eye(2),1.,3.)

    def test_contact_finds_each_reliable_study(self):
        for label in (1,2):
            z=np.random.default_rng(8).normal(size=(20,3))@np.linalg.cholesky(GAMMA).T
            z[0,3-label]+=2000
            ball,meta=two_auxiliary_contact_ball(z,GAMMA,1.,3.,return_metadata=True)
            self.assertEqual(meta['passed'],[label])
            self.assertTrue(math.isfinite(ball.radius))

    def test_raw_determinism_flat_and_translation(self):
        z=np.random.default_rng(8).normal(size=(200,8,3))@np.linalg.cholesky(GAMMA).T
        for g in (GAMMA,None):
            kw=dict(known_covariance=g,rng=9,return_metadata=True,truncation_scale='polynomial')
            a,ma=original_observations_ball(z,3.,**kw)
            b,mb=original_observations_ball(z.reshape(len(z),-1)+2.,3.,**kw)
            np.testing.assert_allclose(a.center+2,b.center,rtol=0,atol=2e-12)
            self.assertAlmostEqual(a.radius,b.radius,places=11)
            self.assertEqual(ma['main_rows'],mb['main_rows'])
            self.assertGreater(ma['location_rows'],0)
        with self.assertRaises(ValueError):
            original_observations_ball(z,3.,pilot='s16-exp')

    def test_strict_gaussian_summaries(self):
        cfg=next(c for c in configurations(False) if c['part']=='4S')
        L=cfg['L']
        self.assertEqual(pilot_sizes(50000,20,3,L,True),(63,242))
        (known,estimated),certificate=normal_summary(cfg,np.random.default_rng(0))
        self.assertEqual(known[2],50000)
        self.assertEqual(estimated[2],19508)
        self.assertTrue(certificate)
        np.testing.assert_allclose(estimated[1],GAMMA,atol=.02)

    def test_single_primal_shortcut_audit(self):
        for d,L,c in [(5,3.,0.),(25,4.6,2.1),(160,160.,5.)]:
            cfg=dict(part='1A',d=d,L=L,c=c,n=1,M=15)
            out=simulate(cfg,112,0,0,15)
            z=stream(cfg,112,'data:0').normal(size=(15,d,2))
            z[:,0,1]+=c*np.sqrt(L)
            for pair,target in zip(z,out['proposed'].T):
                ball=two_study_ball(*pair.T,1,L)
                np.testing.assert_allclose([ball.radius**2,ball.center@ball.center],
                                           target,rtol=1e-7,atol=1e-9)

    def test_many_guaranteed_fallback(self):
        for d in (100,300,1000):
            z=np.random.default_rng(d).normal(size=(d,3))+[0,30,-30]
            b=many_study_ball(z,np.eye(3),1,-math.log(.05))
            np.testing.assert_equal(b.center,z[:,0])

    def test_main_sample_reference_includes_added_noise(self):
        args=(np.zeros((10,1)),2*np.eye(1),50000,19508,3.,1.)
        corrected,meta=finish_raw(*args,np.random.default_rng(16),False,None,.2,{},True)
        total,stress=finish_raw(*args,np.random.default_rng(16),False,None,.2,{},True,
                                total_row_reference=True)
        self.assertEqual(meta['reference_rows'],19508)
        self.assertEqual(stress['reference_rows'],50000)
        np.testing.assert_equal(corrected.center,total.center)
        self.assertAlmostEqual((corrected.radius/total.radius)**2,1.04*50000/19508)

    def test_many_sufficient_gram_matches_raw_rule(self):
        d,L,p,h=5000,-math.log(.05),2.,0.
        rng=np.random.default_rng(91)
        top=rng.normal(size=(2,3))
        tail=rng.normal(size=(d-2,3))
        cfg=dict(d=d,L=L,p=p,h=h)
        with patch('studies.wishart.rvs',return_value=tail.T@tail):
            result=many(cfg,np.random.default_rng(91),1)
        z=np.vstack((top,tail))
        z[0,1]+=math.sqrt(d*p)
        z[1,2]+=math.sqrt(d*p)
        b=many_study_ball(z,np.eye(3),1,L)
        self.assertFalse(result['flag_trusted_fallback'][0])
        np.testing.assert_allclose(result['proposed'][:,0],[b.radius**2,b.center@b.center],rtol=1e-12)

    def test_revealed_replay_uses_the_same_unbiased_columns(self):
        for label in (1,2):
            cfg=dict(part='2A',d=20,L=3.,label=label,c=200.,n=1,M=13,perturb=0.)
            actual=revealed_label_baselines(cfg,123,7)
            clean=[0,label]
            block=GAMMA[np.ix_(clean,clean)]
            weights=np.linalg.solve(block,np.ones(2))
            weights/=weights.sum()
            expected=[]
            for chunk,count in enumerate((7,6)):
                rng=stream(cfg,123,f'data:{chunk}')
                for _ in range(count):
                    z=rng.normal(size=(20,3))@np.linalg.cholesky(GAMMA).T
                    z[0,3-label]+=200*math.sqrt(3)
                    center=z[:,clean]@weights
                    expected.append(center@center)
            for _,empirical in actual.values():
                np.testing.assert_allclose(empirical,expected,rtol=1e-12)
            self.assertTrue(np.all(actual['revealed_gls'][0]<=actual['revealed_pair_matched'][0]))

    def test_intervals_and_unresolved_extreme_tails(self):
        self.assertEqual(binomial(0,20)['ci95'][0],0)
        self.assertEqual(binomial(20,20)['ci95'][1],1)
        lo,hi=binomial(98,100)['ci95']
        self.assertTrue(lo<.98<hi)
        self.assertAlmostEqual(hi,.997568663,places=7)
        summary=summarize([1,2,3],[0,2,4],1,320,320,.1,'L',3,2)
        self.assertEqual(summary['coverage']['count'],2)
        self.assertEqual(summary['joint_limit_target']['count'],2)
        self.assertFalse(summary['tail_resolved'])
        self.assertEqual(summary['radius_L']['q_conf'],3/320)

    def test_small_coverage_smoke(self):
        for label in (1,2):
            cfg=dict(part='2A',d=20,L=-math.log(.05),label=label,c=3.15,
                     n=1,M=100,perturb=0.)
            result=simulate(cfg,903,0,0,100)
            adaptive=result['proposed']
            events=binomial(np.count_nonzero(adaptive[1]<=adaptive[0]),100)
            # A sanity check at one setting, with a fixed seed and a pointwise
            # interval. It cannot certify honesty throughout the model.
            self.assertGreaterEqual(events['ci95'][1],.95)
            self.assertLessEqual(np.count_nonzero(result['flag_proposed_wrong']),3)

    def test_mixture_benchmark_recovers_numerical_failures(self):
        from theory import label_theory

        for d,delta,c in [(80,.05,2.35),(40,.01,2.2)]:
            model=label_theory(d,-math.log(delta),2,c,0.)
            self.assertLessEqual(model['value'],model['upper'])
            self.assertLessEqual(model['upper']-model['value'],.00701)

    def test_grid_and_seeds(self):
        grid=list(configurations(False))
        self.assertEqual({g['part'] for g in grid},{'1A','1B','2A','2B','2C','3A','3B','4','4S'})
        self.assertTrue(all(g['M']>=5000 for g in grid))
        for perturb in (.005,.01):
            self.assertAlmostEqual(np.linalg.norm(covariance(perturb)-GAMMA),perturb)
        cfg=grid[0]
        np.testing.assert_equal(stream(cfg,19,'data:0').normal(size=6),
                                stream(cfg,19,'data:0').normal(size=6))
        self.assertNotEqual(stream(cfg,19,'data:0').normal(),stream(cfg,19,'data:1').normal())


if __name__=='__main__':
    unittest.main()
