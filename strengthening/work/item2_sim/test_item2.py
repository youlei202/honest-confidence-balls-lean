"""Accuracy checks for the finite-sample comparators (common draws, fixed seeds)."""
import math
from pathlib import Path
import sys
from time import perf_counter
import unittest

import numpy as np
from scipy.optimize import brentq
from scipy.special import chndtr, expit
from scipy.stats import chi2, ncx2

from design import GAMMA, configurations, stream
from single_rules import calibration, rules
from stats_mc import summarize
from studies import simulate, single
from two_aux_rules import PairData

sys.path.insert(0, str(Path(__file__).resolve().parent.parent/'item1_rule'))
from rule_family import Quad


def mixture_reference(quad, s, prior, q):
    """Independent d=25 reference using two posterior densities and CDF bisection."""
    d = quad.d
    def ingredients(T):
        # Direct normal marginal likelihood ratio for variances 2 and 10.
        p = expit(math.log(prior/(1-prior)) + d/2*math.log(5) - .4*T)
        w = .1+.4*p
        return w, p, 2*T*(.5-w)**2/.5, 2*T*(.1-w)**2/.9
    def mass(T, r):
        w,p,l1,l2 = ingredients(T)
        return p*chndtr(r/.5,d,l1)+(1-p)*chndtr(r/.9,d,l2)
    # Locate crossings of the trusted radius and integrate interval masses.
    # Beyond 300 the vague component alone already concentrates inside q
    # with slack (p<1e-40 and p^2*T decreasing).
    ts=np.linspace(0,300,1201)
    gaps=mass(ts,q)-.95
    crossings=[brentq(lambda t: mass(t,q)-.95,a,b)
               for a,b in zip(ts[:-1][gaps[:-1]*gaps[1:]<0],ts[1:][gaps[:-1]*gaps[1:]<0])]
    bounds=[0.,*crossings,np.inf]
    psmall=sum(quad.p_small(s,b)-quad.p_small(s,a) for a,b in zip(bounds,bounds[1:])
               if mass((a+b)/2 if np.isfinite(b) else a+100,q)>.95)
    # The original Quad integrates conditional noncentral chi-square coverage.
    # Supply its radius at each of its nodes for this T-dependent comparator.
    u=s/np.sqrt(2)+quad.z
    S=(quad.gs+1)*quad.smax/2
    T=u[:,None]**2+S
    _,p,l1,l2=ingredients(T)
    lo=np.zeros_like(T)
    hi=np.maximum(.5*(np.sqrt(q)+np.sqrt(l1))**2,.9*(np.sqrt(q)+np.sqrt(l2))**2)+1
    for _ in range(42):
        mid=(lo+hi)/2
        large=p*chndtr(mid/.5,d,l1)+(1-p)*chndtr(mid/.9,d,l2)>=.95
        lo,hi=np.where(large,lo,mid),np.where(large,mid,hi)
    zeros=np.zeros_like(u)
    cov=quad._branch(s,zeros,zeros+quad.smax,lambda T: ingredients(T)[0],hi)
    return cov,psmall


def single_reference(quad,s):
    L=-math.log(.05)
    p=calibration(25,L)
    q=p['trusted']
    params={
        'gated_stein':(p['w'],p['gate'],p['kappa'],p['a'],p['c2']),
        'gated_stein_certified':(1/3,39,24.5,17.66,q),
        'gated_fallback':(1/3,39,24.5,0,chi2.isf(.001,25)),
        'stein_sphere':(0,0,0,p['a'],q),
        'test_then_pool':(.5,q,q/2,0,q),
    }
    result={name:(quad.coverage(s,*args),quad.p_small(s,args[1])) for name,args in params.items()}
    radius=ncx2.ppf(.95,25,.5**2*q/2)/2
    result['bias_tolerance']=(quad.coverage(s,.5,np.inf,radius,0,q),
                              quad.p_small(s,np.inf) if radius<q else 0.)
    for name,w in [('robust_map_50',.5),('robust_map_80',.8)]:
        result[name]=mixture_reference(quad,s,w,q)
    return result


class FiniteRules(unittest.TestCase):
    def test_single_quadrature(self):
        M,d,L=200_000,25,-math.log(.05)
        quad=Quad(d)
        q=calibration(d,L)['trusted']
        totals={}
        for s in [0.,3.,6.36,9.]:
            expected=single_reference(quad,s)
            counts={name:np.zeros(2,dtype=int) for name in expected}
            rng=np.random.default_rng(624008)
            for start in range(0,M,2500):
                z=rng.normal(size=(2500,d,2))
                z[:,0,1]+=s
                x=z[:,:,0]
                diff=z[:,:,1]-x
                T=np.sum(diff**2,axis=1)/2
                it=rules(T,d,L)
                for _ in expected:
                    tic=perf_counter()
                    name,w,r=next(it)
                    center=x+np.asarray(w)[...,None]*diff
                    err=np.einsum('ij,ij->i',center,center)
                    counts[name]+=[np.count_nonzero(err<=r),np.broadcast_to(r<q,T.shape).sum()]
                    totals[name]=totals.get(name,0.)+perf_counter()-tic
            for name,ref in expected.items():
                seen=counts[name]/M
                print(f'one {s:g} {name:22s} coverage {seen[0]:.6f}/{ref[0]:.6f} '
                      f'small {seen[1]:.6f}/{ref[1]:.6f}',flush=True)
                for i,p in enumerate(ref):
                    with self.subTest(s=s,name=name,event=i):
                        self.assertLessEqual(abs(seen[i]-p),3*math.sqrt(max(0,p*(1-p))/M)+1e-12)
        print('one microseconds/draw', {k:round(v*1e6/(4*M),3) for k,v in totals.items()},flush=True)

    def test_reference_joint_widths(self):
        M=32768
        totals={}
        for delta,c,hull_ref,hybrid_ref in [(.05,0.,2.964,3.202),(.05,2.73,5.381,5.156),
                                            (.01,3.35,None,1.975)]:
            L=-math.log(delta)
            rng=np.random.default_rng(510+int(c*100)%7)
            chunks={}
            for start in range(0,M,512):
                z=rng.normal(size=(512,40,3))@np.linalg.cholesky(GAMMA).T
                z[:,0,2]+=c*np.sqrt(L)
                tic=perf_counter()
                pairs=PairData(z,GAMMA)
                prep=perf_counter()-tic
                tic=perf_counter()
                screen=pairs.screen(.1*delta)
                screen_s=perf_counter()-tic
                tic=perf_counter()
                hull=pairs.hull(delta)
                hull_s=perf_counter()-tic
                tic=perf_counter()
                half=pairs.hull(.5*delta)
                hybrid=np.where(half[0]<=screen[0],half,screen)
                half_s=perf_counter()-tic
                for name,ball,seconds in [('screened_union',screen,prep+screen_s),
                                          ('exact_pivot_hull',hull,prep+hull_s),
                                          ('hybrid',hybrid,prep+screen_s+half_s)]:
                    totals[name]=totals.get(name,0.)+seconds
                    r,e=ball
                    chunks.setdefault(name,[]).append(np.where(e<=r,r/L,np.inf))
            targets={'hybrid':hybrid_ref}
            if hull_ref is None: targets['screened_union']=1.975
            else: targets['exact_pivot_hull']=hull_ref
            # Reference and replication each use 32768 observations. Use the
            # three-SE combined rank band and allow the printed rounding.
            rank=(1-delta)*M
            width=3*np.sqrt(2*M*delta*(1-delta))
            for name,ref in targets.items():
                loss=np.sort(np.concatenate(chunks[name]))
                low,high=loss[int(rank-width)-1],loss[math.ceil(rank+width)-1]
                observed=loss[math.ceil(rank)-1]
                print(f'two {delta} {c:g} {name} observed {observed:.6f} '
                      f'reference {ref:g} band [{low:.6f},{high:.6f}]',flush=True)
                with self.subTest(name=name,c=c):
                    self.assertLessEqual(low-.0005,ref)
                    self.assertGreaterEqual(high+.0005,ref)
        print('two standalone microseconds/draw',
              {k:round(v*1e6/(3*M),3) for k,v in totals.items()},flush=True)

    def test_streams_and_routing(self):
        for part in ('1A','2A'):
            cfg=next(c for c in configurations(True) if c['part']==part)
            old={k:v for k,v in cfg.items() if k not in ('finite_target_radius2','vague_variance','tolerance_fraction')}
            z=stream(old,101,'data:0').normal(size=(3,cfg['d'],2 if part=='1A' else 3))
            out=simulate(cfg,101,0,0,3)
            if part=='2A':
                z=z@np.linalg.cholesky(GAMMA).T
                pairs=PairData(z,GAMMA)
                screen=pairs.screen(.1*math.exp(-cfg['L']))
                np.testing.assert_allclose(out['screened_union'],screen)
            else:
                np.testing.assert_allclose(out['bias_tolerance'][1],(z.mean(axis=2)**2).sum(axis=1))
                bare={k:cfg[k] for k in ("d","L","c")}
                direct=single(bare,stream(old,101,"data:0"),3)
                np.testing.assert_array_equal(direct["gated_stein"],out["gated_stein"])
            np.testing.assert_allclose(out['trusted'][1],(z[:,:,0]**2).sum(axis=1))

    def test_fallbacks_and_equalities(self):
        for d,L,mode in [(5,-math.log(.01),'no_improvement_stein_only'),
                         (7,-math.log(.05),'missing_row_stein_only')]:
            p=calibration(d,L)
            self.assertEqual(p['mode'],mode)
            out={name:(w,r) for name,w,r in rules(np.array([0.,10.,100.]),d,L)}
            np.testing.assert_equal(out['gated_stein'][0],out['stein_sphere'][0])
            self.assertEqual(out['gated_stein'][1],p['c2'])
        summary=summarize([1,2,3,3],[1,2,3,9],1,3,25,1,'L',2,1)
        for k,v in [('p_small',1),('covers_and_not_larger_than_trusted',2),('joint_at_target',1)]:
            self.assertEqual(summary[k]['count'],v)
        self.assertIsNone(summarize([1],[2],1,3,25,1,'L',2,1)['covered_q_conf_radius2'])
