"""Bounds for arbitrary uniformly honest balls in the original experiment.
Only the submodel b=-theta is used. See REPORT.md for the arguments."""
from model import *
def components(q):
    d=q.d;tr=q.tr
    # Two simple points and then the point prior vs a normal prior.
    tp=stats.norm.ppf(.95)
    def mixture(t):
        mass=stats.chi2.cdf(tr**2/(1+t*t),d)
        if mass<=.05: return 0.
        return np.sqrt((t*t/(1+t*t))*stats.chi2.isf(.05/mass,d))
    t=optimize.minimize_scalar(lambda z:-mixture(z),bounds=(.01,4),method='bounded',
                               options={'xatol':1.e-10}).x
    mix=mixture(t)
    def get(e):
        if e>0:
            # Uniform probability on the sphere of radius e. For r < e,
            # no ball of radius r intercepts a cap larger than arcsin(r/e).
            h=stats.nct.ppf(.05,d-1,e)
            cap=e/np.sqrt(1+max(0.,h)**2/(d-1))
            if h>0:assert abs(stats.nct.cdf(h,d-1,e)-.05)<1e-8
            # Single normal prior. Only its mass in ||theta||<=e is credited.
            def normal(tau):
                return tau/np.hypot(1,tau)*np.sqrt(stats.chi2.ppf(
                    .95*stats.chi2.cdf((e/tau)**2,d),d))
            tau=optimize.minimize_scalar(lambda z:-normal(z),bounds=(.0001,max(1,e)),method='bounded').x
            gauss=normal(tau)
        else:h=stats.t.ppf(.05,d-1);cap=0.;tau=0.;gauss=0.
        best=max(tp,mix,cap,gauss)
        return dict(aux=q.tag,d=d,epsilon=e,trusted=tr,two_point=tp,point_gaussian=mix,
            prior_sd=t,sphere=cap,nct_quantile=h,normal=gauss,normal_sd=tau,lower=best,ratio_lower=best/tr)
    return get
if __name__=='__main__':
    for tag in 'BA':
        q=Model(tag);f=components(q)
        curve=read('curve_'+tag+'.csv')
        grid=sorted(set([round(i/20,2) for i in range(681)]+[float(a['epsilon']) for a in curve]))
        rows=[f(e) for e in grid];lookup={r['epsilon']:r['ratio_lower'] for r in rows}
        assert all(lookup[float(a['epsilon'])]<=min(float(a['ratio']),float(a['fixed_ratio']),1) for a in curve)
        assert np.min(np.diff(list(lookup.values())))>=-1e-9
        save('lower_bound_'+tag+'.csv',rows)
        for x in [0,3,5,10,20,30,34]:print(tag,x,f(x),flush=True)

