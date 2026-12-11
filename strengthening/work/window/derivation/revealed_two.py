"""Two-point-prior revealed-face certificate. Run with one BLAS thread."""
import argparse
import csv
import math
import sys

import mpmath as mp
from scipy.optimize import brentq, minimize_scalar

from finite import state


def terms(L, i, raw_nominal, xp=math):
    # xp=mp is an independent high-precision recalculation of each certificate.
    ismp = xp is mp
    cv = mp.mpf if ismp else float
    lg = mp.loggamma if ismp else math.lgamma
    log, sqrt = xp.log, xp.sqrt
    n = cv(L)
    V = (cv(49)/410, cv(1)/6)[i]
    h = (cv(1640)/447,cv(640)/149)[i]
    k=( -cv(79)/820, -cv(11)/80)[i]*sqrt(h)
    p = k/sqrt(V)
    sigma2=1-p*p
    nominal = raw_nominal*h
    log_norm = lg(n/2)-lg((n-1)/2)-log(xp.pi)/2
    dy, du = 6/n, 3/n
    def chi_log(df,x):
        return (df/2-1)*log(x)-x/2-(df/2)*log(2)-lg(df/2)
    def nc_density_lb(slo,shi,b):
        # Lower density of S=chi²_d(d*b)/d throughout [slo,shi].
        sm=(slo+shi)/2
        coeff=1-3/n
        t=2*sqrt(b*sm)/(coeff+sqrt(coeff*coeff+4*b*sm))
        dt = min((1-t*t)/sqrt((n-3)*(1+t*t)),(1-t)/2)
        a=t-dt
        c=t+dt
        # The log integrand is separately concave in each variable on
        # [slo,shi] x [a,c]. Its minimum is attained at a corner.
        assert slo>1-2/n and a>0 and c<1
        corner = min(chi_log(n,n*s)+n*sqrt(b*s)*tau+(n-3)/2*log(1-tau*tau)
                     for s in (slo,shi) for tau in (a,c))
        return log(n)-n*b/2+log_norm+log(2*dt)+corner
    def nominal_margin(y):
        return n + log(dy/2) + nc_density_lb(y,y+dy,nominal)
    def alternative(q,u,y):
        dq=1/(sqrt(n)+n*q)
        def rsq(yy,qq,uu):
            return (sqrt(yy-p*p*uu)-p*qq)**2/sigma2
        sl = rsq(y,q,u+du)
        sh = rsq(y+dy,q+dq,u)
        alt=(sl+sh)/2-1
        lq = log(n/(2*xp.pi))/2-n*(q+dq)**2/2
        lu = log(n)+chi_log(n-1,n*(u+du))
        assert q>=0 and u>1 and sl>1
        log_risk = (n+log(dy*dq*du/4)+lq+lu
                    +nc_density_lb(sl,sh,alt)-log(sigma2))
        lower_width=V*u*sigma2*sl/(y+dy)
        rawalt=alt*sigma2/h
        return log_risk, lower_width, rawalt, sl, sh
    return nominal_margin, alternative, nominal


def certificate(L,i,z):
    _,nom,_,_=state(i,1-(z+math.log(L)/2)/L)
    nfall,afb,nomstd=terms(L,i,nom)
    y=brentq(lambda yy: nfall(yy)-.04,1+nomstd,4*(1+nomstd))
    def getu(q):
        def eq(u):
            return afb(q,u,y)[0]-.04
        if eq(1.00001)<0:
            return 1.00001
        return brentq(eq,1.00001,5.)
    def getw(q):
        u=getu(q)
        m,v,*_=afb(q,u,y)
        return v if m>0 else 0
    opt=minimize_scalar(lambda q:-getw(q),bounds=(0,.8),method='bounded')
    q=opt.x
    u=getu(q)
    am,w,alt,*_=afb(q,u,y)
    assert nfall(y)>0 and am>0
    with mp.workdps(55):
        N,A,_=terms(L,i,mp.mpf(nom),mp)
        AN,WW,*_=A(mp.mpf(q),mp.mpf(u),mp.mpf(y))
        NN=N(mp.mpf(y))
        assert abs(AN-am)<1e-6 and abs(NN-nfall(y))<1e-6 and abs(WW-w)<1e-12
    return i+1,L,z,nom,alt,w-1e-9,y,q,u,float(NN),float(AN)


def main():
    a=argparse.ArgumentParser()
    a.add_argument('--levels',nargs='+',type=int,default=[80,320,1280,5120,20480,100000])
    a.add_argument('--z',nargs='+',type=float,default=[-1,1,2,3,4,6])
    a.add_argument('--out',type=argparse.FileType('w'),default=sys.stdout)
    args=a.parse_args()
    w=csv.writer(args.out)
    w.writerow(['i','L','z','B','alternative_B','two_orbit_lower','y','q','u','nom_log_ratio','alt_log_ratio'])
    for L in args.levels:
        for i in (0,1):
            for z in args.z:
                w.writerow(certificate(L,i,z))


if __name__=='__main__':
    main()
