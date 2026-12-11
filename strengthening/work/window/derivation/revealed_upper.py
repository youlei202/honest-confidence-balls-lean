"""An attainable small cap on classifier-accepted observations."""
import argparse
import csv
import math
import sys

import mpmath as mp
from scipy.optimize import brentq, minimize_scalar

from finite import state, upper


def certificate(L,i,z):
    contact=state(i,1-(z+math.log(L)/2)/L)
    h0,b,c,w=contact
    _,log_r,_=upper(L,i,*contact)
    log_r+=1e-5  # slack for the finite classifier floating-point calculation
    if log_r>=0:
        return None
    V=(49/410,1/6)[i]
    h=(1640/447,640/149)[i]
    k=(-79/820,-11/80)[i]*math.sqrt(h)
    m=b*h
    cut=1+(math.log(2)-math.log(-math.expm1(log_r)))/L
    def rate(y):
        v=math.sqrt(1+4*m*y)
        return (y-1-math.log(y)+m-v+1-math.log(2/(1+v)))/2
    gate=brentq(lambda y:rate(y)-cut,1+m,4*(1+m))+1e-10
    def evaluate(t):
        u=1-2*V*t
        a=-2*k*u/(gate*(u+math.sqrt(u*u+8*k*k*t*u/gate)))
        W=a*a*gate/u+(cut-math.log((u-2*k*t*a)/math.sqrt(u)))/t
        return W,a
    opt=minimize_scalar(lambda t:evaluate(t)[0],
                        bounds=(.01,.499999/V),method='bounded',
                        options=dict(xatol=2e-13))
    t=opt.x
    W,a=evaluate(t)
    W+=1e-9
    with mp.workdps(55):
        Vp=(mp.mpf(49)/410,mp.mpf(1)/6)[i]
        hp=(mp.mpf(1640)/447,mp.mpf(640)/149)[i]
        kp=(-mp.mpf(79)/820,-mp.mpf(11)/80)[i]*mp.sqrt(hp)
        Bp=hp*mp.mpf(b)
        yp=mp.mpf(gate)
        vp=mp.sqrt(1+4*Bp*yp)
        ng=(yp-1-mp.log(yp)+Bp-vp+1-mp.log(2/(1+vp)))/2
        tp=mp.mpf(t)
        ap=mp.mpf(a)
        u=1-2*Vp*tp
        lam=tp*ap**2/u
        jg=tp*mp.mpf(W)-lam*yp+mp.log((u-2*kp*tp*ap)/mp.sqrt(u))
        logmass=mp.log(mp.exp(log_r)+mp.exp(L*(1-ng))+mp.exp(L*(1-jg)))
        assert logmass<0
    return i+1,L,z,b,log_r,gate,t,a,W,float(logmass)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--levels',nargs='+',type=int,default=[80,320,1280,5120,20480,81920,100000,327680])
    p.add_argument('--z',nargs='+',type=float,default=[-1,1,1.2,1.27,1.29])
    p.add_argument('--out',type=argparse.FileType('w'),default=sys.stdout)
    a=p.parse_args()
    out=csv.writer(a.out)
    out.writerow(['i','L','z','B','classifier_log_ratio','gate_y','tilt_t','weight_a','upper_W','verified_log_ratio'])
    for L in a.levels:
        for i in (0,1):
            for z in a.z:
                row=certificate(L,i,z)
                if row:
                    out.writerow(row)
