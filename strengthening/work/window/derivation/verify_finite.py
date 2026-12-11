"""Independent high-precision spot checks and sample-corner density checks."""
from itertools import product
import numpy as np
import mpmath as mp
import finite as f

mp.mp.dps=50
def exact_logpdf(L,gram,b,j):
    H=mp.matrix(f.mat(gram).tolist())
    A=mp.matrix(f.a[:,j].tolist())
    z=(A.T*H*A)[0]; h=(A.T*A)[0]
    K=L*mp.sqrt(b*z); n=mp.mpf(L)
    t=2*K/(n-3+mp.sqrt((n-3)**2+4*K**2))
    shape=lambda x:K*x+(n-3)/2*mp.log1p(-x*x)
    sig=(1-t*t)/mp.sqrt((n-3)*(1+t*t))
    # This integral is restricted to a subinterval and lower-bounds psi.
    lo=max(-12,-mp.mpf(".99")*(1+t)/sig); hi=min(12,mp.mpf(".99")*(1-t)/sig)
    amp=mp.quad(lambda v:mp.exp(shape(t+sig*v)-shape(t)),[lo,0,hi])
    logpsi=(mp.loggamma(n/2)-mp.loggamma((n-1)/2)-mp.log(mp.pi)/2
            + shape(t)+mp.log(sig*amp))
    return (n*mp.log(n/2)-mp.loggamma(n/2)-mp.loggamma((n-1)/2)-mp.log(mp.pi)/2
            +(n-3)/2*mp.log(mp.det(H))-n*(H[0,0]+H[1,1]+b*h)/2+logpsi)

for L,z in [(80,2.),(1280,1.2),(327680,1.3)]:
    d=mp.mpf(L)
    x=f.chi_quant(L,-L)
    gamma=mp.log(mp.gammainc(d/2,mp.mpf(x)/2,mp.inf,regularized=True))
    print("L",L,"|logsf+L|",float(abs(gamma+L)))
    for i in range(2):
        ref=1-(z+.5*np.log(L))/L
        H,B,b,w=f.state(i,ref)
        A,B1=f.radial(H,B,1-i)
        J,B2=f.radial(H,b,i)
        residual=max(abs(A-ref),abs(J-ref),np.max(np.abs(B1+w*B2)))
        sample=[]
        f.cell_data(L,i,H,B,b,w,96,48,49,audit=sample)
        point,edges,lows=sample
        margin=np.inf
        for side,(length,col) in enumerate(((B,1-i),(b,i))):
            for corner in [(0,0,0),(-1,1,-1),(1,-1,1)]:
                loc=point+edges@corner
                diff=float(exact_logpdf(L,loc,length,col)-lows[side])
                margin=min(margin,diff)
        print("label",i+1,"max stationarity/cost residual",residual,"min sampled log density margin",margin)
        assert residual<2e-10 and margin>0 and abs(gamma+L)<mp.mpf("1e-7")
