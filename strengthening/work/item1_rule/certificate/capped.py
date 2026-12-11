"""A certified finite lower bound for the reference sphere and its tail coefficient."""
from fractions import Fraction as F
from itertools import accumulate
from pathlib import Path
import struct
from tables import I, PI

def table(name,n):
    return struct.unpack('<'+'Q'*n,Path(name).read_bytes())

zweights = table('z.bin',1024)
rcum = [0,*accumulate(table('r.bin',896))]
# Conditional mean norm rho=44/sqrt(2). The same marginal tables apply to
# sqrt(2)*(W-mu) in the axial and perpendicular directions.
def whole_strip_covers(i,j):
    zl,zu = F(i,64), F(i+1,64)
    r = F(j,64)
    vl,vu = 44+zl,44+zu
    gl = F('35.32')/(vu**2+r**2)
    gu = F('35.32')/vl**2
    assert 0 < gl <= gu < 1
    axis = max(abs(zl-gu*vu),abs(zu-gl*vl))
    return axis**2+((1-gl)*r)**2 <= 2*F('37.652484')

bound = 0
for i,weight in zip(range(-512,512),zweights):
    lo,hi = 0,897
    while hi-lo>1:
        j=(lo+hi)//2
        if whole_strip_covers(i,j):
            lo=j
        else:
            hi=j
    # A missed strip only weakens this bound. Explicitly verify every one used.
    if lo:
        assert whole_strip_covers(i,lo)
        bound += weight*rcum[lo]
value = F(bound,2**64)
assert value > F('.951')
print('reference lower at 44/sqrt(2):',value, '>=',f'{int(value*10**10)//10**10}.{int(value*10**10)%10**10:010d}')

# Integral of (1-z_1^2) over the Gaussian ball is exp(-x)*x^k/Gamma(k+1).
q = I('37.652484','37.66148')
x = q/I(2)
p = (I(0)-x).exp()*x.sqrt()/PI.sqrt()
for j in range(12):
    p = p*x
for j in range(13):
    p = p/(I(2*j+1)*I('.5'))
a=I('17.66')
K=a*(I(23)-a/I(2))*p
print('conditional asymptotic coefficient K:',K)
assert K.lo > 7
