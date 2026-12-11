"""Generate rigorous tables. Only Python's standard library is needed."""
from decimal import (Decimal as D, Context, ROUND_FLOOR, ROUND_CEILING,
                     getcontext)
from fractions import Fraction
from math import factorial
from pathlib import Path
import struct

DOWN = Context(prec=50, rounding=ROUND_FLOOR)
UP = Context(prec=50, rounding=ROUND_CEILING)
getcontext().prec = 80
ONE = D(1)
ZERO = D(0)
SCALE = 2**32
LSTEP = 128
LMAX = 256
ORDER = 300


class I:
    """Closed decimal interval. Endpoints supplied as decimals, integers or strings."""
    def __init__(self, lo, hi=None):
        self.lo = D(lo)
        self.hi = D(hi if hi is not None else lo)
        assert self.lo <= self.hi

    def __add__(self, other):
        return I(DOWN.add(self.lo, other.lo), UP.add(self.hi, other.hi))

    def __sub__(self, other):
        return I(DOWN.subtract(self.lo, other.hi), UP.subtract(self.hi, other.lo))

    def __mul__(self, other):
        pairs = [(x,y) for x in (self.lo,self.hi) for y in (other.lo,other.hi)]
        return I(min(DOWN.multiply(x,y) for x,y in pairs),
                 max(UP.multiply(x,y) for x,y in pairs))

    def __truediv__(self, other):
        assert other.lo > 0
        return self * I(DOWN.divide(ONE,other.hi), UP.divide(ONE,other.lo))

    def exp(self):
        # exp, ln and sqrt are nearest-rounded by Decimal. Expand by one ulp.
        return I(DOWN.next_minus(DOWN.exp(self.lo)), UP.next_plus(UP.exp(self.hi)))

    def sqrt(self):
        return I(DOWN.next_minus(DOWN.sqrt(self.lo)), UP.next_plus(UP.sqrt(self.hi)))

    def log(self):
        return I(DOWN.next_minus(DOWN.ln(self.lo)), UP.next_plus(UP.ln(self.hi)))

    def __str__(self):
        return f'[{self.lo}, {self.hi}]'


def atan_recip_bounds(n):
    terms = [Fraction((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(42)]
    lower = sum(terms)
    upper = lower - terms[-1]
    return I(DOWN.divide(D(lower.numerator), D(lower.denominator)),
             UP.divide(D(upper.numerator), D(upper.denominator)))


PI = I(16)*atan_recip_bounds(5) - I(4)*atan_recip_bounds(239)


def central(x, order):
    """P(12.5+j,x) using a positive incomplete-gamma series, with remainder."""
    k = I('12.5')
    # Gamma(13.5) = sqrt(pi) * product(i+1/2, i=0..12).
    denom = PI.sqrt()
    lead = (I(0)-x).exp()*x.sqrt()
    for i in range(13):
        denom = denom*I(D(i)+D('.5'))
    for i in range(12):
        lead = lead*x
    lead = lead/denom
    out = []
    for j in range(order+1):
        shape = k+I(j)
        term = I(1)
        summ = I(1)
        for i in range(1, 501):
            term = term*x/(shape+I(i))
            summ = summ+term
            ratio = x/(shape+I(i+1))
            if ratio.hi < D('.5') and term.hi < D('1e-45'):
                summ = I(summ.lo, (summ+term*ratio/(I(1)-ratio)).hi)
                break
        else:
            raise ArithmeticError('central series failed to stop')
        out.append(lead*summ)
        lead = lead*x/(shape+I(1))
    return out


def poisson_mix(x, means):
    """Upper and lower bounds including the omitted Poisson tail. x is its mean."""
    term = (I(0)-x).exp()
    summ = I(0)
    for j,prob in enumerate(means):
        summ = summ+term*prob
        term = term*x/I(j+1)
    ratio = x/I(len(means)+1)
    assert ratio.hi < 1
    return I(summ.lo, (summ+term/(I(1)-ratio)).hi)


def floor32(p):
    return max(0, min(SCALE, int(DOWN.multiply(D(SCALE),p))))


def cdf_table(q):
    cols = central(I(q), ORDER)
    p = [z.lo for z in cols]
    # Rescale each coefficient by 1/j! once, not for every lambda. Horner below
    # evaluates sum p[j]*x^j/j! with only nonnegative, downward operations.
    coeff = [DOWN.divide(v,D(factorial(j))) for j,v in enumerate(p)]
    mult, add = DOWN.multiply, DOWN.add
    out = []
    for t in range(LMAX*LSTEP+1):
        x = D(t)/D(2*LSTEP)  # terminating binary fractions, exact as decimals
        acc = coeff[-1]
        for v in reversed(coeff[:-1]):
            acc = add(v,mult(x,acc))
        ex = DOWN.next_minus(DOWN.exp(-x))
        out.append(floor32(mult(acc,ex)))
    return out


def z_weights():
    # Z'~N(0,2). Jensen applied to exp(-z^2/4) under uniform cell measure.
    h = I(1)/I(64)
    base = h/(I(2)*PI.sqrt())
    out = []
    for k in range(-512,512):
        mid = I(2*k+1)/I(128)
        out.append(floor32((base*((I(0)-mid*mid/I(4))-h*h/I(48)).exp()).lo))
    return out


def r_weights():
    # R^2/4~Gamma(12,1), whose survival function is elementary.
    survival = []
    for k in range(897):
        y = I(k*k)/I(4*64**2)
        summ = term = I(1)
        for j in range(1,12):
            term = term*y/I(j)
            summ = summ+term
        survival.append((I(0)-y).exp()*summ)
    return [floor32((a-b).lo) for a,b in zip(survival,survival[1:])]


def write_table(path, values):
    with Path(path).open('wb') as handle:
        handle.write(struct.pack('<'+'Q'*len(values), *values))


def audit():
    for level,lo,hi in [('.9501','37.66147','37.66148'),
                        ('.95','37.652484','37.652485')]:
        f0,f1 = [central(I(q)/I(2),0)[0] for q in (lo,hi)]
        print('central CDFs at',lo,hi,f0,f1)
        assert f0.hi < D(level) < f1.lo
        c = I(lo,hi).sqrt()
        def test(a):
            b = I(a)
            return I(22)*((c+(I(lo,hi)+b).sqrt())/b.sqrt()).log()-c*b.sqrt()
        print('log root test at a=17.66:',test('17.66'))
        assert test('17.66').lo > 0
        if level == '.9501':
            assert test('17.66540').lo > 0 and test('17.66544').hi < 0
            print('a0 lies in (17.66540,17.66544)')
    gate = poisson_mix(I('11.74')*I('11.74')/I(4),central(I('19.5'),ORDER))
    print('gate probability at 11.74:',gate)
    assert gate.hi < D('.0001')


if __name__ == '__main__':
    audit()
    for fname,fn in [('z.bin',z_weights),('r.bin',r_weights),
                     ('small.bin',lambda:cdf_table('24.5')),
                     ('large.bin',lambda:cdf_table('37.652484'))]:
        values = fn()
        write_table(fname,values)
        print(fname,len(values),min(values),max(values),flush=True)
