"""Batched n=1 screened pair union, exact-pivot hull and their hybrid for two auxiliary studies (Study 2A)."""
from functools import lru_cache

import numpy as np
from scipy.stats import beta, chi2, norm
from label_bias_frontier import DIFFERENCES, _pair_transform


@lru_cache(None)
def cutoffs(d, alpha, kind):
    if kind == 'screen':
        return norm.isf(alpha/2), chi2.isf(alpha/2, d), chi2.isf(alpha, d)
    tail = alpha/(1+np.sqrt(1-alpha))
    return chi2.isf(tail, d), np.sqrt(beta.isf(tail, .5, (d-1)/2))


class PairData:
    def __init__(self, z, gamma):
        self.z, self.d = z, z.shape[1]
        pairs = np.stack([_pair_transform(gamma, j)[0] for j in (1, 2)])
        self.s = np.einsum('ij,jk,ik->i', pairs, gamma, pairs)
        self.b = (pairs[1]-pairs[0]) @ gamma @ pairs.T / self.s
        self.m1, self.m2 = (z @ w for w in pairs)
        self.D = self.m2 - self.m1
        self.t = np.linalg.norm(self.D, axis=1)
        self.C = DIFFERENCES.T @ gamma @ DIFFERENCES
        self.trusted_var = gamma[0, 0]

    def screen(self, alpha):
        critical, pair_q, trusted_q = cutoffs(self.d, alpha, 'screen')
        d1, d2 = self.z[:,:,1]-self.z[:,:,0], self.z[:,:,2]-self.z[:,:,0]
        keep = []
        for j, (dj, dk) in enumerate(((d1,d2), (d2,d1))):
            k = self.C[1-j,j]/self.C[j,j]
            W = dk-k*dj
            signed = -np.sign(k)*np.einsum('ij,ij->i',dj,W)
            keep.append(signed <= critical*np.sqrt(self.C[j,j])*np.linalg.norm(W,axis=1))
        k1, k2 = keep
        r1, r2 = np.sqrt(self.s*pair_q)
        R = np.maximum(max(r1,r2), (self.t+r1+r2)/2)
        shift = np.divide(R-r1,self.t,out=np.zeros_like(R),where=self.t>0)
        shift = np.where(R<=max(r1,r2), float(r2>r1), shift)
        shift = np.where(k1 & k2, shift, k2.astype(float))
        center = np.where((k1|k2)[:,None],self.m1+shift[:,None]*self.D,self.z[:,:,0])
        radius2 = np.select([k1&k2,k1,k2], [R**2,self.s[0]*pair_q,self.s[1]*pair_q],
                            default=self.trusted_var*trusted_q)
        return np.stack((radius2,np.einsum('ij,ij->i',center,center)))

    def hull(self, alpha):
        q,h = cutoffs(self.d, alpha, 'hull')
        t = self.t
        def worst(x):
            losses = []
            for u,b,Q in zip((x,x-1), self.b, self.s*q):
                if b == 0:
                    losses.append(Q+2*np.abs(u)*t*h*np.sqrt(Q)+(u*t)**2)
                    continue
                H = t**2/(b*b*(1-h*h))
                A = 1+2*u*b*(1-h*h)
                denom = np.hypot(A, 2*np.abs(u*b)*h*np.sqrt(1-h*h))
                e = np.minimum(Q, .5*H*(1+A/denom))
                frac = np.divide(e,H,out=np.zeros_like(e),where=H>0)
                loss = (u*t)**2+A*e+2*np.abs(u)*t*h*np.sqrt(e*np.maximum(0.,1-frac))
                losses.append(loss)
            return np.maximum(*losses)
        lo,hi = np.full_like(t,-2.),np.full_like(t,3.)
        for _ in range(38):
            third = (hi-lo)/3
            left,right = lo+third,hi-third
            go_left = worst(left) <= worst(right)
            lo,hi = np.where(go_left,lo,left),np.where(go_left,right,hi)
        x = (lo+hi)/2
        center = self.m1+x[:,None]*self.D
        rad2 = worst(x)
        # Small outward floating-point allowance; no empirical grid interpolation.
        rad2 += 64*np.finfo(float).eps*(1+rad2+t*t+max(self.s)*q)
        return np.stack((rad2,np.einsum('ij,ij->i',center,center)))


def evaluate(z, gamma, delta):
    pair = PairData(z,gamma)
    screen = pair.screen(.1*delta)
    hull = pair.hull(delta)
    half = pair.hull(.5*delta)
    return dict(screened_union=screen,exact_pivot_hull=hull,
                hybrid=np.where(half[0]<=screen[0],half,screen))
