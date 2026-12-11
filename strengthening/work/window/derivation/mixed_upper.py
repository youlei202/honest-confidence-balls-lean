"""Finite upper certificate via Gaussian quadratic tests for a common center."""
import argparse
import csv
import json
import math
import warnings
from pathlib import Path

import cvxpy as cp
import numpy as np
import mpmath as mp
import sympy as sy
from finite import C, D, G, state


def certificate_design(label, nominal_length, cut):
    weights = cp.Variable(3)
    height = cp.Variable()
    constraints = [cp.sum(weights) == 1]
    terms_by_face = []

    def tilt(cov, free, length):
        p = len(cov)
        chol = np.linalg.cholesky(cov)
        direction = np.linalg.solve(chol, np.eye(p)[:, free])
        lam = cp.Variable(nonneg=True)
        score = cp.Variable((p, p), symmetric=True)
        log_factor = cp.Variable((p, p))
        diagonal = cp.diag(log_factor)
        regular = lam*np.eye(p) - 2*chol.T@score@chol
        constraints.extend(log_factor[j,k] == 0 for j in range(p) for k in range(j+1,p))
        constraints.extend([lam>=1e-8, cp.bmat([[regular,log_factor],[log_factor.T,cp.diag(diagonal)]])>>0])
        perspective = cp.sum(cp.rel_entr(cp.hstack([lam]*p),diagonal))/2
        noncentral = cp.Variable() if length is not None else lam*(direction@direction)
        vector = cp.reshape(lam*direction,(p,1),order='C')
        constraints.append(cp.bmat([[regular, vector],[vector.T,cp.reshape(noncentral,(1,1),order='C')]])>>0)
        term = cut*lam + perspective
        if length is not None:
            term += length*(noncentral-lam*(direction@direction))/2
        return lam,score,term

    for j in range(2):
        nominal = tilt(C,1-label,nominal_length)
        # The other face's profiled diagnostic test is redundant where it is the actual face.
        competing = tilt(C,label,None) if j == label else None
        joint = tilt(G,2-j,None)
        score = D @ (nominal[1]+(competing[1] if competing is not None else 0)) @ D.T + joint[1]
        wcol = cp.reshape(weights,(3,1),order='C')
        constraints.append(cp.bmat([[score,wcol],[wcol.T,np.ones((1,1))]])>>0)
        constraints.append(nominal[2]+joint[2]+(competing[2] if competing else 0)<=height)
        terms_by_face.append((nominal,competing,joint))
    problem=cp.Problem(cp.Minimize(height),constraints)
    with warnings.catch_warnings():
        warnings.simplefilter('ignore',UserWarning)
        problem.solve(solver='CLARABEL',tol_gap_abs=5e-8,tol_feas=2e-10,tol_gap_rel=5e-9,max_iter=1200)
    if weights.value is None:
        raise ArithmeticError(problem.status)
    w=weights.value.copy()
    w[-1]=1-w[:-1].sum()
    vals=lambda t:(float(t[0].value),t[1].value) if t else (1.,np.zeros((2,2)))
    return w,[(vals(l),vals(c),vals(j)) for l,c,j in terms_by_face],problem.value

def logmoment(cov,free,length,lam,score,cut):
    chol=np.linalg.cholesky(cov)
    g=np.linalg.solve(chol,np.eye(len(cov))[:,free])
    R=np.eye(len(cov))-2*chol.T@score@chol/lam
    if np.min(np.linalg.eigvalsh(R))<=0:
        raise ArithmeticError('moment domain')
    diff=g@np.linalg.solve(R,g)-g@g
    cost=lam*(cut - np.linalg.slogdet(R)[1]/2+(0 if length is None else length*diff/2))
    return cost, diff, np.linalg.eigvalsh(R)[0]

def verified(label, L, B, w, guesses, cut):
    rows=[]
    for j,(nom,comp,joint) in enumerate(guesses):
        n0,en=nom; nf,ef=comp; nj,_=joint
        if j==label:
            for eps in (1e-12,1e-11,1e-10,1e-9,1e-8,1e-7,1e-6,1e-5,1e-4):
                efr=ef-eps*nf*np.linalg.inv(C)
                cf, coefficient_f, margin_f=logmoment(C,label,None,nf,efr,cut)
                if coefficient_f < -1e-10: break
            else: raise ArithmeticError('no diagnostic repair')
        else:
            efr=np.zeros((2,2)); cf=0; coefficient_f=-1; margin_f=1
        for shift in (1e-12,1e-11,1e-10,1e-9,1e-8,1e-7,1e-6,1e-5,1e-4,.001):
            e0=en+shift*nj*np.linalg.inv(C)
            ej=np.outer(w,w)-D@(e0+efr)@D.T
            costj,coefficient,margin_j=logmoment(G,2-j,None,nj,ej,cut)
            if coefficient < -1e-10: break
        else: raise ArithmeticError('no joint repair')
        cost0,_,margin_0=logmoment(C,1-label,B,n0,e0,cut)
        rows.append(dict(bound=cost0+cf+costj,lambda0=n0,lambdaf=nf,lambdaj=nj,
                         nom=e0,comp=efr,epsilon=shift,
                         maxco=max(coefficient,coefficient_f),min_dom=min(margin_f,margin_j,margin_0)))
    return rows

def package(label,L,z,B,w,rows):
    def take(row):
        return {key:row[key].tolist() if isinstance(row[key],np.ndarray) else float(row[key])
                for key in ('lambda0','lambdaf','lambdaj','nom','comp')}
    return dict(label=label+1,L=L,z_target=z,B=float(B),w=w[:2].tolist(),faces=[take(row) for row in rows])

def check(record):
    """Check domains and nuisance coefficients over the rationals; enclose logarithms."""
    F=lambda x: sy.Rational(str(x))
    mat=lambda x: sy.Matrix(x).applyfunc(F)
    cov=mat([[1,.05,0],[.05,.125,.025],[0,.025,.2]])
    Dq=mat([[-1,-1],[1,0],[0,1]])
    diag=Dq.T*cov*Dq
    label=record['label']-1
    L=record['L']
    B=F(record['B'])
    w=sy.Matrix([F(v) for v in record['w']])
    w=w.col_join(sy.Matrix([1-sum(w)]))
    iv=mp.iv
    iv.dps=45
    to_iv=lambda q:iv.mpf(str(q.p))/iv.mpf(str(q.q))
    cut=1+iv.log(6)/L
    def moment(Gq,j,b,lam,E):
        assert lam>0 and E==E.T
        Ginv=Gq.inv()
        R=Ginv-2*E/lam
        for m in range(1,R.rows+1):
            assert R[:m,:m].det()>0
        e=Ginv[:,j]
        coef=(e.T*R.inv()*e)[0]-Ginv[j,j]
        if b is None:
            assert coef<=0
            b=0
        elif b:
            # The lower and upper certificates may represent their target shell
            # with different final digits. Cover a radius 1e-12 around B.
            b += (1 if coef>=0 else -1)*F('1e-12')
        term=to_iv(lam)*(cut-iv.log(to_iv(Gq.det()*R.det()))/2+to_iv(F(b)*coef)/2)
        return term
    candidates=[]
    for j,face in enumerate(record['faces']):
        E0,Ef=mat(face['nom']),mat(face['comp'])
        Ej=w*w.T-Dq*(E0+Ef)*Dq.T
        n0,nf,nj=[F(face[key]) for key in ('lambda0','lambdaf','lambdaj')]
        loss=moment(diag,1-label,B,n0,E0)+moment(cov,2-j,None,nj,Ej)
        if j==label:
            loss+=moment(diag,label,None,nf,Ef)
        else:
            assert Ef==sy.zeros(2)
        candidates.append(loss)
    # Central pair uses width 5*s_pair; its chi-square Chernoff exponent
    # (5-1-log(5))/2 exceeds the allocated 1+log(6)/L.
    assert (4-iv.log(5))/2>cut
    candidates.append(5*to_iv(F('49/410') if label==0 else F('1/6')))
    rounded=math.ceil(max(float(x.b) for x in candidates)*1e6+1e-6)
    assert all(iv.mpf(rounded)/1000000>=x for x in candidates)
    return rounded/1e6

def check_z(record):
    """High-precision check at the recorded, decimal-rational nominal B."""
    mp.mp.dps=38
    M=mp.mpf
    C=mp.matrix([[M('1.025'),M('.975')],[M('.975'),M('1.2')]])
    P=C**-1
    i=record['label']-1
    j,k=1-i,i
    B=M(str(record['B']))
    def rates(h,b,j):
        v=P[:,j]; z=(v.T*h*v)[0]
        rr=mp.sqrt(1+4*b*z)
        val=((P*h)[0,0]+(P*h)[1,1]-2-mp.log(mp.det(h)/mp.det(C))+b*P[j,j]
             -rr+1-mp.log(2/(rr+1)))/2
        grad=(P-h**-1)/2-b*v*v.T/(1+rr)
        return val,grad
    def vals(a,b,c,t):
        H=mp.matrix([[a,b],[b,c]])
        v=P[:,k]; alt=((v.T*H*v)[0]-v[k])/v[k]**2
        assert alt>0
        r1,g1=rates(H,B,j); r2,g2=rates(H,alt,k)
        grad=t*g1+g2
        return r1,r2,(grad[0,0],grad[0,1],grad[1,1])
    def fun(a,b,c,t):
        r1,r2,g=vals(a,b,c,t)
        return r1-r2,*g
    seed=(2.7,-.96,3.7,1.) if i==0 else (3.2,-.96,3.2,1.)
    x=mp.findroot(fun,seed)
    r1,r2,g=vals(*x)
    assert x[3]>0 and max(abs(v) for v in fun(*x))<M('1e-32')
    # Sublevel max(N,J)<=2 bounds both diagonal entries by 8*C_jj from
    # the respective central clean columns, hence its diameter is below 40.
    # The weighted opposing supports bound rho from below and H bounds it
    # from above. The residual consequently affects rho by below 1e-29.
    z=record['L']*(1-(r1+r2)/2)-mp.log(record['L'])/2
    def enclose_z(x,B):
        iv=mp.iv
        iv.dps=45
        F=sy.Rational
        def to_iv(q): return iv.mpf(str(q.p))/iv.mpf(str(q.q))
        Ct=sy.Matrix([[F(41,40),F(39,40)],[F(39,40),F(6,5)]])
        P=Ct.inv()
        aa,bb,cc,t=(F(mp.nstr(a,33)) for a in x)
        H=sy.Matrix([[aa,bb],[bb,cc]])
        assert H.det()>0 and aa>0 and t>0
        v=P[:,k]
        b_alt=((v.T*H*v)[0]-v[k])/v[k]**2
        assert b_alt>0
        def level(b,j):
            unit=P[:,j]; z_j=(unit.T*H*unit)[0]
            rr=iv.sqrt(1+4*to_iv(b*z_j)); inv=H.inv()
            val=(to_iv((P*H).trace()-2+b*P[j,j])-iv.log(to_iv(H.det()/Ct.det()))
                 -rr+1-iv.log(2/(1+rr)))/2
            grad=[to_iv((P[a,c]-inv[a,c])/2)-to_iv(b*unit[a]*unit[c])/(1+rr)
                  for a,c in ((0,0),(0,1),(1,0),(1,1))]
            return val,grad
        u,gu=level(F(mp.nstr(B,38)),j)
        v,gv=level(b_alt,k)
        assert u<2 and v<2
        weight=to_iv(t/(1+t))
        residual=sum(abs(weight*g+(1-weight)*q) for g,q in zip(gu,gv))
        rho_lo=(weight*u+(1-weight)*v-40*residual).a
        rho_hi=max(u.b,v.b)
        return record['L']*(1-iv.mpf([rho_lo,rho_hi]))-iv.log(record['L'])/2
    for delta in [M('-1e-12'),M('1e-12')]:

        B=M(str(record['B']))+delta
        x2=mp.findroot(fun,tuple(x))
        lo,hi,g=vals(*x2)
        assert max(abs(v) for v in fun(*x2))<M('1e-32') and x2[3]>0
        changed=enclose_z(x2,B)
        if delta<0:
            assert changed>mp.iv.mpf(str(record['z_target']))
        else:
            assert changed<mp.iv.mpf(str(record['z_target']))
    return float(z)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--levels',type=int,nargs='+',default=[5120,20480])
    p.add_argument('--z',type=float,nargs='+',default=[2,3,4,6])
    p.add_argument('--out',type=Path)
    p.add_argument('--reuse',type=Path,nargs='+',default=[])
    p.add_argument('--certificates',type=Path)
    p.add_argument('--check-only',type=Path)
    p.add_argument('--show-cert',action='store_true');args=p.parse_args()
    stream=args.out.open('w') if args.out else __import__('sys').stdout
    writer=csv.writer(stream)
    writer.writerow('label L z_target B checked_z rounded_upper'.split())
    def output(item):
        writer.writerow([item['label'],item['L'],item['z_target'],item['B'],check_z(item),check(item)])
        stream.flush()
    if args.check_only:
        for item in json.loads(args.check_only.read_text()): output(item)
        return
    items=[]
    existing=[row for path in args.reuse for row in json.loads(path.read_text())]
    for L in args.levels:
        cut=1+np.log(6)/L
        for z in args.z:
            for label in range(2):
                _,B,_,_=state(label,1-(z+.5*np.log(L))/L)
                w,guess,solval=certificate_design(label,B,cut)
                rows=verified(label,L,B,w,guess,cut)
                item=package(label,L,z,B,w,rows)
                others=[dict(item,w=g['w'],faces=g['faces']) for g in existing if g['label']==label+1]
                item=min([item]+others,key=check)
                items.append(item)
                output(item)
                if args.certificates:
                    args.certificates.write_text(json.dumps(items,separators=(',',':'))+'\n')
                if args.show_cert: print(w,rows)
if __name__=='__main__': main()
