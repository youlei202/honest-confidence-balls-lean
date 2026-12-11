"""Gaussian simulation, n=1, raw unequal standard errors plus independent jitter.
The observed direction is the actual aligned-minus-trusted discrepancy.
No benchmark is taken as true for this simulation."""
from model import *
N=1000000
BLOCK=25000
def design(q):
    cells=[]
    for family,table,threshold,values in [
        ('free','curve_','crossing_',[0,3,10]),
        ('item1_weights','item1_weights_','item1_weights_crossing_',[0,2,4])]:
        last=float(read(threshold+q.tag+'.csv')[0]['last_hundredth'])
        data={float(x['epsilon']):x for x in read(table+q.tag+'.csv')}
        for e in values+[last]:
            row=data[e]
            w,G,r,t=map(float,[row[k] for k in ('weight','gate_length','r_inner','H_trough_s')])
            x=np.unique(np.r_[np.arange(0,12.01,.5),np.arange(14,40.1,2),e,t-.25,t,t+.25,3.,10.,
                              float(read('crossing_'+q.tag+'.csv')[0]['last_hundredth'])])
            quad=q.parts(x,w,G,r,order=(16,12,18))
            for s,(j,o) in zip(x,quad):
                cells.append((family,e,s,w,G*G,r*r,q.a,q.c*q.c,j+o,j,q.gateprob(s,G)))
    return cells
def lower(k,alpha=.05):
    return float(special.betaincinv(k,N-k+1,alpha)) if k else 0.
def simulate(tag):
    q=Quad(tag)
    data=selected(tag)
    obs=np.array([(float(row['aux'+tag+'_aligned'])-float(row['trusted_est']))/float(row['trusted_se']) for row in data])
    dirs={'first':np.eye(q.d)[0],'equal':np.ones(q.d)/np.sqrt(q.d),'observed':obs/np.linalg.norm(obs)}
    cells=design(q)
    args=np.ascontiguousarray(np.array([r[2:8] for r in cells],dtype=float))
    lib=ct.CDLL(str(ROOT/'mc.so'))
    count=lib.count;count.restype=None
    U=ndpointer(dtype='float64',flags='C_CONTIGUOUS')
    count.argtypes=[ct.c_int,U,ct.c_int,U,ndpointer(dtype='int64',flags='C_CONTIGUOUS')]
    results=[]
    extra=np.sqrt(q.q**2-q.ratios**2)
    print('d',q.d,'q',q.q,'N',N,'block',BLOCK,'cells',len(cells),'observed unit vector',dirs['observed'],flush=True)
    for k,(name,direction) in enumerate(dirs.items()):
        rng=np.random.Generator(np.random.PCG64(np.random.SeedSequence([SEED,q.d,k])))
        hits=np.zeros((len(cells),3),dtype=np.int64)
        for start in range(0,N,BLOCK):
            n=min(N-start,BLOCK)
            X=rng.normal(size=(n,q.d))
            Y=rng.normal(size=(n,q.d))*q.ratios
            D=Y+rng.normal(size=(n,q.d))*extra-X
            dot=lambda a,b:np.einsum('ij,ij->i',a,b)
            v=np.ascontiguousarray(np.stack((dot(X,X),dot(D,D),D@direction,dot(X,D),X@direction)))
            # Cross-check all event indicators on a small direct-vector subsample.
            if start==0:
                trial=np.zeros_like(hits);count(64,np.ascontiguousarray(v[:,:64]),len(cells),args,trial)
                for j,(s,w,g2,r2,a,c2) in enumerate(args):
                    dif=D[:64]+s*direction
                    T=dot(dif,dif)
                    inside=T<=g2
                    C=X[:64]+np.where(inside,w,np.minimum(1,a/T))[:,None]*dif
                    ok=dot(C,C)<=np.where(inside,r2,c2)
                    assert np.array_equal(trial[j],[ok.sum(),(inside&ok).sum(),inside.sum()])
            count(n,v,len(cells),args,hits)
        print('finished',name,flush=True)
        # Bonferroni over both surveys, all cells, all three directions and both endpoints.
        # 5000 exceeds the actual number of recorded H and J probabilities.
        assert len(cells)*3*2*2<=5000
        for info,(H,J,M) in zip(cells,hits):
            fam,e,s,w,g2,r2,a,c2,h,j,gate=info
            results.append(dict(aux=tag,d=q.d,family=fam,epsilon=e,direction=name,bias=s,n=N,
                H_count=H,H=H/N,H_L95=lower(H),H_L975=lower(H,.025),H_simul=lower(H,.05/5000),H_quad=h,
                J_count=J,J=J/N,J_L95=lower(J),J_simul=lower(J,.05/5000),J_quad=j,
                gate_count=M,gate=M/N,gate_exact=gate,inside_tolerance=int(s<=e)))
    save('simulation_'+tag+'.csv',results)
    summary=[]
    for fam,e in sorted(set((a['family'],a['epsilon']) for a in results)):
        rows=[a for a in results if a['family']==fam and a['epsilon']==e]
        h=min(rows,key=lambda a:a['H']);j=min([a for a in rows if a['inside_tolerance']],key=lambda a:a['J'])
        summary.append(dict(aux=tag,family=fam,epsilon=e,n_per_cell=N,cells=len(rows),min_H=h['H'],
            H_s=h['bias'],H_direction=h['direction'],H_L95=h['H_L95'],H_L975=h['H_L975'],H_simul=h['H_simul'],
            min_J_inside=j['J'],J_s=j['bias'],J_direction=j['direction'],J_L95=j['J_L95'],J_simul=j['J_simul'],
            worst_abs_H_error=max(abs(a['H']-a['H_quad']) for a in rows),
            worst_abs_J_error=max(abs(a['J']-a['J_quad']) for a in rows),
            worst_abs_gate_error=max(abs(a['gate']-a['gate_exact']) for a in rows),
            passed=int(min(h['H_L95'],j['J_L95'])>=LEVEL)))
    save('simulation_summary_'+tag+'.csv',summary)
    for row in summary:print(row,flush=True)
    assert all(row['passed'] for row in summary)
if __name__=='__main__':simulate(sys.argv[1])

