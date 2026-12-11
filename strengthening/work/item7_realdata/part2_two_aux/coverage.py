"""Full Gaussian validation. The real-data script reads only the completed gate."""
from experiment import *
import time, multiprocessing as mp

BATCH=25000
WORKERS=4
def in_scope(rule,label,t):
    if not t: return True
    if label=='both_biased': return False
    return not ((rule.startswith(RA) and label=='A_biased') or (rule.startswith(RB) and label=='B_biased'))
def run(task):
    d,label,direction,t=task
    c=Config(d)
    b=c.bias(label,direction,t)
    # Common random numbers across lengths, directions, and labels within each d.
    rng=np.random.default_rng([SEED,d])
    counts={r:0 for r in RULES+DIAGNOSTICS}
    for start in range(0,N,BATCH):
        z=c.noise(rng,min(BATCH,N-start))
        z[:,:,1:]+=b
        balls,_=evaluate(c,z)
        for name,(r2,mu) in balls.items():
            assert np.isfinite(r2).all() and np.isfinite(mu).all()
            counts[name]+=int(np.count_nonzero(norm2(mu)<=r2))
    return [dict(d=d,case=label,direction=direction,length=t,rule=name,
                 in_rule_model=in_scope(name,label,t),**rate(k,N)) for name,k in counts.items()]

def minimum(rs):
    row=min(rs,key=lambda r:r['lower95'])
    return {k:v for k,v in row.items() if k not in ['in_rule_model']}|dict(cells=len(rs))
def main():
    assert cp(0,N)[1] < .0001 and cp(N,N)[0] > .9999 and cp(0,N)[0]==0 and cp(N,N)[1]==1
    assert all(r[0] < k/N < r[1] for k in (10, N//2, N-10) for r in (cp(k,N),))
    start=time.monotonic()
    print('seed',SEED,'M',N,'batch',BATCH,'workers',WORKERS,'nice',os.nice(0))
    print('input',SHA,'slack control alpha',CONTROL_ALPHA,'directions',DIRECTIONS,'lengths',LENGTHS)
    print('Per label / direction, zero length is a repeated clean control.')
    tasks=[(d,label,direction,t) for d in DIMS for label in LABELS for direction in DIRECTIONS for t in LENGTHS]
    records=[]
    with mp.get_context('fork').Pool(WORKERS) as p:
        for i,result in enumerate(p.imap(run,tasks),1):
            records+=result
            if i%10==0 or i==len(tasks):
                print(f'{i}/{len(tasks)} cells, {time.monotonic()-start:.1f}s',flush=True)
    assert len(records)==len(tasks)*(len(RULES)+len(DIAGNOSTICS))
    # Zero bias at the head of the both-biased series is also a null reference.
    write('coverage_single.csv',[r for r in records if r['case']!='both_biased'])
    write('coverage_both.csv',[r for r in records if r['case']=='both_biased'])
    mins=[]
    gate=[]
    for d in DIMS:
        for name in RULES+DIAGNOSTICS:
            subset=[r for r in records if r['d']==d and r['rule']==name]
            for case in LABELS:
                these=[r for r in subset if r['case']==case and r['length']>0]
                mins.append(minimum(these)|dict(assessment='valid' if these[0]['in_rule_model'] else 'outside'))
            good=[r for r in subset if r['case']!='both_biased' and r['in_rule_model']]
            low=minimum(good)
            passed=low['lower95']>=1-ALPHA
            gate.append(low|dict(decision='pass' if passed else 'fail',purpose='diagnostic' if name in DIAGNOSTICS else 'primary'))
            print(d,name,low['case'],low['direction'],low['length'],low['estimate'],low['lower95'],gate[-1]['decision'])
    write('coverage_minima.csv',mins)
    write('gate.csv',gate)
    print('complete',len(tasks),'cells',len(tasks)*N,'cell-draws with shared noise',round(time.monotonic()-start,2),'seconds')
if __name__=='__main__': main()
