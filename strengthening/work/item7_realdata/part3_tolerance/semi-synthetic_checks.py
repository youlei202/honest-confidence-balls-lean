"""Final checks including the semi-synthetic benchmark-as-truth inputs."""
from model import *
from PIL import Image
from collections import defaultdict
import itertools
print('Input sha256',hashlib.sha256(INPUT.read_bytes()).hexdigest())
print('Including semi-synthetic markers. No realized ball is reported.')
raw=source()
m=read('semi-synthetic_positions.csv')
assert len(m)==20 and len({(r['aux'],r['window'],r['scenario']) for r in m})==20
# Select B again using groupwise sorting; compute lengths directly from inputs.
for tag in 'BA':
    q=Model(tag); key='aux'+tag
    waves=sorted(raw,key=lambda row:row[key+'_end'])
    chosen=[min(g,key=lambda row:(abs(int(row[key+'_gap_days'])),row['wave_end']))
            for _,g in itertools.groupby(waves,key=lambda row:row[key+'_end'])]
    assert [r['wave_end'] for r in chosen]==[r['wave_end'] for r in selected(tag)]
    for r in m:
        if r['aux']!=tag: continue
        factor=1+int(r['scenario'].strip('%'))/100
        sub=[a for a in chosen if r['window']=='all' or a['wave_end']<='2021-03-08']
        length=np.linalg.norm([(float(a[key+'_est'])-float(a[key+'_bench_own_date'])+(1-factor)*float(a['bench']))/
                               float(a['trusted_se']) for a in sub])
        assert abs(length-float(r['bias_length']))<1e-10
        assert min(float(r['check_H_trough']),float(r['check_J']))>.95249
    curve=read('curve_'+tag+'.csv');x=read('crossing_'+tag+'.csv')[0]
    assert len(curve)==len(set(a['epsilon'] for a in curve))
    assert all(abs(float(a['ratio'])-math.sqrt(float(a['kappa'])/stats.chi2.ppf(.95,q.d)))<1e-12 for a in curve)
    assert all(abs(float(a['fixed_ratio'])-float(curve[0]['ratio'] if float(a['fixed_J'])>=.95 else x['fixed_outer_ratio']))<1e-10 for a in curve)
    assert float(x['ratio_last'])<1<float(x['ratio_next'])
    assert float(x['last_hundredth'])<float(x['crossing'])<float(x['next_hundredth'])
    assert int(read('item1_weights_crossing_'+tag+'.csv')[0]['unresolved'])==0
    acc=read('verification_'+tag+'.csv')
    assert min(min(float(x[k]) for k in ('J','min_refined','H_chord_lower_float','tail_lower')) for x in acc)>.951
    assert max(max(float(x[k]) for k in ('order_diff','direct_J_diff','direct_H_diff')) for x in acc)<1e-7
    assert max(abs(float(x['ratio_diff'])) for x in read('multistart_'+tag+'.csv'))<1e-7
    sim=read('simulation_'+tag+'.csv')
    assert len(sim)==1035
    for k,g in itertools.groupby(sim,key=lambda x:(x['family'],x['epsilon'],x['direction'])):
        group=list(g)
        assert set(np.arange(0,12.01,.5)).issubset({float(v['bias']) for v in group})
        assert float(k[1]) in [float(v['bias']) for v in group]
    for x in sim:
        for event in ['H','J']:
            k=int(x[event+'_count']);n=int(x['n'])
            assert n>=200000 and abs(k/n-float(x[event]))<1e-12
            if event=='H' or int(x['inside_tolerance']):
                L=float(x[event+'_L95'])
                assert abs(stats.binom.sf(k-1,n,L)-.05)<1e-8 and L>.95
                assert float(x[event+'_simul'])>.95
    print(tag,'curve',len(curve),'rules checked',len(acc),'MC cells',len(sim),
          'min H',min(float(x['H']) for x in sim),'min L95',min(float(x['H_L95']) for x in sim),
          'lowest simultaneous limit',min(float(x['H_simul']) for x in sim))
    print('largest order change',max(float(r['order_diff']) for r in acc),
          'largest direct change',max(max(float(r['direct_H_diff']),float(r['direct_J_diff'])) for r in acc))
    for window in ('all','through_Mar08'):
        entries=[r for r in m if r['aux']==tag and r['window']==window]
        print(tag,window,[(r['scenario'],round(float(r['bias_length']),5)) for r in entries])
assert (ROOT/'semi-synthetic_tolerance.pdf').read_bytes().startswith(b'%PDF')
with Image.open('semi-synthetic_tolerance.png') as im:
    assert im.size==(2730,1820)
    im.verify()
print('PASS')

