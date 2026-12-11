"""Check the report, graphics and the exact counts used in the opening table."""
from pathlib import Path
import sys,re
sys.path.insert(0,str(Path(__file__).resolve().parent))
from frame import *
from PIL import Image
text=(ROOT/'REPORT.md').read_text()
paths=re.findall(r'\]\(([^)]+)\)',text)
assert all((ROOT/p).is_file() for p in paths)
print('Verified',len(paths),'report links.')
for name in ['cholesterol','galaxy']:
    with Image.open(ROOT/(name+'.png')) as im:
        print(name,'PNG',im.size);im.verify()
    assert (ROOT/(name+'.pdf')).read_bytes().startswith(b'%PDF-')
rows=read('paired_results.csv')
lines=[l for l in text.splitlines() if l.startswith(('| NHANES |','| Galaxies |'))]
assert len(lines)==32
names={'Routine assay':'cholesterol','Model score':'galaxy'}
for line in lines:
    cols=[c.strip() for c in line.split('|')[1:-1]]
    assert len(cols)==12
    ss=names[cols[1]]
    t=int(cols[2]);n=int(cols[3].replace(',',''));mode=cols[5].lower()
    subset={r['method']:r for r in rows if r['source']==ss and int(r['mult'])==t and int(r['n'])==n and r['covariance']==mode}
    tr,g=subset['trusted'],subset['gated']
    assert (cols[6]=='Eligible')==(float(tr['coverage'])>=.945)
    assert abs(float(cols[4])-float(g['B_W']))<=.000501
    for ix,(met,field,err,unit) in enumerate([(tr,'coverage','coverage_se',100),(g,'coverage','coverage_se',100),(g,'paired_diff','paired_se',100),(g,'joint','joint_se',100),(g,'covered_median','covered_median_se',1)]):
        for obs,prefix in zip(cols[7+ix].split('<br>'),['','gauss_']):
            v,e=obs.replace('†','').split('±')
            for shown,key in [(v,field),(e,err)]:
                assert abs(float(shown)-unit*float(met[prefix+key]))<=(.000051 if unit==1 else .000501)
            if field=='coverage':assert ('†' in obs)==bool(int(met[prefix+'flag3']))
print('Verified all 32 opening rows and all 320 estimates with their Monte Carlo errors.')
for ln in (ROOT/'tables.sha256').read_text().splitlines():
    sha,name=ln.split()
    assert sha==hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
print('Verified every CSV against tables.sha256.')
if '--clean' in sys.argv:
    temp=ROOT/'.sufficient'
    for row in read('draw_hashes.csv'):
        p=temp/('d%s_%s.npz'%(row['dataset'],row['block']))
        p.unlink(missing_ok=True)
    for src,t in DESIGNS:
        for n in NS:(temp/f'{src}_{t}_{n}_counts.csv').unlink(missing_ok=True)
    if temp.is_dir() and not any(temp.iterdir()):temp.rmdir()
    print('Removed generated sample blocks and duplicate per-cell files. Digests and counts retained.')
print('PASS')
