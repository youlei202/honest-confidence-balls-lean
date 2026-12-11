"""Figure for the observed panels. No use of the benchmark to generate data."""
from experiment import *
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

ink='#142D40'
muted='#486075'
teal='#00766E'
blue='#2865A4'
orange='#B44217'
violet='#775699'
light='#EDF2F5'
order=(TR,RA,RB,SCREEN,HULL,HYB,CONTACT)
labels=['Trusted','Trusted + A','Trusted + B','Screened union','Exact-pivot hull','Hybrid*','Manuscript']
actions=['Unused','Assume A','Assume B','Keep B, reject A','Keep both','Keep B, reject A','Unused']
colors=[muted,muted,muted,orange,blue,orange,violet]
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,'text.color':ink,'axes.labelcolor':ink,
                     'xtick.color':muted,'ytick.color':muted,'pdf.fonttype':42})
def draw():
    data={(int(r['d']),r['rule']):r for r in read('real_balls.csv')}
    fig=plt.figure(figsize=(12.8,8.65),facecolor='white')
    fig.text(.04,.952,'Benchmark inclusion across the matched waves',size=20,weight='bold')
    fig.text(.04,.911,f'{LEVEL}% target   /   Each cell compares a full benchmark vector with one observed ball. The trusted estimates are rounded to whole percents.',color=muted,size=10.6)
    for d,y in [(8,.539),(4,.157)]:
        ax=fig.add_axes([.04,y,.927,.335])
        ax.set(xlim=(0,15.65),ylim=(-.65,8.15))
        ax.axis('off')
        title='All 8 waves  ·  11 January to 10 May 2021' if d==8 else '4 waves through 8 March  ·  last retained date 1 March 2021'
        ax.text(0,7.72,title,weight='bold',fontsize=13,va='center')
        ax.text(0,6.72,'Rule',weight='bold')
        ax.text(2.65,6.72,'Radius / trusted radius',weight='bold')
        ax.text(7.34,6.72,'Labels',weight='bold')
        ax.text(12.97,7.72,'Benchmark inside the ball?',ha='center',weight='bold',size=11)
        for k,lab in enumerate(['−10%','−5%','Base','+5%','+10%']):
            ax.text(10.85+k*1.06,6.72,lab,weight='bold',ha='center')
        ax.axhline(6.47,color='#C1CDD5',lw=.9)
        ax.axhline(3.5,color='#C1CDD5',lw=.8)
        ax.vlines(2.65+2.17,-.39,6.38,color='#95A5AE',ls=(0,(3,2)),lw=.9)
        for i,(rule,lab,act,co) in enumerate(zip(order,labels,actions,colors)):
            r=data[d,rule]
            if rule in (SCREEN,HYB): assert r['kept']=='B' and r['rejected']=='A'
            j=6-i
            ax.text(0,j,lab,va='center',size=10.7)
            ax.text(7.34,j,act,va='center',color=muted)
            ratio=float(r['ratio_to_trusted'])
            ax.barh(j,ratio*2.17,left=2.65,height=.36,color=co)
            ax.text(2.65+ratio*2.17+.095,j,f'{ratio:.3f}',va='center',color=co,fontsize=10,weight='bold',bbox=dict(facecolor='white',edgecolor='none',pad=.28))
            for k,key in enumerate(SCEN_IDS):
                inside=r['inside_'+key]=='True'
                x=10.85+k*1.06
                ax.add_patch(Rectangle((x-.50,j-.422),1.,.844,fc=teal if inside else light,ec='none'))
                ax.text(x,j,'Yes' if inside else 'No',va='center',ha='center',color='white' if inside else muted,
                        weight='bold' if inside else 'normal',fontsize=9.6)
    fig.text(.04,.098,'The dashed line marks the trusted radius. Trusted and revealed-label comparators use a small calibration margin.',color=muted,size=10)
    fig.text(.04,.067,'* The hybrid has no proof of honesty. It chose the screened union in both panels. The manuscript used its trusted-only fallback.',color=muted,size=10)
    fig.text(.04,.036,'Scenario shifts are relative to the central benchmark. These comparisons describe one realization and do not estimate coverage.',color=muted,size=10)
    for ext in ('pdf','png'):
        fig.savefig(OUT/('real_balls.'+ext),dpi=165,metadata={'Creator':'Part 2 analysis'})
    plt.close(fig)
    print('Saved observed figure for',LEVEL,'from',len(data),'rows')
if __name__=='__main__': draw()
