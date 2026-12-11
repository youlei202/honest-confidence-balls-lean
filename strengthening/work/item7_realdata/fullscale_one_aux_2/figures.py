"""One paired figure per dataset, with pointwise ±1 Monte Carlo SE."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from frame import *
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import Patch
from matplotlib.ticker import PercentFormatter
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':9.5,'pdf.fonttype':42,'axes.unicode_minus':True})
ink='#153141'; gray='#465e6c'; teal='#007969'; blue='#3e59a1'; brick='#ba5228'; gold='#8453a3'; grid='#d4dfe3'; shade='#f2ede6'
MODES=['known','estimated']
results=read('paired_results.csv')
def fetch(s,t,mode,m):
    z=sorted([v for v in results if v['source']==s and int(v['mult'])==t and v['covariance']==mode and v['method']==m],key=lambda v:int(v['n']))
    assert [int(v['n']) for v in z]==NS
    return z
def curve(ax,rs,metric,color,offset):
    for world in ['gauss_','']:
        y=np.array([float(r[world+metric]) for r in rs])
        sd=np.array([float(r[world+metric+'_se']) for r in rs])
        x=np.arange(4)+offset+(.031 if world else -.031)
        assert min(y-sd)>ax.get_ylim()[0] and max(y+sd)<ax.get_ylim()[1],(metric,rs[0]["source"],ax.get_ylim(),y)
        ax.errorbar(x,y,yerr=sd,color=color,lw=1.4 if world else 1.8,ls=(0,(3,2)) if world else '-',
                    marker='s' if world else 'o',mfc='white' if world else color,ms=4.7 if world else 4.2,
                    mew=1.0,elinewidth=1.15,capsize=2,capthick=1.0,zorder=3 if world else 4)
def render(chol):
    configs=DESIGNS[:2] if chol else DESIGNS[2:]
    nrow=len(configs)
    name='cholesterol' if chol else 'galaxy'
    fig,axs=plt.subplots(nrow,4,figsize=(15,7.1))
    fig.subplots_adjust(left=.124,right=.981,top=.705,bottom=.154,hspace=.45,wspace=.30)
    fig.text(.033,.943,'Total cholesterol by sex and age' if chol else 'Human spiral labels by model score',fontsize=20,weight='bold',color=ink)
    eligible=[sum(r['eligible']=='1' for r in results if r['source']==name and r['method']=='gated' and r['covariance']==mode) for mode in MODES]
    subtitle=('7,878 NHANES adults  ·  12 groups' if chol else '5,936 galaxies  ·  20 groups  ·  Favourably selected score range') + f"     /     Eligible cells out of 8, known covariance {eligible[0]}, estimated covariance {eligible[1]}"
    fig.text(.034,.883,subtitle,color=gray,fontsize=11)
    h=[Line2D([],[],color=ink,marker='o',lw=1.7,ms=5,label='Resampling'),
       Line2D([],[],color=ink,marker='s',mfc='white',lw=1.5,ls='--',ms=5,label='Gaussian'),
       Patch(facecolor=shade,edgecolor='#dbcec0',label='Ineligible coverage cell'),
       Line2D([],[],color=blue,lw=2.5,label='Trusted'),
       Line2D([],[],color=teal,lw=2.5,label='Gated'),
       Line2D([],[],color=brick,lw=2.5,label='Known covariance'),
       Line2D([],[],color=gold,lw=2.5,label='Estimated covariance')]
    fig.legend(handles=h,loc='upper left',bbox_to_anchor=(.027,.86),frameon=False,ncol=7,columnspacing=1.45,handlelength=2.2,labelcolor=ink,fontsize=9.6)
    titles=['Coverage · known','Coverage · estimated','Mean gated radius ratio','Precision-pool coverage']
    for j,(s,t) in enumerate(configs):
        for k,ax in enumerate(axs[j]):
            ax.spines[:].set_visible(False)
            ax.set_xlim(-.27,3.27)
            ax.set_xticks(range(4),['500','1,000','2,000','5,000'])
            ax.tick_params(length=0,pad=5,colors=gray,labelsize=9.3)
            ax.set_axisbelow(True)
            ax.grid(axis='y',color=grid,lw=.75)
            if j==0:ax.set_title(titles[k],fontsize=11.7,weight='bold',color=ink,pad=13)
            if k<2:
                mode=MODES[k]
                g=fetch(s,t,mode,'gated')
                for i,z in enumerate(g):
                    if z['eligible']=='0':
                        ax.axvspan(i-.48,i+.48,fc=shade,ec='none',zorder=-2)
                ax.set_ylim((.932,1.005) if k==0 else ((.898,1.005) if chol else (.49,1.015)))
                ax.set_yticks([.94,.96,.98,1.] if k==0 else ([.92,.94,.96,.98,1.] if chol else [.5,.6,.7,.8,.9,1.]))
                ax.yaxis.set_major_formatter(PercentFormatter(1,decimals=0))
                ax.axhline(.95,color=ink,lw=1.05,ls=':')
                curve(ax,fetch(s,t,mode,'trusted'),'coverage',blue,-.04)
                curve(ax,g,'coverage',teal,.04)
            else:
                if k==2:
                    ax.set_ylim(.635,1.025);ax.set_yticks([.7,.8,.9,1.]);ax.axhline(1,color=ink,lw=.9,ls=':')
                else:
                    ax.set_ylim((.48,1.02) if chol else (-.04,1.04));ax.set_yticks([.5,.6,.7,.8,.9,1.] if chol else [0,.25,.5,.75,1.]);ax.yaxis.set_major_formatter(PercentFormatter(1,decimals=0))
                    ax.axhline(.95,color=ink,lw=.9,ls=':')
                for mode,color,off in [('known',brick,-.04),('estimated',gold,.04)]:
                    curve(ax,fetch(s,t,mode,'gated' if k==2 else 'pool'),'mean_ratio' if k==2 else 'coverage',color,off)
        pos=axs[j,0].get_position()
        label='Routine assay' if chol else 'Model score'
        fig.text(.024,(pos.y0+pos.y1)/2,label+'\n'+f'm/n = {t}',color=ink,weight='bold',fontsize=10.7,va='center',linespacing=1.55)
    fig.text(.033,.064,'Horizontal axis shows trusted sample size n. Points show ±1 Monte Carlo SE, often smaller than the marker. Dotted lines mark 95% coverage or a radius ratio of 1.',color=gray,fontsize=9.6)
    fig.text(.033,.025,'100,000 resamples and 1,000,000 Gaussian draws per cell. Shading in the first two columns marks trusted coverage below 94.5%. The two right columns use the same cells.',color=gray,fontsize=9.6)
    for ext in ['pdf','png']:fig.savefig(name+'.'+ext,dpi=165,facecolor='white')
    plt.close(fig)
    print('Rendered',name,'from',len(configs)*4,'cells')
for chol in [True,False]:render(chol)
