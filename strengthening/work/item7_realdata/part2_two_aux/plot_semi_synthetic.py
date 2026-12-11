"""Matched semi-synthetic panels, with full lambda support shown for each outcome."""
from plot_real import ink,muted,orange,blue,violet,plt
from experiment import *
from matplotlib.lines import Line2D
def draw():
    panel=read('semi_synthetic_panel.csv')
    assert all(r['panel']=='semi-synthetic' and int(r['reps'])==100000 for r in panel)
    assert all(float(r['p_choose_hull'])==0 for r in panel if r['rule']==HYB)
    fig,axes=plt.subplots(2,3,figsize=(13.3,8.4))
    fig.subplots_adjust(left=.102,right=.972,top=.756,bottom=.228,wspace=.25,hspace=.34)
    fig.text(.046,.941,'Semi-synthetic results as B’s bias increases',fontsize=20,weight='bold')
    fig.text(.046,.897,f'{LEVEL}% target   /   A retains its full estimated bias. B is unbiased at λ = 0 and has its full estimated bias at λ = 1. Only λ = 0 satisfies the label assumption.',fontsize=10.6,color=muted)
    names={SCREEN:'Screened union and hybrid*',HULL:'Exact-pivot hull',CONTACT:'Manuscript',TR:'Trusted'}
    styles={SCREEN:(orange,'-',2.4),HULL:(blue,'-',2.2),CONTACT:(violet,(0,(6,3)),1.6),TR:(muted,(0,(2,2)),1.6)}
    legend=[Line2D([0],[0],label=names[r],color=styles[r][0],lw=styles[r][2],ls=styles[r][1]) for r in names]
    fig.legend(handles=legend,loc='upper left',bbox_to_anchor=(.04,.872),frameon=False,ncol=4,handlelength=3.4,columnspacing=2.4,fontsize=11)
    variables=[('coverage','Simulated coverage'),('p_smaller','Probability of a smaller radius'),('ratio_p50','Median radius / trusted radius')]
    ticks=np.array([0,.01,.05,.15,.3,.5,.75,1.])
    for i,d in enumerate(DIMS):
        desc='8 waves' if d==8 else '4 early waves'
        fig.text(.028,[.65,.335][i],desc,rotation=90,va='center',fontsize=12.5,weight='bold',color=ink)
        for j,(var,title) in enumerate(variables):
            ax=axes[i,j]
            if not i: ax.set_title(title,fontsize=12,pad=12,weight='bold',color=ink)
            for name in [TR,CONTACT,HULL,SCREEN]:
                rows=sorted([r for r in panel if int(r['d'])==d and r['rule']==name],key=lambda r:float(r['lambda_B']))
                assert len(rows)==33
                col=lambda v: np.array([float(r[v]) for r in rows])
                x=np.sqrt(col('lambda_B'))
                y=col(var)
                co,ls,lw=styles[name]
                # At zero the three coincident traces are identified explicitly in the caption.
                if j==1 and name in (TR,CONTACT):
                    assert not np.any(y)
                    continue
                if j==2 and name in (SCREEN,HULL):
                    ax.fill_between(x,col('ratio_p05'),col('ratio_p95'),color=co,alpha=.16,lw=0)
                if j<2:
                    field='coverage' if j==0 else 'smaller'
                    ax.fill_between(x,col(field+'_lo95'),col(field+'_hi95'),color=co,alpha=.21,lw=0)
                ax.plot(x,y,color=co,ls=ls,lw=lw,marker='o' if name in (HULL,SCREEN) else None,
                        markersize=2.6,markevery=2)
            ax.set_xticks(np.sqrt(ticks),['0','.01','.05','.15','.3','.5','.75','1'])
            ax.set_xlim(-.018,1.018)
            if j<2:
                ax.set_ylim(-.045,1.055)
                ax.set_yticks([0,.25,.5,.75,1],['0%','25%','50%','75%','100%'])
            else:
                ax.set_ylim(0,3.04)
                ax.set_yticks([0,.5,1,1.5,2,2.5,3],['0','0.5','1','1.5','2','2.5','3'])
            for side in ax.spines.values(): side.set_visible(False)
            ax.tick_params(axis='both',length=0,labelsize=9.5,pad=5)
            ax.set_axisbelow(True)
            ax.grid(axis='y',color='#D7E0E5',lw=.8)
    fig.text(.54,.158,'Fraction of B’s estimated bias retained, λ  (square-root spacing)',ha='center',fontsize=11,weight='bold')
    fig.text(.046,.103,'* The hybrid has no proof of honesty. It selected the screen in every draw. The probability in the middle column is zero for the trusted and manuscript rules.',size=9.9,color=muted)
    fig.text(.046,.071,'Each point uses 100,000 draws with the central benchmark as truth. Probability bands show pointwise 95% Monte Carlo intervals, often thinner than the lines.',size=9.9,color=muted)
    fig.text(.046,.039,'Radius shading spans the 5th to 95th percentiles. The trusted radius uses a calibration margin. Revealed-label results are in the semi-synthetic CSV.',size=9.9,color=muted)
    for ext in ('pdf','png'):
        fig.savefig(OUT/('semi_synthetic_panel.'+ext),dpi=165,metadata={'Creator':'Part 2 semi-synthetic analysis'})
    plt.close(fig)
    print('Saved semi-synthetic figure for',LEVEL,'from',len(panel),'rows')
if __name__=='__main__': draw()
