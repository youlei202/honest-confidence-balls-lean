"""Semi-synthetic gain figure."""
from common import *
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.ticker import PercentFormatter
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,'pdf.fonttype':42,'axes.unicode_minus':True})
ink='#132f41'; gray='#495f6e'; teal='#00776b'; warm='#bc482d'; grid='#dbe5e9'; blue='#37589a'
rows=[r for r in read('semi_synthetic_gain.csv') if r['level']=='95']
def data(key,m,f):
    r=sorted((z for z in rows if z['config']==key and z['method']==m),key=lambda z:float(z['lambda_factor']))
    assert len(r)==52 and all(z['experiment']=='semi-synthetic' for z in r)
    return np.array([float(z['lambda_factor']) for z in r]),np.array([float(z[f]) for z in r])
fig,axes=plt.subplots(3,2,figsize=(12.8,9.55))
fig.subplots_adjust(left=.117,right=.964,top=.791,bottom=.137,hspace=.33,wspace=.17)
fig.text(.042,.951,'Semi-synthetic gains depend on how much bias remains',fontsize=19,weight='bold',color=ink)
fig.text(.042,.909,'At the full estimated bias (λ = 1), neither full-period sample produced a smaller gated ball in 50,000 draws.',color=gray,fontsize=11)
series=[('precision_pool','Precision pool','#aa4c23','-'),('test_then_pool','Test then pool','#335ca4','-'),
        ('bias_tolerance','Bias tolerance','#9b7519','--'),('robust_map_50','Mixture 50%','#97599c','-'),
        ('robust_map_80','Mixture 80%','#52356d','--'),('gated','Gated',teal,'-')]
handles=[Line2D([],[],color=c,ls=ls,lw=2.7 if m=='gated' else 1.9,label=lab) for m,lab,c,ls in series]
fig.legend(handles=handles,loc='upper left',bbox_to_anchor=(.035,.895),ncol=6,frameon=False,fontsize=10.1,labelcolor=ink,columnspacing=1.65,handlelength=2.3)
for col,key in enumerate(['A_all','B_all']):
    a,b,c=axes[:,col]
    base=key[0]
    norm=float(next(r for r in rows if r['config']==key)['plugin_norm'])
    a.set_title(f'Auxiliary {base}   /   full bias length {norm:.2f} SE',fontsize=12.5,color=ink,loc='left',weight='bold',pad=10)
    for ax in [a,b,c]:
        ax.spines[:].set_visible(False)
        ax.tick_params(length=0,colors=gray,pad=5,labelsize=9.3)
        ax.grid(axis='y',color=grid,lw=.8)
        ax.set_axisbelow(True)
        ax.set_xlim(-.008,1.018)
        ax.set_xticks([0,.1,.25,.5,.75,1],['0','0.1','0.25','0.5','0.75','1'])
        ax.axvline(1,color='#78929f',lw=1.2,ls=(0,(3,2)))
    for ax in [a,b]:
        ax.set_ylim(-.024,1.042)
        ax.set_yticks([0,.25,.5,.75,1])
        ax.yaxis.set_major_formatter(PercentFormatter(1,decimals=0))
    a.axhline(.95,ls=(0,(2,2)),lw=1.1,color=ink,zorder=1)
    for m,lab,color,ls in series:
        lam,v=data(key,m,'coverage')
        a.plot(lam,v,color=color,ls=ls,lw=2.55 if m=='gated' else 1.6)
    for k,txt,color,ls in [(key,'All waves',teal,'-'),(base+'_early','Through March 8',blue,'--')]:
        lam,v=data(k,'gated','p_smaller')
        b.plot(lam,v,lw=2.4,color=color,ls=ls,label=txt)
        b.scatter(1,v[-1],s=23,c=color,zorder=5,clip_on=False)
    b.legend(frameon=False,fontsize=9.4,labelcolor=ink,loc='upper right',bbox_to_anchor=(.995,1.044),handlelength=2.4)
    c.set_ylim(.685,1.052)
    c.set_yticks([.7,.8,.9,1.],['0.70','0.80','0.90','1.00'])
    c.axhline(1,color='#748c98',lw=1,ls=':')
    for f,lab,color,ls in [('covered_ratio_median','Median',teal,'-'),('covered_ratio_p95','95th percentile',warm,'--')]:
        lam,v=data(key,'gated',f)
        c.step(lam,v,where='mid',label=lab,lw=2.3,color=color,ls=ls)
    c.legend(frameon=False,fontsize=9.5,labelcolor=ink,loc='lower right',ncol=2,handlelength=2.5)
    c.set_xlabel(f'Bias fraction λ     (1 = estimated bias for {base})',labelpad=8,fontsize=10,color=ink)
axes[0,0].set_ylabel('Coverage\nAll waves',color=ink,fontsize=10.5,labelpad=9)
axes[1,0].set_ylabel('Chance of a smaller ball\nGated rule',color=ink,fontsize=10.5,labelpad=9)
axes[2,0].set_ylabel('Covered radius ratio\nGated rule, all waves',color=ink,fontsize=10.5,labelpad=9)
fig.text(.042,.057,'Semi-synthetic  /  Scenario-zero benchmark taken as truth. Both surveys are redrawn independently at each λ. Dotted line marks 95% coverage.',fontsize=9.6,color=gray)
fig.text(.042,.032,'Size compares with the exact 95% trusted radius. Bottom panels use covered draws only. Full results for both periods and all methods are in the CSV.',fontsize=9.6,color=gray)
for ext in ['pdf','png']:fig.savefig('semi_synthetic_gain.'+ext,dpi=170,facecolor='white')
print('semi-synthetic figure rendered from 95% grid of',len(rows),'rows')
