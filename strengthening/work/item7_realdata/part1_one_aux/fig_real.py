"""Observed-data figure. Only eligible balls are in the input."""
from common import *
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
from matplotlib.lines import Line2D
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,'pdf.fonttype':42,'axes.unicode_minus':True})
ink='#132f41'; gray='#495f6e'; teal='#006f67'; warm='#ad4329'; grid='#dbe5e9'
fig=plt.figure(figsize=(13.2,6.45))
fig.text(.043,.945,'The four observed discrepancies exceed their gates',fontsize=20,weight='bold',color=ink,va='top')
fig.text(.043,.876,'95% target  /  National vaccine uptake, January–May 2021  /  Only rules that passed the simulation screen are shown.',color=gray,fontsize=11)
a=fig.add_axes([.135,.248,.307,.501])
b=fig.add_axes([.589,.248,.373,.501])
fig.text(.043,.771,'Discrepancy and gate',color=ink,weight='bold',fontsize=13)
fig.text(.496,.771,'Benchmark margin by error scenario',color=ink,weight='bold',fontsize=13)
keys=['A_all','B_all','A_early','B_early']
balls=[r for r in read('real_balls.csv') if r['level']=='95' and r['method']=='gated']
scens=[r for r in read('real_scenarios.csv') if r['level']=='95']
for i,key in enumerate(keys):
    u,=[r for r in balls if r['config']==key]
    x,lo,hi,g=[float(u[k]) for k in ['discrepancy_se','discrepancy_min','discrepancy_max','gate_radius']]
    y=3.5-i
    a.plot([g,x],[y,y],lw=1.8,color='#a9bbbf',zorder=1)
    a.plot([lo,hi],[y,y],lw=5.5,color='#9cb7c7',solid_capstyle='butt')
    a.scatter([g],[y],marker='D',s=53,color=teal,zorder=4)
    a.scatter([x],[y],s=57,color=ink,zorder=4)
    a.text(g,y-.17,f'{g:.2f}',ha='center',va='top',color=teal,fontsize=9.2)
    a.text(x,y+.16,f'{x:.2f}',ha='center',va='bottom',color=ink,weight='bold',fontsize=9.5)
    for j,method in enumerate(['trusted_buffer','gated']):
        row=2*i+j
        yy=7-row
        b.text(-.61,yy,'Trusted +' if not j else 'Gated',ha='right',va='center',fontsize=10,color=gray if not j else ink,weight='normal' if not j else 'bold')
        for col,s in enumerate(SCENARIOS):
            v,=[r for r in scens if r['config']==key and r['method']==method and r['scenario']==s]
            margin=float(v['margin_se'])
            sens=v['rounding']=='can_flip'
            assert v['rounding']!='unresolved'
            color=('#e0f2ee' if margin>=0 else '#fbeae2')
            b.add_patch(Rectangle((col-.485,yy-.46),.97,.92,fc=color,ec='none'))
            label=f'{margin:+.2f}'.replace('-','−')+('*' if sens else '')
            b.text(col,yy,label,ha='center',va='center',color=teal if margin>=0 else warm,fontsize=10.4,weight='bold' if margin>=0 else 'normal')
    if i<3:
        b.axhline(yy-.5,color='white',lw=3)
        a.axhline(y-.5,color=grid,lw=.8)
a.set(xlim=(0,23),ylim=(0,4),xticks=[0,5,10,15,20],yticks=[3.5,2.5,1.5,.5])
a.set_yticklabels(['A   All  (11)','B   All  (8)','A   Early  (7)','B   Early  (4)'],color=ink,fontsize=10.6)
a.grid(axis='x',color=grid,lw=.8)
a.set_axisbelow(True)
a.set_xlabel('Euclidean distance in trusted SE units',color=gray,labelpad=7)
a.tick_params(axis='x',colors=gray)
b.set(xlim=(-.5,4.5),ylim=(-.5,7.5),xticks=np.arange(5),yticks=[])
b.set_xticklabels(['−10%','−5%','Base','+5%','+10%'],color=gray)
b.set_xlabel('Margin = radius − distance to benchmark, in trusted SE units',color=gray,labelpad=7)
for ax in (a,b):
    ax.spines[:].set_visible(False)
    ax.tick_params(length=0,pad=7)
handles=[Line2D([],[],marker='D',ls='',color=teal,label='Gate'),Line2D([],[],marker='o',ls='',color=ink,label='Observed'),
         Line2D([],[],lw=5,color='#9cb7c7',label='Rounding range')]
fig.legend(handles=handles,loc='lower left',bbox_to_anchor=(.039,.087),frameon=False,ncol=3,fontsize=9.7,handlelength=1.6,columnspacing=1.3,labelcolor=gray)
fig.text(.496,.11,'Inside (+)',color=teal,weight='bold',fontsize=10)
fig.text(.577,.11,'Outside (−)',color=warm,weight='bold',fontsize=10)
fig.text(.667,.11,'* Rounding can change inclusion.',color=gray,fontsize=10)
fig.text(.043,.042,'Early ends March 8. Trusted + uses 95.5% Gaussian calibration. Trusted estimates may differ by ±0.5 percentage point. Inclusion is descriptive.',color=gray,fontsize=9.6)
for ext in ['pdf','png']:fig.savefig('real_protection.'+ext,dpi=170,facecolor='white')
print('real_protection rendered from',len(balls),'gated decisions and',len(scens),'inclusion margins')
