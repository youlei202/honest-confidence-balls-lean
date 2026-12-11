"""One two-panel figure, with semi-synthetic scenario positions along the same axes."""
from model import read
import matplotlib
matplotlib.use('Agg')
from matplotlib import pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.ticker import FormatStrFormatter
import numpy as np
ink='#172d40';muted='#4b6071';subtle='#dbe2e7';blue='#006bba';amber='#ac4508';teal='#08786c';purple='#69469a'
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,'text.color':ink,'axes.labelcolor':ink,
    'xtick.color':muted,'ytick.color':muted,'axes.spines.top':False,'axes.spines.right':False,
    'axes.edgecolor':'#99a8b5','axes.linewidth':.75,'axes.axisbelow':True,'pdf.fonttype':42,
    'mathtext.fontset':'dejavusans','lines.solid_capstyle':'round'})
fig=plt.figure(figsize=(13.65,9.1),facecolor='white')
fig.text(.075,.949,'Bias tolerance and the 95% joint radius',fontsize=21,fontweight='bold')
fig.text(.075,.911,'One auxiliary survey per panel. Each ratio compares the radius with the trusted-only radius in the same dimension.',fontsize=11,color=muted)
line=lambda color,style,lw: Line2D([0],[0],color=color,linestyle=style,lw=lw)
fig.legend([line(blue,'-',2.6),line(amber,(0,(5,2)),2.1),line(teal,(0,(2,2)),2.1),line(ink,'-',.95)],
    ['Recalibrated at each ε','Fixed at ε = 0','Lower bound for all honest balls','Trusted-only ratio'],
    loc='center left',bbox_to_anchor=(.068,.868),frameon=False,ncol=4,handlelength=3,columnspacing=2.1,fontsize=10)
M=read('semi-synthetic_positions.csv')
for i,tag in enumerate('BA'):
    le=.075+i*.478; wd=.405
    data=read('curve_'+tag+'.csv');base=read('crossing_'+tag+'.csv')[0];lower=read('lower_bound_'+tag+'.csv')
    def col(rows,key):return np.array([float(row[key]) for row in rows])
    e=col(data,'epsilon');r=col(data,'ratio');bound=col(lower,'ratio_lower')
    jump=float(base['fixed_last_epsilon']);outer=float(base['fixed_outer_ratio']);last=float(base['last_hundredth'])
    d=int(base['d'])
    ax=fig.add_axes((le,.448,wd,.325))
    fig.text(le,.798,f'Auxiliary {tag}   ·   d = {d}',fontsize=14,fontweight='bold')
    fig.text(le+wd,.798,f'Ratio at zero  {r[0]:.3f}',ha='right',color=blue,fontsize=11,fontweight='bold')
    ax.set_xlim(-.2,34);ax.set_ylim(.65,1.027)
    ax.set_xticks(np.arange(0,35,5));ax.set_yticks(np.arange(.65,1.011,.05));ax.yaxis.set_major_formatter(FormatStrFormatter('%.2f'))
    ax.grid(axis='y',color=subtle,lw=.65)
    if i==0:ax.set_ylabel('Joint radius / trusted radius',labelpad=9)
    ax.tick_params(length=3,labelsize=9)
    ax.axhline(1.,color=ink,lw=.9)
    ax.plot(col(lower,'epsilon'),bound,color=teal,ls=(0,(2,2)),lw=2.1)
    ax.plot([0,jump,jump,34],[r[0],r[0],outer,outer],color=amber,lw=2.,ls=(0,(5,2)))
    ax.plot(e,r,color=blue,lw=2.6)
    ax.plot(last,1.,'o',mec=blue,mfc='white',mew=1.6,ms=6,zorder=6)
    ax.annotate(f'Last hundredth below 1\nε = {last:.2f}',(last,1),xytext=(last-.05,.916),
                ha='center' if not i else 'right',va='top',fontsize=9.5,color=blue,
                arrowprops=dict(arrowstyle='-',shrinkA=3,shrinkB=5,color=blue,lw=.85))
    # Show the fixed-rule jump at its own scale, with an open point on its right limit.
    ins=ax.inset_axes([.49,.105,.45,.384])
    ins.set_xlim(-.008,.56);ins.set_ylim(.692,1.034)
    ins.set_xticks([0,.55],['0','0.55']);ins.set_yticks([.75,1.],['0.75','1.00'])
    ins.tick_params(axis='both',labelsize=8,pad=2,length=2.5)
    ins.axhline(1.,color=ink,lw=.7)
    ins.plot(e,r,color=blue,lw=1.85)
    ins.plot([0,jump,jump,.56],[r[0],r[0],outer,outer],color=amber,lw=1.7,ls=(0,(5,2)))
    ins.scatter([jump,jump],[r[0],outer],s=19,facecolors=[amber,'white'],edgecolors=amber,zorder=8)
    ins.text(jump+.018,.878,f'ε = {jump:.3f}',va='center',color=amber,fontsize=8.5)
    ins.text(.03,.81,'Near zero',transform=ins.transAxes,fontsize=8.8,color=muted)
    # Aligned strips encode marker abscissas independently of the vertical radius scale.
    strip=fig.add_axes((le,.168,wd,.16))
    strip.set_xlim(ax.get_xlim());strip.set_ylim(-.55,4.55)
    strip.set_xticks(np.arange(0,35,5));strip.tick_params(axis='x',length=3,labelsize=9)
    strip.set_yticks(range(5),['+10%','+5%','0%','−5%','−10%'])
    strip.tick_params(axis='y',length=0,pad=7,labelsize=9)
    strip.grid(axis='y',color=subtle,lw=.65)
    strip.set_xlabel('Bias length ε in trusted standard-error units',fontsize=10,labelpad=7)
    for m in M:
        if m['aux']!=tag:continue
        x=float(m['bias_length']);y=2-int(m['scenario'][:-1])//5
        all_dates=m['window']=='all'
        color=ink if all_dates else purple
        strip.plot(x,y,marker='o' if all_dates else 'D',ms=6.6 if all_dates else 5.7,mec=color,mew=1.4,
                   mfc=color if all_dates else 'white',zorder=5)
        if y==2:
            strip.annotate(f'{x:.2f}',(x,y),xytext=(8,0),textcoords='offset points',ha='left',va='center',
                           color=color,fontsize=9.5,fontweight='bold',bbox=dict(facecolor='white',edgecolor='none',pad=.6))
    print('semi-synthetic',tag,'n_curve',len(e),'lower',len(bound),'jump',jump,'last',last)
fig.text(.075,.368,'Semi-synthetic positions by benchmark scenario',fontsize=12,fontweight='bold')
fig.legend([Line2D([0],[0],marker='o',mfc=ink,mec=ink,color='none',ms=7),
            Line2D([0],[0],marker='D',mfc='white',mec=purple,mew=1.5,color='none',ms=6)],
           ['All selected waves','Through 8 March 2021'],loc='center right',bbox_to_anchor=(.967,.373),
           frameon=False,ncol=2,handlelength=1.1,columnspacing=2.1,fontsize=10)
fig.text(.075,.061,'Each scenario treats its benchmark as truth. Early markers use 4 of 8 coordinates for B and 7 of 11 for A. The curves use every selected wave.',fontsize=9.5,color=muted)
fig.text(.075,.036,'The continuous-weight search targets 95.25% for coverage and joint success. Crossings depend on this choice. The data do not establish coverage.',fontsize=9.5,color=muted)
for ext in ['png','pdf']:
    fig.savefig('semi-synthetic_tolerance.'+ext,dpi=200,facecolor='white')
plt.close(fig)

