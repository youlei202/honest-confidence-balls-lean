"""Generate vector figures, coverage tables and supplement from completed points."""
import argparse
from collections import Counter
import json
from math import exp, log, sqrt
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import PercentFormatter
from matplotlib.lines import Line2D
import numpy as np
from design import ROOT, configurations

BLUE='#343f81'
RED='#a53b31'
GREY='#737373'
PALETTE=['#acb8cc','#7f92b0','#536c99','#304b7a','#222d52']

plt.rcParams.update({'font.family':'serif','mathtext.fontset':'stix','pdf.fonttype':42,
                     'font.size':9,'axes.spines.top':False,'axes.spines.right':False,
                     'legend.frameon':False,'legend.fontsize':7.5,'axes.titlesize':9,
                     'lines.linewidth':1.45,'figure.dpi':150})


def filter_by(rows,part,**criteria):
    return [r for r in rows if r['config']['part']==part and
            all(r['config'].get(k)==v for k,v in criteria.items())]


def coordinates(rows,x,fn):
    ordered=sorted(rows,key=lambda r:r['config'][x])
    return [r['config'][x] for r in ordered],[fn(r) for r in ordered]


def rad(row,method,q='median',unit='L'):
    return row['methods'][method]['radius_'+unit][q]


def rate(row,method):
    return row['methods'][method]['coverage']['rate']


def draw(ax,rows,x,fn,**style):
    if rows:
        a,b=coordinates(rows,x,fn)
        ax.plot(a,b,**style)


def axes_style(ax,x,y,title):
    ax.set(xlabel=x,ylabel=y,title=title)
    ax.grid(axis='y',color='#e5e5e5',lw=.65)
    if ax.get_legend_handles_labels()[0]:
        ax.legend(loc='best')


def finish(fig,path,status):
    if status:
        fig.suptitle(status,fontsize=9,color=GREY)
    temp=path.with_suffix('.pdf.tmp')
    fig.savefig(temp,format='pdf',
                metadata={'Creator':'Confidence balls simulation suite','CreationDate':None})
    plt.close(fig)
    temp.replace(path)


def write_text(path, contents):
    temp=path.with_suffix(path.suffix+'.tmp')
    temp.write_text(contents,encoding='utf-8')
    temp.replace(path)


def single(rows,dest,status):
    fig,ax=plt.subplots(1,2,figsize=(8.6,3.55),layout='constrained')
    d=25
    practical=filter_by(rows,'1A',d=d,L=-log(.05))
    critical=filter_by(rows,'1B')
    for method,legend,color,style in [('proposed','Adaptive',BLUE,'-'),('trusted','Trusted',GREY,':'),
                                      ('pooled_zero','Zero-bias pool',RED,'--')]:
        draw(ax[0],practical,'c',lambda r:rad(r,method),label=legend,color=color,ls=style)
    if practical:
        inset=ax[0].inset_axes([.49,.18,.46,.39])
        for method,color in [('proposed',BLUE),('trusted',GREY),('pooled_zero',RED)]:
            draw(inset,practical,'c',lambda r:rate(r,method),color=color,lw=1)
        inset.axhline(.95,color=GREY,lw=.6,ls=':')
        inset.set(ylim=(0,1.05),title='Coverage')
        inset.set_yticks([0,.5,1.])
        inset.tick_params(labelsize=7)
    if critical:
        levels=sorted({r['config']['L'] for r in critical})
        samples=filter_by(critical,'1B',L=levels[-1])
        draw(ax[1],samples,'c',lambda r:r['theory']['value'],color='black',ls='--',label=r'$P_1(c^2)$')
        for L,col in zip(levels,PALETTE):
            samples=filter_by(critical,'1B',L=L)
            draw(ax[1],samples,'c',lambda r:rad(r,'proposed','q99'),color=col,label=fr'$L={L}$')
            if L in (levels[0],levels[-1]):
                draw(ax[1],samples,'c',lambda r:rad(r,'proposed'),color=col,ls=':')
                draw(ax[1],samples,'c',lambda r:r['theory']['ideal_gram_envelope'],
                     color=col,ls='-.',alpha=.8)
    axes_style(ax[0],'Scaled bias $c$',r'$n\operatorname{rad}^2/L$',r'$d=25$, $\delta=.05$')
    if practical:
        ax[0].legend(loc='center left')
    axes_style(ax[1],'Scaled bias $c$',r'$n\operatorname{rad}^2/L$','Critical regime')
    finish(fig,dest/'sim-single-auxiliary.pdf',status)


def labels(rows,dest,status):
    fig,ax=plt.subplots(2,2,figsize=(8.3,5.75),sharex=True,layout='constrained')
    study=filter_by(rows,'2B')
    levels=sorted({r['config']['L'] for r in study})
    for i,beta in [(1,4.805),(2,4.104)]:
        radius,detection=ax[i-1]
        nominal=filter_by(study,'2B',label=i)
        if nominal:
            largest=max(r['config']['L'] for r in nominal)
            theory=filter_by(nominal,'2B',L=largest)
            contact=theory[0]['theory']['contact']
            for side in (True,False):
                branch=[p for p in theory if (p['config']['c']**2<contact**2-2e-6)==side]
                draw(radius,branch,'c',lambda r:r['theory']['value'],color='black',
                     ls='none' if status else '--',marker='x' if status else None,
                     label='Limit' if side else None)
            radius.axvline(contact,color=GREY,lw=.85,ls=':')
            detection.axvline(contact,color=GREY,lw=.85,ls=':')
            for L,col in zip(levels,PALETTE):
                values=filter_by(nominal,'2B',L=L)
                style={'color':col,'marker':'.','ls':'none'} if status else {'color':col}
                draw(radius,values,'c',lambda r:rad(r,'proposed'),
                     label=fr'$L={L}$',**style)
                draw(detection,values,'c',lambda r:r['methods']['flag_proposed_correct']['rate'],
                     **style)
                wrong=filter_by(study,'2B',L=L,label=3-i)
                draw(detection,wrong,'c',lambda r:r['methods']['flag_proposed_wrong']['rate'],
                     color=col,ls='none' if status else ':',marker='+' if status else None,lw=.85)
                if values:
                    c_trans=sqrt(max(0,contact**2-beta*log(L)/L))
                    detection.axvline(c_trans,color=col,lw=.7,ls='--',alpha=.75)
        axes_style(radius,'Scaled bias $c$' if i==2 else '',r'Median $n\operatorname{rad}^2/L$',f'Reliable label {i}')
        axes_style(detection,'Scaled bias $c$' if i==2 else '',f'Pass rate for label {i}',
                   'Nominal (solid), competing (dotted)')
        detection.set(ylim=(-.02,1.02))
        detection.yaxis.set_major_formatter(PercentFormatter(1))
    finish(fig,dest/'sim-label-jump.pdf',status)


def multisource(rows,dest,status):
    fig,ax=plt.subplots(1,2,figsize=(8.6,3.45),layout='constrained')
    angles=[(-1,BLUE),(0,RED),(1,'#4d7463')]
    d_styles={5000:'-.',20000:':',50000:'-'}
    plotted=set()
    for h,color in angles:
        reference=filter_by(rows,'3A',d=1000,L=-log(.05),h=h)
        draw(ax[0],reference,'p',lambda r:r['theory']['value'],color=color,ls='--')
        for d,style in d_styles.items():
            part=filter_by(rows,'3A',d=d,L=-log(.05),h=h)
            if part:
                plotted.add(d)
                draw(ax[0],part,'p',lambda r:rad(r,'proposed',unit='d'),color=color,ls=style)
    if filter_by(rows,'3A',d=1000,L=-log(.05)):
        analog=filter_by(rows,'3A',d=1000,L=-log(.05))[0]
        ax[0].axhline(rad(analog,'proposed',unit='d'),color=GREY,lw=.8,alpha=.72)
    handles=[Line2D([],[],color=color,label=f'$h={h}$') for h,color in angles]
    handles.append(Line2D([],[],color='black',ls='--',label='Limit'))
    for d,style in d_styles.items():
        if d in plotted:
            handles.append(Line2D([],[],color='black',ls=style,label=f'$d={d:,}$'))
    ax[0].legend(handles=handles,ncols=2,loc='best',fontsize=7)
    reliable=filter_by(rows,'3B')
    for j in (1,2,3):
        part=filter_by(reliable,'3B',q=j)
        if not part: continue
        r=part[0]
        lo,hi=r['theory']['value'],r['theory']['upper']
        ax[1].plot([j,j],[lo,hi],color='#aab4c2',lw=5,zorder=1)
        ax[1].scatter(j,max(rad(r,'proposed','q95') for r in part),color=BLUE,s=24,zorder=3,
                      label='Worst empirical 95% quantile' if j==1 else None)
        ax[1].scatter(j,rad(r,'oracle','q95'),color=RED,s=24,marker='^',zorder=3,
                      label='Revealed reliable set' if j==1 else None)
    if reliable:
        ax[1].axhline(rad(reliable[0],'trusted'),color=GREY,ls=':',label='Trusted')
        ax[1].plot([],[],color='#aab4c2',lw=5,label='Limit enclosure')
    ax[1].set_xticks([1,2,3])
    axes_style(ax[0],'Bias strength $p$',r'$n\operatorname{rad}^2/d$',r'$\delta=.05$')
    axes_style(ax[1],'Required reliable auxiliaries $q$',r'$n\operatorname{rad}^2/L$',r'$d=40$, $\delta=.05$')
    finish(fig,dest/'sim-multisource-geometry.pdf',status)


def transfer(rows,dest,status):
    fig,ax=plt.subplots(4,4,figsize=(9,8.5),sharex=True,layout='constrained')
    laws=[('gaussian',BLUE,'Gaussian'),('laplace','#4d7463','Laplace'),
          ('student5',RED,r'Student $t_5$')]
    controls=filter_by(rows,'4S')
    for i,d in enumerate((20,40)):
        for j,c in enumerate((0.,2.73,3.15,3.8)):
            coverage,radius=ax[2*i,j],ax[2*i+1,j]
            part=filter_by(rows,'4',c=c,d=d)
            for law,color,_ in laws:
                for known,style in [('known','-'),('estimated','--')]:
                    subset=filter_by(part,'4',law=law)
                    draw(coverage,subset,'n',lambda r:rate(r,known),color=color,ls=style,marker='.')
                    draw(radius,subset,'n',lambda r:rad(r,known),color=color,ls=style,marker='.')
            control=controls if d==20 and c==3.15 else []
            if control:
                for r in control:
                    for method,marker in [('known','o'),('estimated','s')]:
                        coverage.scatter(r['config']['n'],rate(r,method),color=BLUE,marker=marker,s=16)
                        radius.scatter(r['config']['n'],rad(r,method),color=BLUE,marker=marker,s=16)
            coverage.axhline(.95,color=GREY,lw=.8,ls=':')
            values=[rate(r,k) for r in part+control for k in ('known','estimated')]
            lower=min(.94,min(values,default=.95)-.025)
            coverage.set(ylim=(max(0.,lower),1.01),xscale='log')
            coverage.yaxis.set_major_formatter(PercentFormatter(1))
            radius.set(xscale='log')
            axes_style(coverage,'','Coverage' if j==0 else '',f'$d={d}$, $c={c:g}$')
            axes_style(radius,'Sample size $n$' if i==1 else '',
                       r'Median $n\operatorname{rad}^2/L$' if j==0 else '','')
    ax[0,0].legend(handles=[Line2D([],[],color=color,label=legend) for _,color,legend in laws],
                   loc='lower right')
    finish(fig,dest/'sim-non-gaussian-transfer.pdf',
           (status+' · ' if status else '')+'Known covariance (solid), estimated covariance (dashed); S16 schedule (circles, squares)')


FIGURES=('single-auxiliary','label-jump','multisource-geometry','non-gaussian-transfer')

def representative(rows,part):
    choices=filter_by(rows,part)
    if part=='4S': return choices
    if not choices: return []
    if part=='3A':
        return [r for d in (1000,50000) for r in filter_by(choices,'3A',d=d,p=2.,h=0,L=-log(.05))]
    ideal={'1A':{'d':25,'c':0.,'L':-log(.05)},'1B':{'d':80,'c':0.},
           '2A':{'d':40,'c':2.73,'label':1},'2B':{'L':80,'c':3.15,'label':1},
           '2C':{'perturb':.01,'c':3.15,'label':1},'3A':{'d':1000,'p':2.,'h':0},
           '3B':{'q':2,'c':3.},'4':{'n':10000,'c':3.15,'law':'student5','d':20}}
    rows=[min(choices,key=lambda r:sum(r['config'].get(k)!=v for k,v in ideal[part].items()))]
    if part=='2A':
        cited=filter_by(choices,'2A',d=40,L=-log(.01),c=3.35)
        if cited and cited[0]!=rows[0]:
            rows.append(cited[0])
    return rows


def setting(c):
    if c['part']=='3A':
        desc=fr"$d={c['d']},\,p={c['p']:g},\,h={c['h']}$"
    elif c['part']=='3B':
        desc=fr"$q={c['q']},\,c={c['c']:g}$, {c['placement']}"
    elif c['part'] in ('4','4S'):
        desc=fr"$d={c['d']},\,n={c['n']},\,c={c['c']:g}$, {c['law']}"
    else:
        desc=fr"$d={c['d']},\,L={c['L']:.2f},\,c={c['c']:g}$"
        if 'label' in c: desc+=f", label {c['label']}"
        if c.get('perturb'): desc+=fr", $\|\Delta\Gamma\|_F={c['perturb']}$"
    return desc


def percent(x):
    return f'{100*x:.2f}'


def tables(rows,folder):
    lines=[r'\begingroup',r'\footnotesize',r'\setlength{\tabcolsep}{3pt}',
           r'\begin{longtable}{@{}lrrrrrr@{}}',r'\toprule',
           r'Method & Cov. [95\% CI] & Joint lim. & Cov. $\leq R_T^2$ & Cov. $\leq t$ & Small & $q_{1-\delta}|_{\rm cov}$ \\',
           r'\midrule',r'\endhead']
    radii=[r'\begingroup',r'\small',r'\begin{longtable}{@{}lrrr@{}}',r'\toprule',
           r'Method & Median & $q_{.95}$ & $q_{1-\delta}$ \\',r'\midrule',r'\endhead']
    for part in ('1A','1B','2A','2B','2C','3A','3B','4','4S'):
        for r in representative(rows,part):
            cfg=r['config']
            finite=cfg.get('finite_target_radius2')
            threshold=f', $t={finite:.4g}$' if finite is not None else ''
            lines.append(fr'\multicolumn{{7}}{{@{{}}l}}{{{part}: {setting(cfg)}, $M={cfg["M"]:,}${threshold}}} \\')
            radii.append(lines[-1].replace(r'\multicolumn{7}',r'\multicolumn{4}'))
            for name,m in sorted(r['methods'].items()):
                if name.startswith('flag_'): continue
                a=m['coverage']
                interval='--'.join(percent(x) for x in a['ci95'])
                cells=[name.replace('_',' '), f'{percent(a["rate"])} [{interval}]']
                for metric in ('joint_limit_target','covers_and_not_larger_than_trusted','joint_at_target','p_small'):
                    event=m.get(metric, m.get('joint') if metric=='joint_limit_target' else None)
                    cells.append(percent(event['rate']) if event is not None else r'\textemdash')
                q=m.get('covered_q_conf_radius2')
                cells.append(f'{q:.2f}' if q is not None else r'\textemdash')
                lines.append(' & '.join(cells)+r' \\')
                b=m['radius_d' if part=='3A' else 'radius_L']
                conf=f'{b["q_conf"]:.2f}' if m['tail_resolved'] else r'\textemdash'
                radii.append(' & '.join([cells[0],f'{b["median"]:.2f}',f'{b["q95"]:.2f}',conf])+r' \\')
            lines.append(r'\addlinespace')
            radii.append(r'\addlinespace')
    lines+= [r'\bottomrule',
             r'\caption{Coverage and event frequencies in percent. Joint lim. uses the limiting target. '
             r'The next two columns require coverage and squared radius at most the trusted squared radius '
             r'$R_T^2$ or the configured target $t$. Small uses strict inequality against $R_T^2$. '
             r'The final column is the raw squared-radius quantile among covered draws. '
             r'A dash denotes an unavailable quantity.}',
             r'\label{tab:simulation-summary} \\',r'\end{longtable}',r'\endgroup']
    radii.extend([r'\bottomrule',r'\caption{Unconditional squared-radius quantiles in $L/n$ units '
                  r'($d/n$ for study 3A). A dash marks an unresolved tail.} \\',
                  r'\end{longtable}',r'\endgroup'])
    write_text(folder/'sim_tables.tex','\n'.join(lines+radii)+'\n')


def empirical_findings(rows):
    findings=[]
    practical=filter_by(rows,'1A')
    if practical:
        gaps=[rate(r,'proposed')-(1-exp(-r['config']['L'])) for r in practical]
        worst_pool=min(rate(r,'pooled_zero') for r in practical)
        findings.append(fr'Across the {len(practical)} completed practical one-auxiliary settings, the '
                        fr'smallest difference between observed and nominal coverage was '
                        fr'{100*min(gaps):+.2f} percentage points. The lowest observed coverage of the '
                        fr'zero-bias pool was {percent(worst_pool)}\%.')
    shown=filter_by(practical,'1A',d=25,L=-log(.05))
    if shown:
        adaptive=[rad(r,'proposed') for r in shown]
        if max(adaptive)-min(adaptive)<1e-8:
            findings.append(fr'At $d=25$ and $\delta=.05$, the adaptive median equals the '
                            fr'Chernoff-calibrated fallback {adaptive[0]:.2f} throughout the displayed bias grid. '
                            fr'The exact chi-square trusted radius squared on the same scale is '
                            fr'{rad(shown[0],"trusted"):.2f}.')
    critical=filter_by(rows,'1B')
    if critical:
        budget={r['config']['L']:r['theory']['calibration_overhead'] for r in critical}
        levels=sorted(budget)
        findings.append(fr'The normalized Gram-cost overhead was {budget[levels[0]]:.3f} at '
                        fr'$L={levels[0]}$ and {budget[levels[-1]]:.3f} at $L={levels[-1]}$.')
    for part in ('2A','2B','2C'):
        block=filter_by(rows,part)
        if block:
            wrong=max(r['methods']['flag_proposed_wrong']['rate'] for r in block)
            misses=sum(r['config']['M']-r['methods']['proposed']['coverage']['count'] for r in block)
            N=sum(r['config']['M'] for r in block)
            findings.append(fr'In study {part}, {misses:,} of {N:,} completed draws missed the target, '
                            fr'and the largest pointwise wrong-label pass rate was {percent(wrong)}\%.')
    cited=filter_by(rows,'2A',d=40,L=-log(.01),c=3.35)
    for r in cited:
        if 'revealed_gls' in r['methods']:
            label=r['config']['label']
            findings.append(fr'At $d=40$, $\delta=.01$, $c=3.35$ and label {label}, '
                            fr'the adaptive median was {rad(r,"proposed"):.2f}. The revealed-label GLS '
                            fr'median was {rad(r,"revealed_gls"):.2f} with exact calibration and '
                            fr'{rad(r,"revealed_pair_matched"):.2f} with the adaptive pair cutoff. '
                            fr'The three-study single-face comparator gave {rad(r,"revealed_face_only"):.2f}.')
    angle=filter_by(rows,'3A',d=50000,L=-log(.05),p=2.)
    if len(angle)==3:
        angle.sort(key=lambda r:r['config']['h'])
        radii=', '.join(f'{rad(r,"proposed",unit="d"):.3f}' for r in angle)
        limits=', '.join(f'{r["theory"]["value"]:.3f}' for r in angle)
        findings.append(fr'At $d=50{{,}}000$, $p=2$ and $\delta=.05$, the median squared radii '
                        fr'on the $n/d$ scale were {radii} for $h=-1,0,1$. The corresponding '
                        fr'limiting values were {limits}.')
    geometry=filter_by(rows,'3B')
    if geometry and all(filter_by(geometry,'3B',q=q) for q in (1,2,3)):
        worst=[max(rad(r,'proposed','q95') for r in filter_by(geometry,'3B',q=q))
               for q in (1,2,3)]
        trust=rad(geometry[0],'trusted')
        findings.append(fr'For $q=1,2,3$, the largest 95th percentiles over completed bias '
                        fr'placements were {worst[0]:.2f}, {worst[1]:.2f}, and {worst[2]:.2f}. '
                        fr'The normalized radius squared of the exact trusted ball was {trust:.2f}.')
    critical_labels=filter_by(rows,'2B',L=320)
    for label in (1,2):
        before=filter_by(critical_labels,'2B',label=label,c=2.2)
        after=filter_by(critical_labels,'2B',label=label,c=3.8)
        if before and after:
            small,big=before[0],after[0]
            findings.append(fr'At $L=320$ for label {label}, median radius squared changed from '
                            fr'{rad(small,"proposed"):.2f} at $c=2.2$ to '
                            fr'{rad(big,"proposed"):.2f} at $c=3.8$, on the $n/L$ scale. '
                            fr'The corresponding limiting benchmarks were {small["theory"]["value"]:.2f} '
                            fr'and {big["theory"]["value"]:.2f}.')
    raw=filter_by(rows,'4')
    if raw:
        for method in ('known','estimated'):
            cover=[rate(r,method) for r in raw]
            findings.append(fr'Across the {len(raw)} completed practical raw-observation settings, '
                            fr'coverage with {method} covariance ranged from {percent(min(cover))}\% '
                            fr'to {percent(max(cover))}\%.')
    return findings

def supplement(rows,folder,status,figure_prefix):
    control=filter_by(rows,'4S')
    text=[r'\section{Finite-sample simulations}',r'\label{sec:simulations}',
          r'We simulate the procedures under the Gaussian experiment and under independent raw observations. '
          r'In each configuration the target is zero. We record coverage, coverage with radius below a fixed '
          r'benchmark, and quantiles of the squared radius. Binomial intervals are equal-tailed '
          r'Clopper--Pearson intervals. The joint-limit column uses the stated limiting benchmark (the upper end '
          r'when given an enclosure), with radius normalized by $L/n$ or by $d/n$ in the high-dimensional setting.']
    if status: text+=[fr'\paragraph{{Run status.}} {status}.']
    text += [
        r'\paragraph{One auxiliary.} We compare the adaptive rule with the exact trusted-only ball '
        r'and the ball calibrated for pooling two unbiased studies. In the critical regime we give '
        r'an upper envelope for the ideal constrained Gram optimization over an exact noncentral '
        r'$\chi^2$ diagnostic event, and keep the guaranteed implementation cap separately. '
        r'Finite calibration adds $O(\log L)$ to the unnormalized Gram cost.',
        r'\paragraph{Unknown reliable label.} A label passes a covariance-calibrated test of the competing '
        r'label. We report each pass rate and allow both tests to pass. The finite rule reports the '
        r'smallest eligible ball. The revealed-label GLS ball uses the two known unbiased studies '
        r'and its exact Gaussian chi-square quantile. The matched version uses the same conservative '
        r'cutoff as the adaptive pair candidate. The three-study single-face rule is shown separately. '
        r'The markers use the theoretical bias-length correction at $d=L$. '
        r'Pass rates describe typical observations. At the larger $L$, ordinary Monte Carlo cannot '
        r'estimate a failure rate on the scale $e^{-L}$.',
        r'\paragraph{Several auxiliaries.} The implemented high-dimensional calibration uses the '
        r'trusted-only fallback through $d=1000$. At $d=5000,20{,}000,50{,}000$ the guard '
        r'permits the adaptive rule. The angle-dependent limit is plotted alongside the finite '
        r'radii. For four auxiliaries, we report the largest empirical radius '
        r'quantile over aligned, alternating and orthogonal biases for each reliability promise.',
        r'\paragraph{Original observations.} Gaussian rows use the repeated-block covariance. The '
        r'Laplace and Student rows use a common random scale within each row, so their uncorrelated '
        r'feature blocks are dependent. The small-sample covariance estimate uses a shorter pair-difference '
        r'pilot; the Student experiment also estimates an independent preliminary location and truncates '
        r'in the estimated covariance metric. The practical Gaussian reference uses the effective main '
        r'sample size and includes the variance of the added smoothing.']
    if control:
        r=control[0]
        k,e,t=[r['methods'][m]['coverage'] for m in ['known','estimated','estimated_total_ref']]
        text+=[fr'At $n=50{{,}}000$, $d=20$, $\delta=.05$, and $c=3.15$, the exponential-tail S16 '
               fr'group-size schedule consumed $30{{,}}492$ rows, leaving $N=19{{,}}508$ for the '
               fr'estimated-covariance mean. The finite reference $(1+\sigma^2)\widehat\Gamma/N$ '
               fr'accounts for independent smoothing and yielded {percent(e["rate"])}\% coverage. '
               fr'The known-covariance procedure used all $n$ rows and yielded {percent(k["rate"])}\%. '
               fr'On the same estimated-covariance draws, applying the asymptotic reference '
               fr'$\widehat\Gamma/n$ yielded {percent(t["rate"])}\% coverage ($M={t["total"]:,}$). '
               fr'The main-sample mean alone has variance larger than $\Gamma/n$ by a factor '
               fr'$n/N\simeq2.56$. The pilot uses the repeated-block structure, group constant one '
               fr'and $\zeta\simeq.254$.']
    text+=[r'\paragraph{Observed coverage and calibration.}',*empirical_findings(rows)]
    captions=['Practical coverage and radii, and the critical-regime radius envelope. Critical curves '
              'are empirical 99th percentiles (solid), with medians (dotted) and the ideal Gram '
              'envelopes (dot-dashed) at the smallest and largest displayed levels.',
              'Label-conditioned radii and pass rates. The vertical dotted line marks the contact; '
              'the thinner colored dashed lines mark the theoretical window.',
              'High-dimensional bias geometry and reliability faces. The gray horizontal line is the '
              'trusted fallback at dimension 1000. The four-auxiliary points are the largest observed '
              '95th percentiles over the simulated bias placements.',
              'Coverage and median radius in the raw-observation experiment. The additional '
              'Gaussian S16-schedule control uses the effective main-sample size and is plotted with distinct markers.']
    for name,caption in zip(FIGURES,captions):
        text += [r'\begin{figure}[htbp]',r'\centering',
                 fr'\includegraphics[width=.98\linewidth]{{{figure_prefix}/sim-{name}.pdf}}',
                 fr'\caption{{{caption}}}',fr'\label{{fig:sim-{name}}}',r'\end{figure}']
    text += [r'\input{sim_tables.tex}']
    write_text(folder/'supplement_simulations.tex','\n\n'.join(text)+'\n')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('results',type=Path)
    parser.add_argument('--figures',type=Path)
    args=parser.parse_args()
    folder=args.results.resolve()
    manifest=json.loads((folder/'manifest.json').read_text())
    rows=[json.loads(path.read_text()) for path in sorted(folder.glob('[1-4]*.json'))]
    if not rows: parser.error('no completed configurations')
    if any(r['signature']!=manifest for r in rows):
        parser.error('estimate signatures disagree with the manifest')
    done=Counter(r['config']['part'] for r in rows)
    expected=Counter(c['part'] for c in configurations(manifest['fast']))
    status='Smoke test' if manifest['fast'] else (
        f'Production in progress ({len(rows):,}/{sum(expected.values()):,} points)' if done!=expected else '')
    figures=(args.figures or folder/'figures').resolve()
    figures.mkdir(exist_ok=True,parents=True)
    for plot in (single,labels,multisource,transfer):
        plot(rows,figures,status)
    tables(rows,folder)
    import os
    supplement(rows,folder,status,os.path.relpath(figures,folder))
    write_text(folder/'completion.json',json.dumps(dict(completed=done,planned=expected,status=status),
                                                      sort_keys=True,indent=2)+'\n')


if __name__=='__main__':
    main()
