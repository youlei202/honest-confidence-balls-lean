// Gaussian quadrature for the two branches. Radii and G are lengths, not squares.
// Integrate z and u=norm of the other d-1 standardized differences. Interpolate only
// the smooth conditional noncentral chi CDF, in the radius and (mean-radius)/sigma.
#include <algorithm>
#include <cmath>
#include <vector>
using namespace std;
static inline double sq(double t){return t*t;}
struct CDF {
  double sig, tabscale, ts, rmin;
  int stride;
  const double *table;
  double col[4];
  static inline void coeff(double x,double *c) {
    c[0]=-x*(x-1)*(x-2)/6; c[1]=(x+1)*(x-1)*(x-2)/2;
    c[2]=-(x+1)*x*(x-2)/2; c[3]=(x+1)*x*(x-1)/6;
  }
  CDF(double sig_,const double* tab,double r,int rs,int tss,double r0):
      sig(sig_), tabscale(rs), ts(tss), rmin(r0),stride(20*tss+1) {
    double v=(r-rmin)*rs;
    int i=int(v);
    coeff(v-i,col);
    table=tab+stride*(i-1);
  }
  inline double prob(double m2,double r)const{
    if(m2<sq(r-9*sig) && r>9*sig)return 1;
    if(m2>sq(r+9*sig))return 0;
    double x=((sqrt(m2)-r)/sig+10)*ts;
    int i=int(x);
    if(x<ts)return 1; if(x>19*ts)return 0;
    double c[4];coeff(x-i,c);
    double v=0;
    for(int j=0;j<4;j++){
      const double *p=table+j*stride+i-1;
      v+=col[j]*(p[0]*c[0]+p[1]*c[1]+p[2]*c[2]+p[3]*c[3]);
    }
    return v;
  }
};
extern "C" void parts(int d,double q,double a,double c,double w,double G,double r,
                     int ns,const double* slist,double *out,int which,
                     int n,const double *x,const double *y,int npanels,int m,const double *v,const double *p,
                     const double *tab,int rs,int ts,double r0){
  const double h=1+q*q, L=sqrt(h), l=1/h, sig=q/L;
  CDF small(sig,tab,r,rs,ts,r0),big(sig,tab,c,rs,ts,r0);
  const double norm=pow(2.,1.-(d-1)*0.5)/tgamma((d-1)*0.5)/sqrt(2*M_PI);
  for(int j=0;j<ns;j++){
    const double s=slist[j];
    double sums[2]={0,0};
    for(int k=0;k<npanels;k++){
      double z0=-8.+16.*k/npanels, z1=-8.+16.*(k+1)/npanels;
      // Include cuts where the gate crosses typical perpendicular lengths.
      double ztab[40]={z0}; int nz=1;
      for(int sign: {-1,1}){
        for(int i=0;i<=11;i++){
          int k0=sign<0?i:11-i;
          if(h*k0*k0>=G*G) continue;
          double b=(sign*sqrt(G*G-h*k0*k0)-s)/L;
          if(b>z0 && b<z1) ztab[nz++]=b;
        }
      }
      ztab[nz++]=z1;
      for(int seg=0;seg<nz-1;seg++){
        double mid=(ztab[seg]+ztab[seg+1])/2, half=(ztab[seg+1]-ztab[seg])/2;
        if(half<=0)continue;
        for(int i=0;i<n;i++){
          double z=mid+half*x[i], axial=s+L*z, az2=axial*axial;
          double split=sqrt(clamp((G*G-az2)/h,0.,121.));
          const double wz=y[i]*half*exp(-0.5*z*z);
          for(int branch=0;branch<2;branch++){
            if(!(which&(1<<branch)))continue;
            double lo=branch?split:0,hi=branch?11:split;
            if(hi<=lo)continue;
            const double R=branch?c:r;
            const CDF &cdf=branch?big:small;
            // Split at the middle and edges of the narrow CDF transition.
            // The outer branch uses t=||Y'-X||^2. Its squared conditional
            // mean is l^2*t + B + C/t. Use the larger root to place cuts.
            double b0=(branch?min(1.,a/(az2+9*h)):w)-l;
            double c0=sq(l*s+b0*axial), c1=h*b0*b0;
            double cuts[5]={lo,0,0,0,hi};
            for(int t=1;t<=3;t++){
              double D=max(0.,R+5.*sig*(t-2));
              double uu=(D*D-c0)/max(c1,1e-24);
              if(branch){
                double B=l*l*(s*s-2*s*axial)-2*l*a-D*D,C=2*l*s*axial*a+a*a;
                double delta=B*B-4*l*l*C;
                uu=delta>0?((sqrt(delta)-B)/(2*l*l)-az2)/h:0.;
              }
              cuts[t]=sqrt(clamp(uu,sq(lo),sq(hi)));
            }
            double val=0;
            for(int t=0;t<4;t++){
              double u0=(cuts[t]+cuts[t+1])*0.5, du=(cuts[t+1]-cuts[t])*0.5;
              if(du<1e-15)continue;
              if(!branch && t==3 && c0+c1*sq(cuts[t])>sq(R+9*sig))continue;
              double f=0;
              for(int b=0;b<m;b++){
                double u=u0+du*v[b], u2=u*u;
                double ud=u2*u2*u2; if(d==11)ud*=u2*u;
                double f2;
                if(branch){
                  double g=min(1.,a/(az2+h*u2))-l;
                  f2=sq(l*s+g*axial)+h*g*g*u2;
                }else f2=c0+c1*u2;
                f+=p[b]*ud*exp(-.5*u2)*cdf.prob(f2,R);
              }
              val+=du*f;
            }
            sums[branch]+=wz*val;
          }
        }
      }
    }
    out[2*j]=norm*sums[0];out[2*j+1]=norm*sums[1];
  }
}
