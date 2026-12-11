// Direct scalar translation of PairData.hull for both cutoffs. No fitted curve.
// Reuse the squared distance and the two cutoffs in each evaluation.
#include <cmath>
#include <algorithm>
#include <limits>
using std::abs;
using std::sqrt;
struct Face {
    double b, Q, h, one, root, H;
    Face(double t2, double b_, double Q_, double h_) :
        b(b_),Q(Q_),h(h_),one(1-h*h),root(sqrt(one)),H(t2/(b*b*one)) {}
    inline double loss(double t,double u) const {
        const double A=1+2*u*b*one;
        const double C=2*abs(u*b)*h*root;
        // Arguments are bounded here, so hypot does not require rescaling.
        const double e=std::min(Q,0.5*H*(1+A/sqrt(A*A+C*C)));
        const double f= H>0 ? e/H : 0.;
        const double ut=u*t;
        return ut*ut + A*e + 2*abs(u)*t*h*sqrt(e*std::max(0.,1-f));
    }
};
extern "C" void hull(int n,const double *t,double b1,double b2,double Q1,double Q2,double h,
                     double *x,double *r2) {
    for(int i=0;i<n;i++){
        const double T=t[i],t2=T*T;
        const Face a(t2,b1,Q1,h), b(t2,b2,Q2,h);
        auto worst=[&](double v){return std::max(a.loss(T,v),b.loss(T,v-1));};
        double lo=-2,hi=3;
        for(int k=0;k<38;k++){
            const double third=(hi-lo)/3, left=lo+third,right=hi-third;
            if(worst(left)<=worst(right)) hi=right; else lo=left;
        }
        x[i]=(lo+hi)/2;
        const double w=worst(x[i]);
        r2[i]=w+64*std::numeric_limits<double>::epsilon()*(1+w+t2+std::max(Q1,Q2));
    }
}
