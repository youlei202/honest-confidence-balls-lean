// Weighted chi-square upper .05 point by exponentially converging contour inversion.
// Scale by max variance. Integrate t = gamma + (1+i)u, 0 <= u < infinity.
#include <cmath>
#include <algorithm>
#include <complex>
using Z=std::complex<double>;
extern "C" int quantiles(int count, int d, int K, double gamma,const double* x,const double* wt,
                        const double* var,double* answer){
    if(K>256 || d>20)return -1;
    constexpr double pi=3.14159265358979323846;
    for(int i=0;i<count;++i){
        const double* v=var+d*i;
        double scale=*std::max_element(v,v+d);
        if(!(scale>0))return i+1;
        double a[20],mean=0,sq=0;
        for(int j=0;j<d;j++){
            a[j]=v[j]/scale;
            mean+=a[j];sq+=a[j]*a[j];
        }
        Z coeff[256];
        for(int k=0;k<K;k++){
            Z t(gamma+x[k],x[k]), prod(1.,0.);
            for(int j=0;j<d;j++){
                // Principal sqrt of 1-2*a[j]*t, whose imaginary part is non-positive.
                double re=1-2*a[j]*t.real(), im=-2*a[j]*t.imag();
                double norm=std::sqrt(re*re+im*im);
                double real=std::sqrt((norm+re)*.5);
                prod*=Z(real,im/(2*real));
            }
            coeff[k]=(wt[k]/pi)*Z(1.,1.)/(t*prod);
        }
        double f=2*sq/(9*mean*mean), b=1-f+1.6448536269514722*std::sqrt(f);
        double q=mean*b*b*b,lo=3.8,hi=31.42;
        int loop=0;
        for(;loop<18;++loop){
            double sf=0, pdf=0;
            for(int k=0;k<K;k++){
                double ang=x[k]*q,s=std::sin(ang),c=std::cos(ang),mag=std::exp(-(gamma+x[k])*q);
                double re=(coeff[k].real()*c+coeff[k].imag()*s)*mag;
                double im=(coeff[k].imag()*c-coeff[k].real()*s)*mag;
                sf+=im;
                pdf+=(gamma+x[k])*im+x[k]*re;
            }
            if(std::abs(sf-.05)<2e-13)break;
            if(sf>.05)lo=q;else hi=q;
            double qq=q+(sf-.05)/pdf;
            q=(qq>lo && qq<hi)?qq:.5*(lo+hi);
        }
        if(loop==18 || !(q>3.8 && q<31.42))return i+1;
        answer[i]=scale*q;
    }
    return 0;
}
