// Sufficient statistics for X and D0=Y'-X-b. The change D=D0+s*u is exact.
// A common set of independent raw data draws is reused across lengths and rules.
#include <cstdint>
#include <cmath>
#include <algorithm>
extern "C" void count(int n,const double *v,int k,const double *params,int64_t *res){
    for(int j=0;j<k;++j){
        const double *p=params+j*6;
        const double s=p[0],w=p[1],g2=p[2],r2=p[3],a=p[4],c2=p[5];
        int64_t H=0,J=0,M=0;
        for(int i=0;i<n;++i){
            double xx=v[i],dd=v[i+n]+s*(2*v[i+2*n]+s),xd=v[i+3*n]+s*v[i+4*n];
            bool small=dd<=g2;
            double t=small?w:std::min(1.,a/dd);
            bool ok=xx+t*(2*xd+t*dd)<=(small?r2:c2);
            M+=small;J+=(ok&&small);H+=ok;
        }
        res[3*j]+=H;res[3*j+1]+=J;res[3*j+2]+=M;
    }
}
