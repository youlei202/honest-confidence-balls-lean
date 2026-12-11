// Index generation stays in numpy. Accumulate first and diagonal second moments at each prefix.
#include <cstdint>
#include <algorithm>
extern "C" void accumulate(int nrows,int width,int d,const int32_t* indices,const int32_t* groups,
                           const double* val,int ncuts,const int32_t* cuts,double* out){
  for(int i=0;i<nrows;i++){
    double a[40]={};
    int pos=0;
    for(int k=0;k<ncuts;k++){
      for(;pos<cuts[k];pos++){
        int j=indices[(long)i*width+pos], g=groups[j];
        double x=val[j];
        a[g]+=x; a[d+g]+=x*x;
      }
      std::copy(a,a+2*d,out+(i*ncuts+k)*2*d);
    }
  }
}
