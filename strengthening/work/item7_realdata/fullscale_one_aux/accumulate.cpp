// Python supplies independent uniform row indices. Save sufficient statistics at requested prefixes.
#include <cstdint>
#include <algorithm>
extern "C" void accumulate(int nrows,int width,const int32_t* indices,const int32_t* groups,
                           const double* val,const double* second,int ncuts,const int32_t* cuts,
                           double* out,double* other){
  for(int i=0;i<nrows;i++){
    double a[20]={},b[20]={};
    int pos=0;
    for(int k=0;k<ncuts;k++){
      for(;pos<cuts[k];pos++){
        int j=indices[(long)i*width+pos], g=groups[j];
        double x=val[j];
        a[g]+=x; a[10+g]+=x*x;
        if(second){double y=second[j]; b[g]+=y; b[10+g]+=y*y;}
      }
      std::copy(a,a+20,out+(i*ncuts+k)*20);
      if(second)std::copy(b,b+20,other+(i*ncuts+k)*20);
    }
  }
}
