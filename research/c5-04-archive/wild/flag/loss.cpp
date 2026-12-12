#include <cmath>
#include <cstdint>
#include <algorithm>
struct Data {uint32_t ids[36];float prior;};
extern "C" double loss(int n,const Data* D,const double* a,double* g,double* s){
 double hi=-1e200,lo=1.e200,sum=0.,ss=0.;
 for(int i=0;i<n;i++){
  double y=0.;
  for(int j=0;j<36;j++)y+=a[D[i].ids[j]];
  hi=std::max(y,hi);lo=std::min(y,lo);
  double v=D[i].prior*std::exp(std::min(y,120.));
  sum+=v;ss+=v*y;
  for(int j=0;j<36;j++)g[D[i].ids[j]]+=v;
 }
 s[0]=lo;s[1]=hi;s[2]=ss/sum;
 return sum;
}

