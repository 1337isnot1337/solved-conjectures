#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <unordered_map>
#include <vector>
#include <stdexcept>
using namespace std;
using U=uint64_t; using I=__uint128_t;
int N;
struct Val{
 I f;
 size_t ix;
};
unordered_map<U,Val> tbl;
vector<U> D;
U cnt;
long double errs[62][62];
U shape[62][62];
void one(int n,U l){
 U h=__builtin_popcountll(l), L=64-__builtin_clzll(l)-h+1;
 int top=max(2,min(n,N-n));
 U vals[64]={}; I f=0;
 for(U v=l;v;v&=v-1){
  int i=__builtin_ctzll(v);
  for(U z=((U(1)<<i)-1)&~l;z;z&=z-1){
   int j=__builtin_ctzll(z), k=i-j;
   U b=l^(U(1)<<i)^(U(1)<<j);
   b>>=__builtin_ctzll(~b);
   if(k==1) f+=b?tbl.at(b).f:1;
   else if(b==0 || k<=n-k){
    U inc=b?D.at(tbl.at(b).ix+k-2):1;
    if(__builtin_add_overflow(vals[k],inc,&vals[k]))throw runtime_error("ov1");
   }
  }
 }
 for(int k=n-1;k>=2;--k)
  if(__builtin_add_overflow(vals[k],vals[k+1],&vals[k]))throw runtime_error("ov2");
 if(n<N){
   tbl[l]={f,D.size()};
   for(int k=2;k<=top;++k)D.push_back(vals[k]);
 }
 int d=n-max(h,L);long double x=vals[2]/(long double)f;
 if(x>errs[n][d]){errs[n][d]=x;shape[n][d]=l;}
 ++cnt;
}
void gen(int n,int r,int start,int len,U l){
 if(!r){one(n,l);return;}
 for(int a=start;a<=r;++a)gen(n,r-a,a,len+1,l|(U(1)<<(a+len)));
}
int main(int argc,char** argv){
 N=atoi(argv[1]);if(N>54)return 2;
 tbl.reserve(540000);D.reserve(2500000);
 for(int n=1;n<=N;++n){
  cnt=0; gen(n,n,1,0,0);
  if(n<21)continue;
  int cutoff=-1,idx=0;
  for(int d=0;d<n;++d){
   if(errs[n][d]*n*(n-1)>10)cutoff=d;
   if(d>=n/2&&errs[n][d]>errs[n][idx])idx=d;
  }
  int k=n/2;for(int d=k+1;d<n;++d)if(errs[n][d]>errs[n][k])k=d;
  cout<<n<<" "<<cnt<<" cut "<<cutoff<<" at "<<(double)errs[n][cutoff]<<" next "<<(double)errs[n][cutoff+1]<<" center "<<k<<" "<<(double)errs[n][k]<<" alloc "<<D.size()<<endl;
  cout<<'@'<<n;for(int d=0;d<n;d++)cout<<" "<<(double)errs[n][d];cout<<endl;
 }
}
