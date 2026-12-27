// Exact check for small m.  For 81<=a<=b<=B1 and 0<=m<=m0 it verifies
//   p_m >= 0  and  p_m >= p_{m-3}  (p_j=0 for j<0),   where P(a,b)=sum p_m q^m.
// Usage: low a0 a1 m0        (b runs over a..floor((m0-3)/2)+1; for larger b no numerator factor has degree <=m0)
// P(a,b)=P(a,b-1)(1-q^(2a+2b-1))/(1-q^(2b+1)); start P(a,1)=1/(1-q^3).  Arithmetic modulo 2^(64K).
// |p_m| <= [q^m] prod_{odd x>=3}(1+q^x)/(1-q^x) <= exp(m s + pi^2/(8 s)) for every s>0, so |p_m|<2^{64K-1} for K below.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <x86intrin.h>
using namespace std; typedef unsigned long long u64;
const int K=5; struct Num{u64 v[K];};
static inline void sub(Num&r,const Num&y){unsigned char c=0;for(int k=0;k<K;k++)c=_subborrow_u64(c,r.v[k],y.v[k],&r.v[k]);}
static inline void add(Num&r,const Num&y){unsigned char c=0;for(int k=0;k<K;k++)c=_addcarry_u64(c,r.v[k],y.v[k],&r.v[k]);}
int main(int c,char**v){ int a0=atoi(v[1]),a1=atoi(v[2]),m0=atoi(v[3]); if(2*sqrt(m0*9.8697/8)/log(2.0)>64*K-3)return 2;
  int bmax=(m0-3)/2+1; bool ok=true; long pairs=0; vector<Num> p(m0+1),q;
  // state S = P(a0,b) at b=a0, then P(a+1,a+1) from P(a,a+1)
  for(auto&x:p)for(int k=0;k<K;k++)x.v[k]=0; for(int m=0;m<=m0;m+=3)p[m].v[0]=1;
  auto step=[&](vector<Num>&w,int M,int x){ for(int m=m0;m>=M;m--)sub(w[m],w[m-M]); for(int m=x;m<=m0;m++)add(w[m],w[m-x]); };
  for(int b=2;b<=a0;b++) step(p,2*a0+2*b-1,2*b+1);
  auto check=[&](const vector<Num>&w,int a,int b){ u64 acc=0; for(int m=0;m<=m0;m++){ Num r=w[m]; acc|=r.v[K-1]; if(m>=3)sub(r,w[m-3]); acc|=r.v[K-1]; } pairs++; if(acc>>63){ok=false;printf("FAIL a=%d b=%d\n",a,b);} };
  for(int a=a0;a<=a1&&a<=bmax;a++){ q=p; check(q,a,a);
    for(int b=a+1;b<=bmax;b++){ step(q,2*a+2*b-1,2*b+1); check(q,a,b); if(b==a+1)p=q; }
    // P(a+1,b)=P(a,b)(1-q^(2a+2b+1))/(1-q^(2a+3)) at b=a+1
    if(a+1<=bmax) step(p,2*a+2*(a+1)+1,2*a+3); }
  printf("low a=%d..%d m0=%d bmax=%d pairs=%ld %s\n",a0,a1,m0,bmax,pairs,ok?"ALL OK":"FAILED"); return !ok; }
