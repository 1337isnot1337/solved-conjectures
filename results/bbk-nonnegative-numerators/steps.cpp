// Exact check for Y(a,b) = (1-q^3) P(a,b) = prod_{j=1}^{a-1}(1-q^(2b+1+2j)) / prod_{j=2}^{a}(1-q^(2j+1)), coefficients y(m).
// Usage: steps a0 a1 [bmax]     For every a in [a0,a1] and every b with a<b<=bmax (default a^2+3a-1) it checks
//   y(m) >= 0  for 0<=m<=N=(a-1)(b-1),   and   y(N-t) > c/r  for t=0,1,2,
// where c = prod_{j<a}(2b+1+2j) / prod_{j<=a}(2j+1) and r = floor(sqrt((a-1)(b-1)(a+b+2)/3)). Only integers are used.
// For fixed a we use Y(a,1)=1, Y(a,b)=Y(a,b-1)(1-q^(2a+2b-1))/(1-q^(2b+1)) modulo 2^(64K),
// with 2^(64K-1) above the a priori bound 2^(a-1)(m+a^2+2a-8)^(a-2)/((a-2)! 7*9*...*(2a+1)) for |y(m)|.
// S consecutive values of b are processed in one sweep over m (streams with ring buffers).
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <ctime>
#include <x86intrin.h>
using namespace std;
typedef unsigned long long u64; typedef unsigned __int128 u128;
// nonnegative integers with 64-bit limbs, times and floor division by small numbers
struct Big{ vector<u64> v{1};
  void mul(u64 k){ u128 c=0; for(auto&x:v){ c+=(u128)x*k; x=(u64)c; c>>=64; } if(c)v.push_back((u64)c); }
  void div(u64 k){ u128 r=0; for(size_t i=v.size();i--;){ r=(r<<64)|v[i]; v[i]=(u64)(r/k); r%=k; } while(v.size()>1&&!v.back())v.pop_back(); }
  int bits()const{ return 64*(int)v.size()-(v.back()?__builtin_clzll(v.back()):64); } };
// floor(floor(N/x)/y)=floor(N/(xy)), so repeated division gives the exact floor
static u64 root(int a,int b){ u64 V=(u64)(a-1)*(b-1)*(a+b+2)/3,r=0; for(u64 s=1ull<<31;s;s>>=1) if((r+s)*(r+s)<=V) r+=s; return r; }
static Big threshold(int a,int b){ Big t; for(int j=1;j<a;j++)t.mul(2*b+1+2*j); for(int j=1;j<=a;j++)t.div(2*j+1); t.div(root(a,b)); return t; } // floor(c/r)
static int limbs(int a,int bmax){ u64 X=(u64)(a-1)*(bmax-1)+(u64)a*a+2*a-8; Big t; t.mul(2); for(int j=1;j<a-1;j++){t.mul(2);t.mul(X);}
  for(int j=2;j<a-1;j++)t.div(j); for(int j=3;j<=a;j++)t.div(2*j+1); return t.bits()/64+1; } // bound < 2^bits <= 2^(64K-1)
template<int K> struct Num{ u64 v[K]; };
const int S=8, CH=64;
template<int K> static bool run(int a,int bmax){
  clock_t t0=clock(); long L=(long)(a-1)*(bmax-1); vector<Num<K>> v(L+1); for(auto&x:v) for(int i=0;i<K;i++)x.v[i]=0; v[0].v[0]=1;
  bool ok=true; long cells=0;
  size_t R=1; while((long)R<2*a+2*bmax+2*CH)R*=2; size_t mask=R-1; vector<Num<K>> ring[S]; for(int i=0;i<S;i++)ring[i].resize(R);
  for(int b1=2;b1<=bmax;b1+=S){ int s=min(S,bmax-b1+1); long top[S]; Num<K> T[S]; u64 bad[S]; int near[S]={0};
    for(int i=0;i<s;i++){ int b=b1+i; bad[i]=0; top[i]=b>a?(long)(a-1)*(b-1):-1; for(int k=0;k<K;k++)T[i].v[k]=0;
      if(b>a){ Big t=threshold(a,b); if(t.bits()>64*K-1){printf("T too large\n");exit(4);} for(size_t k=0;k<t.v.size();k++)T[i].v[k]=t.v[k]; cells+=top[i]+1; } }
    for(long m0=0;m0<=L;m0+=CH){ long m1=min(L+1,m0+CH);
      for(long m=m0;m<m1;m++) ring[0][m&mask]=v[m];
      for(int i=0;i<s;i++){ int b=b1+i; long M=2*a+2*b-1,x=2*b+1; Num<K>*in=ring[i].data(); Num<K>*out=i+1<s?ring[i+1].data():v.data(); size_t om=i+1<s?mask:~(size_t)0; u64 acc=0;
        for(long m=m0;m<m1;m++){ Num<K> r=in[m&mask];
          if(m>=M){ const u64*y=in[(m-M)&mask].v; unsigned char c=0;
#pragma GCC unroll 32
            for(int k=0;k<K;k++)c=_subborrow_u64(c,r.v[k],y[k],&r.v[k]); }
          if(m>=x){ const u64*y=out[(size_t)(m-x)&om].v; unsigned char c=0;
#pragma GCC unroll 32
            for(int k=0;k<K;k++)c=_addcarry_u64(c,r.v[k],y[k],&r.v[k]); }
          out[(size_t)m&om]=r;
          if(m<=top[i]){ acc|=r.v[K-1]; // sign of y(m)
            if(m>top[i]-3){ unsigned char c=0; u64 z=0; for(int k=0;k<K;k++)c=_subborrow_u64(c,T[i].v[k],r.v[k],&z); acc|=~z; near[i]++; } } } // T-y(m) must be negative
        bad[i]|=acc; } }
    for(int i=0;i<s;i++) if(top[i]>=0&&((bad[i]>>63)||near[i]!=3)){ok=false;printf("FAIL a=%d b=%d\n",a,b1+i);} }
  printf("a=%d b=%d..%d K=%d %s cells=%ld cpu=%.1fs\n",a,a+1,bmax,K,ok?"ok":"FAIL",cells,(double)(clock()-t0)/CLOCKS_PER_SEC); fflush(stdout); return ok; }
template<int K> static bool disp(int k,int a,int b){ if constexpr(K>26){printf("K\n");exit(2);} else { if(k<=K) return run<K>(a,b); return disp<K+1>(k,a,b);} }
int main(int c,char**v){ if(c<3||atoi(v[1])<3)return 2; int a0=atoi(v[1]),a1=atoi(v[2]); bool all=a1>=a0; for(int a=a0;a<=a1;a++){ int bmax=c>3?atoi(v[3]):a*a+3*a-1; all&=disp<1>(limbs(a,bmax),a,bmax);} printf("%s\n",all?"ALL OK":"SOME FAILED"); return !all; }
