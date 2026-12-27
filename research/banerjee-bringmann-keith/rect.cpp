// Exact check for P(a,b) = prod_{j=1}^{a-1}(1-q^(2b+1+2j)) / prod_{j=1}^{a}(1-q^(2j+1)), coefficients p_m.
// Usage: rect a0 a1 [bmax]     For every a in [a0,a1] (a>=6) and every b with a<=b<=bmax (default a^2+3a) it checks
//   (i)  p_m >= 0            for 0<=m<=(a-1)(b-1)-2 = floor(D/2), D=2(a-1)(b-1)-3,
//   (ii) p_m <= T < 0.6 c    on the same range, c = prod M / prod x,
//   (iii) Phi < 0.39 c       where Phi = sum of |residues| at the roots of unity other than 1.
// For fixed a we use P(a,1)=1/(1-q^3), P(a,b)=P(a,b-1)(1-q^(2a+2b-1))/(1-q^(2b+1)) in arithmetic modulo 2^(64K),
// with 2^(64K-1) above the a priori bound 2^(a-1)(m+a^2+2a-3)^(a-1)/((a-1)! 5*7*...*(2a+1)) for |p_m|.
// S consecutive values of b are processed in one sweep over m (streams with ring buffers).
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <numeric>
#include <ctime>
#include <x86intrin.h>
using namespace std;
typedef unsigned long long u64; typedef long double ld;
static const ld PI=acosl(-1.0L);
struct Per{ int a; vector<vector<double>> pre; vector<int> ds;
  Per(int a):a(a){ for(int d=3;d<=2*a+1;d+=2) for(int l=1;l<=(d-1)/2;l++) if(gcd(l,d)==1){
      vector<double> p(d+1,0.0); for(int i=0;i<d;i++){ int n=2*i+1; double g=0; if(n%d) g=log(fabsl(2*sinl(PI*((ld)((long long)l*n%d))/d))); p[i+1]=p[i]+g;}
      ds.push_back(d); pre.push_back(p);} }
  double sum(int t,int n)const{ int d=ds[t]; return (n/d)*pre[t][d]+pre[t][n%d]; }
  double ratio(int b,double logc)const{ double tot=0; int lastd=0; double mult=0; bool pole=false;
    for(size_t t=0;t<ds.size();t++){ int d=ds[t]; if(d!=lastd){ lastd=d; int nx=0,nm=0; mult=0;
        for(int x=d;x<=2*a+1;x+=2*d){nx++;mult-=log(x);}
        int s=((2*b+3+d-1)/d)*d; if(s%2==0)s+=d; for(int m=s;m<=2*b+2*a-1;m+=2*d){nm++;mult+=log(m);}
        if(nx-nm>1){printf("pole order\n");exit(3);} pole=(nx>nm); }
      if(!pole)continue;
      tot+=2*exp(mult+sum(t,b+a)-sum(t,b+1)-sum(t,a+1)+sum(t,1)-logc);} return tot; } };
static double boundbits(int a,double L){ double s=(a-1)+(a-1)*log2(L+a*(a+2.0)-3)-lgamma((double)a)/log(2.0); for(int j=2;j<=a;j++) s-=log2(2*j+1); return s;}
static double logc(int a,int b){ double s=0; for(int j=1;j<a;j++)s+=log(2.0*b+1+2*j); for(int j=1;j<=a;j++)s-=log(2.0*j+1); return s;}
template<int K> struct Num{ u64 v[K]; };
const int S=8, CH=64;
template<int K> static bool run(int a,int bmax){
  clock_t t0=clock(); long L=(long)(a-1)*(bmax-1); vector<Num<K>> v(L+1); for(auto&x:v) for(int i=0;i<K;i++)x.v[i]=0; for(long m=0;m<=L;m+=3)v[m].v[0]=1;
  Per per(a); double maxphi=0; int bphi=0; bool ok=true; double minmargin=1e9; long cells=0;
  size_t R=1; while((long)R<2*a+2*bmax+2*CH)R*=2; size_t mask=R-1; vector<Num<K>> ring[S]; for(int i=0;i<S;i++)ring[i].resize(R);
  for(int b1=2;b1<=bmax;b1+=S){ int s=min(S,bmax-b1+1); long top[S]; Num<K> T[S]; u64 bad[S];
    for(int i=0;i<s;i++){ int b=b1+i; bad[i]=0; top[i]=b>=a?(long)(a-1)*(b-1)-2:-1; for(int k=0;k<K;k++)T[i].v[k]=0;
      if(b>=a){ double lc=logc(a,b); double ph=per.ratio(b,lc); if(ph>maxphi){maxphi=ph;bphi=b;} if(!(ph<0.39)){ok=false;printf("PHI a=%d b=%d %.4f\n",a,b,ph);}
        double l2=(lc+log(0.5999))/log(2.0); int e=(int)floor(l2)-52; u64 man=(u64)floor(exp2(l2-e)); // T = man*2^e <= 0.59990000001 c
        if(e<0){man>>=-e;e=0;} if(e/64>=K){printf("T too large\n");exit(4);} T[i].v[e/64]|=man<<(e%64); if(e%64&&e/64+1<K)T[i].v[e/64+1]|=man>>(64-e%64); cells+=top[i]+1; } }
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
          if(m<=top[i]){ unsigned char c=0; u64 z=0;
#pragma GCC unroll 32
            for(int k=0;k<K;k++)c=_subborrow_u64(c,T[i].v[k],r.v[k],&z); acc|=z|r.v[K-1]; } }
        bad[i]|=acc; } }
    for(int i=0;i<s;i++) if(top[i]>=0&&(bad[i]>>63)){ok=false;printf("FAIL a=%d b=%d\n",a,b1+i);} }
  printf("a=%d b=%d..%d K=%d %s cells=%ld maxPhi/c=%.3e at b=%d cpu=%.1fs\n",a,a,bmax,K,ok?"ok":"FAIL",cells,maxphi,bphi,(double)(clock()-t0)/CLOCKS_PER_SEC); fflush(stdout); return ok; }
template<int K> static bool disp(int k,int a,int b){ if constexpr(K>26){printf("K\n");exit(2);} else { if(k<=K) return run<K>(a,b); return disp<K+1>(k,a,b);} }
int main(int c,char**v){ int a0=atoi(v[1]),a1=atoi(v[2]); bool all=true; for(int a=a0;a<=a1;a++){ int bmax=c>3?atoi(v[3]):a*a+3*a; int K=(int)((boundbits(a,(double)(a-1)*(bmax-1))+2)/64)+1; all&=disp<1>(K,a,bmax);} printf("%s\n",all?"ALL OK":"SOME FAILED"); return !all; }
