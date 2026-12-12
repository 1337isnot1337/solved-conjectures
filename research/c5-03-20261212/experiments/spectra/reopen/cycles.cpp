#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <vector>
#include <cstdint>
#include <ctime>
using namespace std;
using R=long double;
constexpr R phi=1.6180339887498948482045868L, sq2=1.41421356237309504880L;
int period,bits,N,limit;
long long tested=0;
vector<R> hits;
template<class T>T anchor(T q) {
 T w=1,r=0;
 for(int i=0;i<period;i++){
   w/=q;
   r+=w;
   if((bits>>i)&1)w=-w;
 }
 return r/(1-w);
}
template<class T>bool valid(T q,T tol) {
 T a=anchor(q),x=a;
 if(x< -tol||x>1/(1+q)+tol)return false;
 for(int i=0;i<period;i++) {
   x=q*x-1;
   if((bits>>i)&1)x=-x;
   if(x<a-tol)return false;
 }
 return true;
}
int orbit(R q,R eps){
 R c=(2-q)/(q*(q-1)),t[256];int m=1;
 t[0]=anchor(q);
 for(int i=0;i<m;i++){
  R x=t[i];
  for(int j=0;j<1+(x<c-eps);j++){
    R z=j?1+q*x:fabsl(q*x-1);
    int k=0;
    while(k<m&&fabsl(t[k]-z)>eps)++k;
    if(k==m)t[m++]=z;
    if(m>limit)return 0;
  }
 }
 return m;
}
R res(R q,int b) {
 R z=1+q*anchor(q),back=0;
 for(int i=0;i<N;i++){
  if(i==b)back=z;
  z=fabsl(q*z-1);
 }
 return z-back;
}
void try_root(double a,double b,double fa,double fb,int L){
 R l=a,r=b,lv=fa,rv=fb,q=(l*rv-r*lv)/(rv-lv);
 for(int i=0;i<7;i++){
   R v=res(q,L);
   if(fabsl(v)<1.e-12L)break;
   if((v<0)==(lv<0)){l=q; lv=v;}else{r=q;rv=v;}
   q=l-lv*(r-l)/(rv-lv);
 }
 if(q<sq2||q>phi||!valid(q,1.e-12L))return;
 tested++;
 for(R h:hits)if(fabsl(h-q)<1.e-12L)return;
 if(!orbit(q,2.e-7L))return;
 for(int i=0;i<65;i++){
   q=(l+r)/2;
   R v=res(q,L);
   if((v<0)==(lv<0)){l=q;lv=v;}else{r=q;rv=v;}
 }
 int m=orbit(q,2.e-10L);
 if(!m||!valid(q,1.e-12L))return;
 hits.push_back(q);
 printf("%.18Lf %.15Lf %d %d %d %d %d\n",q,anchor(q),period,bits,N,L,m);fflush(stdout);
}
void scan(int oversample){
 double prev[80],next[80];
 int parts=16;
 double last=0;
 bool have=false;
 for(int j=0;j<parts;j++){
  double a=sq2+(phi-sq2)*(j/(double)parts),b=sq2+(phi-sq2)*((j+1.)/parts);
  int steps=max(30,(int)ceil((b-a)*oversample*pow(b,N)));
  for(int i=0;i<=steps;i++){
   if(i==0 && j)continue;
   double q=a+(b-a)*i/steps;
   if(!valid(q,1.e-5)){have=false;continue;}
   double z=1+q*anchor(q);
   for(int k=0;k<N;k++){next[k]=z;z=fabs(q*z-1);}
   for(int k=0;k<N;k++){
    double v=z-next[k];
    if(have && (v<0)!=(prev[k]<0))try_root(last,q,prev[k],v,k);
    prev[k]=v;
   }
   have=true;last=q;
  }
 }
}
int main(int argc,char **argv){
 if(argc!=6)return 1;
 int start=atoi(argv[1]),stop=atoi(argv[2]);N=atoi(argv[3]);int scale=atoi(argv[4]);limit=atoi(argv[5]);
 if(N>78||limit>250||stop>28)return 2;
 for(period=start;period<=stop;++period){
  int masks=0;
  for(bits=1;bits<(1<<period);bits+=2){
    bool prim=true;
    for(int k=1;k<period;++k)if(period%k==0&&((bits>>k)==(bits&((1<<(period-k))-1))))prim=false;
    if(!prim)continue;
    bool ok=false;
    for(int j=0;j<=192&&!ok;j++)ok=valid((double)(sq2+(phi-sq2)*j/192),1.e-9);
    if(ok){++masks;scan(scale);}
  }
  fprintf(stderr,"p=%d anchors=%d roots=%lld hits=%zu cpu=%.2f\n",period,masks,tested,hits.size(),(double)clock()/CLOCKS_PER_SEC);
 }
}
