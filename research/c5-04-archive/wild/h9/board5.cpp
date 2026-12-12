#include <cstdio>
#include <algorithm>
#include <array>
using namespace std;
int F[1<<15],H[1<<15],dp[1<<15],jcost[1<<15],A[8],B[8],Y,stats[27][180],best;
int c[16],p[16][8],ns[5],ys[10];
inline int bitlow(int x){return x&(-x);}
void eval(int n,int rem,int h,int cost){
 if(!rem){
  stats[h][cost]++;
  if(2*h+cost<best)best=2*h+cost;
  return;
 }
 int t=bitlow(rem); rem-=t;
 for(int s=rem;s;s&=s-1){
  int w=bitlow(s),u=t|w;
  int z=cost;
  for(int i=0;i<n;++i)z+=jcost[A[i]|u];
  A[n]=u;
  eval(n+1,rem-w,h+dp[u],z);
 }
}
int main(){
 char name[64];
 while(scanf("%63s",name)==1){
  for(auto&x:c)x=0;
  for(int i=0;i<16;++i)for(int j=i+1;j<16;++j){
   int x;scanf("%d",&x);
   p[x][c[x]++]=((1<<i)+(1<<j))>>1;
  }
  for(auto&x:F)x=0;
  for(auto&x:H)x=0;
  for(auto&v:stats)for(auto&x:v)x=0;
  for(int l=1;l<=15;++l)for(int a=1;a<8;++a){
   H[p[l][0]|p[l][a]]++;
   for(int b=1;b<a;++b)for(int d=1;d<b;++d)F[p[l][a]|p[l][b]|p[l][d]]++;
  }
  best=500;
  for(Y=1;Y<32768;++Y)if(__builtin_popcount(Y)==5){
   int i=0,j=0;
   for(int x=Y;x;x&=x-1){ns[i++]=bitlow(x);for(int t=(x&(x-1));t;t&=t-1)ys[j++]=bitlow(t)+bitlow(x);}
   int O=32767^Y;
   for(int u=O;u;u=(u-1)&O){
    if(__builtin_popcount(u)==2){
     int s=0;for(int x:ns)s+=H[u|x]!=0;
     dp[u]=s;
    }
    if(__builtin_popcount(u)==4){
     int s=0;for(int x:ys)s+=F[u|x]!=0;
     jcost[u]=s;
    }
   }
   eval(0,O,0,0);
  }
  printf("%s min %d/10\n",name,best);
  for(int i=0;i<=6;++i){
   int tot=0,mean=0,good=0;
   for(int j=0;j<101;j++){
    tot+=stats[i][j];mean+=j*stats[i][j];
    if(j+2*i<10)good+=stats[i][j];
   }
   printf("%d: %d avg %.2f wins %d\n",i,tot,double(mean)/max(tot,1),good);
  }
  fflush(stdout);
 }
}
