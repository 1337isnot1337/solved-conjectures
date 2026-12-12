#include <algorithm>
#include <cstdio>
#include <random>
#include <cmath>
#include <vector>
#include <numeric>
using namespace std;
const int N=140;
int r[N][N],k,n; int par[2*N],lefts[2*N],rights[2*N];double x[N];
mt19937_64 gen(321); double u(){return ldexp(gen(),-64);}
void dfs(int v,int code,int d){
 if(v<n){r[v][v]=code;return;}
 dfs(lefts[v],code,d+1);dfs(rights[v],code+(1<<d),d+1);
}
void tree(){
 vector<int> vs(n);iota(vs.begin(),vs.end(),0);
 for(int i=n;i<2*n-1;i++){
  int a=gen()%vs.size();lefts[i]=vs[a];vs[a]=vs.back();vs.pop_back();
  a=gen()%vs.size();rights[i]=vs[a];vs[a]=i;
 }
}
double C[N][32],H[N],best0;
double obj(bool print=false){
 if(print)printf("n=%d k=%d\n",n,k);
 dfs(2*n-2,0,0);double ans=0,w=100,ww=-100;
 double L=*min_element(x,x+n),R=*max_element(x,x+n);
 for(int i=0;i<n;i++){
  double *c=C[i];fill(c,c+32,100);
  for(int j=0;j<n;j++)if(i!=j){
    int dep=__builtin_ctz((unsigned)(r[i][i]^r[j][j]));
    c[dep]=min(c[dep],abs(x[i]-x[j]));
  }
  nth_element(c,c+k,c+32);
  double p=accumulate(c,c+k,0.);
  double h=p/max(R-x[i],x[i]-L);w=min(w,h);ww=max(ww,h);ans+=min(h,1.01);
  if(print)printf("(%d,%.9f,%.4f) ",r[i][i],x[i],h);
 }
 best0=w;
 if(print)printf("worst=%.6f\n",w);
 return w+3.*ans/n;
}
int main(){
 for(k=3;k<=6;k++){
  n=(1<<k)+1;
  double res=-1;
  for(int tr=0;tr<16;tr++){
   tree();for(int i=0;i<n;i++)x[i]=u();
   int steps=3500;
   double z=obj();
   for(int j=0;j<steps;j++){
    int a=gen()%n;double w=x[a];
    int b=gen()%n;double t=pow(1e-3,1.*j/steps);
    if(gen()%5==0)swap(x[a],x[b]);
    else{b=a;x[a]=clamp(w+(2*u()-1)*(.04+.8*pow(t,.35)),0.,1.);}
    double h=obj();
    if(best0>res){res=best0;if(res>1.00002){obj(true);fflush(stdout);goto done;}}
    if(h>z||u()<exp((h-z)/(.12*t)))z=h;
    else{if(b!=a)swap(x[a],x[b]);x[a]=w;}
   }
  }
  done:printf("best %d %.6f\n",k,res);fflush(stdout);
 }
}
