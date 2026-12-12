#include <cmath>
#include <cstdio>
#include <algorithm>
using namespace std;
long long partitions[200][200];
int main(){
 for(int j=1;j<200;j++)for(int i=0;i<200;i++){
 partitions[i][j]=partitions[i][j-1]+(i>=j?partitions[i-j][j]:1);
 if(partitions[i][j]>100000000000000LL)partitions[i][j]=100000000000001LL;
 }
 long long N=0,nth=0,ni=0;
 int maxg=0,maxk=0, Di[5]={};
 for(int d=3;d<280;d++){
  for(int c=(d+1)/2;c<d;c++)for(int b=c+1;b<d;b++)for(int A=0;A<d-b;A++){
   int r=d-c,T=b-r; double x=max(1.*r*r/c,1.*T);
   x=floor(x);double M=x*x>=4*d ? ceil(2*d/(x+sqrt(x*x-4*d))-1e-9):1e4;
   double ub=T+M+1;for(int j=0;j<1;j++)ub=T+(r+ub)*(1+M)/(d+ub);
   if(ub+1e-5<x)continue;
   int K=floor(d*log((d-1.-A)*(b+c)/c/d/(2.-1./(d-1)))+1e-6);
   if(K<1)continue;
   if(x>=A+2*sqrt(d)+2*M){ni++;continue;}
   if(x*x/d-2>A+2*sqrt(d))continue;
   if(x*x/d>2+A+2*sqrt(d))continue;
   if(maxg<K){maxg=K;printf("d %d c %d b %d A %d budget %d x %.1lf M %.1lf\n",d,c,b,A,K,x,M);}
   N+=partitions[K][A+1];nth++;maxk=max(maxk,d);Di[d/60]++;
  }
 }
 printf("nonint %lld %lld maxd %d K %d, int tuples %lld\n",nth,N,maxk,maxg,ni);
 for(auto i:Di)printf("%d ",i);puts("");
}
