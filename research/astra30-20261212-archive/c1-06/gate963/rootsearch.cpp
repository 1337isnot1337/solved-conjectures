#include <algorithm>
#include <cstdio>
#include <random>
#include <cmath>
using namespace std;
const int N=135;
int k,n,mode;double x[N];
mt19937_64 gen(322);double u(){return ldexp(gen(),-64);}
double obj(){
 int a=1000;
 double v=0;
 sort(x,x+n);
 for(int i=0;i<n;i++){
  int j=i-1,l=i+1;double r=0,old=0;int b=0;
  while(j>=0||l<n){
    double y=l==n||(j>=0&&x[i]-x[j]<x[l]-x[i]) ? x[i]-x[j--]:x[l++]-x[i];
    if(y>r+1e-10){old=r;r+=y;b++;}
    if(b==k+1)break;
  }
  double R=mode?2.-x[i]:1./0.;
  if(b>=k+1)v+=1.+min(.12,(R-r)/r);
  else v+=.1*b/k;
 }
 return -v;
}
int main(){
 for(mode=0;mode<2;mode++)for(k=2;k<=6;k++){
  n=(1<<k)+1;double q=-1e10;
  for(int tr=0;tr<14;tr++){
   x[0]=0;x[n-1]=1;
   for(int i=1;i<n-1;i++)x[i]=u();
   double z=obj();
   for(int t=0;t<4500;t++){
    int a=gen()%(n-2)+1;
    double t0[N];copy(x,x+n,t0);
    x[a]=x[a-1]+(x[a+1]-x[a-1])*u();
    if(min(x[a]-x[a-1],x[a+1]-x[a])<1e-5){x[a]=t0[a];continue;}
    double h=obj();
    if(h>q){q=h;if(h>-n*.1-.001){for(int i=0;i<n;i++)printf("%.6f ",x[i]);printf("\n");goto done;}}
    if(h>=z||u()<exp((h-z)/(.5*exp(-t/1400.))))z=h;
    else copy(t0,t0+n,x);
   }
  }
  done:printf("mode %d k%d %.3f\n",mode,k,q);fflush(stdout);
 }
}
