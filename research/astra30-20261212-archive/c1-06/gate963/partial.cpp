#include <algorithm>
#include <cstdio>
#include <random>
#include <cmath>
using namespace std;
const int N=140;
int k,n,M,x[N],mode;
mt19937 gen(4577);double u(){return ldexp(gen(),-32);}
int obj(){
 int v=0;
 for(int i=0;i<n;i++){
  for(int side=0;side<2;side++){int j=side?i-1:-1,l=side?n:i+1,r=min(i?x[i]-x[i-1]:M,i==n-1?M:x[i+1]-x[i]),b=1;
  while(j>=0||l<n){
    int y=l==n||(j>=0&&x[i]-x[j]<x[l]-x[i]) ? x[i]-x[j--]:x[l++]-x[i];
    if(y>r){r+=y;b++;}
    if(b==k+1)break;
  }
  if(b>=k+1 && (!mode||x[i]+r<2*M))v++;}
 }
 return v;
}
int main(){
 for(k=2;k<=6;k++)for(mode=0;mode>=0;mode--){
  n=(1<<k)+1;int q=n+1;
  for(int tr=0;tr<30;tr++){
   M=n+tr;
   x[0]=0;x[n-1]=M;
   for(int i=1;i<n-1;i++)x[i]=M*i/(n-1);
   int z=obj();q=min(q,z);
   for(int t=0;t<1800;t++){
    int a=(gen()%(n-2))+1;
    while(x[a+1]-x[a-1]==2)a=a==n-2?1:a+1;
    int p=x[a];
    x[a]=x[a-1]+1+gen()%(x[a+1]-x[a-1]-1);
    int h=obj();
    if(h==0){for(int i=0;i<n;i++)printf("%d ",x[i]);printf("\n");q=0;goto done;}
    q=min(q,h);
    if(h<=z||u()<exp((z-h)/(1.0*exp(-t/900.))))z=h;else x[a]=p;
   }
  }
  done:printf("mode %d k%d %d\n",mode,k,q);fflush(stdout);
 }
}
