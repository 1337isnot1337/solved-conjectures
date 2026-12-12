#include <algorithm>
#include <cstdio>
#include <random>
#include <cmath>
using namespace std;
const int N=2070;
int k,n,x[N],mode;
int obj(int best=2000){
 int v=0;
 for(int ii=0;ii<n;ii++){
  int i=ii%2==0?ii/2:n-1-ii/2;
  for(int j=-1;j<=1;j+=2){
   int b[32]={x[i]*j},d=1,w=0;
   for(int a=i+j;a>=0&&a<n;a+=j){
      int y=x[a]*j;
      if(y>w+b[(d-1)/2]){
        w+=y-b[d/2];b[d++]=y;
        if(d==k+2){if(++v>=best)return best;break;}
      }
   }
  }
 }
 return v;
}
mt19937 gen(481);double u(){return ldexp(gen(),-32);}
int main(){
 for(k=3;k<=8;k++){
   n=(1<<k)+1;int best=10000;
   int g[N]={},a[1000];
   for(int j=0;j<60000;j++){
      int p=gen()%10+1,r=gen()%(n/2)+1,v=gen()%5+1;
      for(int i=0;i<p;i++)a[i]=1+gen()%v;
      int mode=gen()%5;
      for(int i=0;i<n-1;i++){
        int w=min(i,n-2-i);
        int h=mode==0?i:mode==1?w:mode==2?w%r:mode==3?(w<r?w:-1):int(gen()%p);
        g[i]=h<0?1:a[h%p];
        if(j%2==1&&gen()%10==1)g[i]+=gen()%4;
      }
      x[0]=0;for(int i=1;i<n;i++)x[i]=x[i-1]+g[i-1];
      int z=obj(best);
      if(z<best){
          best=z;if(z==0){for(int i=0;i<n;i++)printf("%d ",x[i]);printf("\n");break;}
      }
   }
   printf("k=%d best=%d\n",k,best);fflush(stdout);if(best==0)continue;
   if(k>6)continue;
   for(int tr=0;tr<24;tr++){
    int M=n+gen()%(2*n);for(int i=0;i<n;i++)x[i]=M*i/(n-1);
    int z=obj();best=min(best,z);
    for(int t=0;t<2300;t++){
      int a=(gen()%(n-2))+1;
      while(x[a+1]-x[a-1]==2)a=a==n-2?1:a+1;
      int p=x[a];x[a]=x[a-1]+1+gen()%(x[a+1]-x[a-1]-1);int h=obj();
      if(h==0){for(int i=0;i<n;i++)printf("%d ",x[i]);printf("\n");best=0;goto done;}
      best=min(best,h);if(h<=z||u()<exp((z-h)/(1.2*exp(-t/900.))))z=h;else x[a]=p;
    }
   }
   done:printf("iter %d: %d\n",k,best);fflush(stdout);
 }
}
