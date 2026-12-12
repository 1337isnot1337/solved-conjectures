#include <algorithm>
#include <cstdio>
#include <random>
using namespace std;
int k,n,x[2048];
int score(int best){
 int v=0;
 for(int ii=0;ii<n;ii++){
   int i=ii%2==0?ii/2:n-1-ii/2,j=i-1,l=i+1,r=0,b=0;
   while((j>=0||l<n)&&b<=k){
     int y=l==n||(j>=0&&x[i]-x[j]<x[l]-x[i])?x[i]-x[j--]:x[l++]-x[i];
     if(y>r){r+=y;b++;}
   }
   if(b>k&& ++v>=best)return best;
 }
 return v;
}
int main(){
 mt19937 gen(456);
 for(k=4;k<=8;k++){
   n=(1<<k)+1;int best=100;
   int g[1000]={},a[1000];
   for(int j=0;j<170000;j++){
      int p=gen()%10+1,r=gen()%(n/2)+1,v=gen()%5+1;
      for(int i=0;i<p;i++)a[i]=1+gen()%v;
      int mode=gen()%4;
      for(int i=0;i<n-1;i++){
        int w=min(i,n-2-i);
        int h=mode==0?i:mode==1?w:mode==2?w%r:w<r?w:-1;
        g[i]=h<0?1:a[h%p];
        if(j%2==1&&gen()%10==1)g[i]+=gen()%4;
      }
      x[0]=0;for(int i=1;i<n;i++)x[i]=x[i-1]+g[i-1];
      int z=score(best);
      if(z<best){
          best=z;if(z==0){for(int i=0;i<n;i++)printf("%d ",x[i]);printf("\n");break;}
      }
   }
   printf("k=%d best=%d\n",k,best);fflush(stdout);
 }
}
