#include <cstdio>
#include <cstring>
#include <cstdint>
#include <algorithm>
#include <cstdlib>
using namespace std;
static int a[12],x[1<<12][70];
static int cnt[8];
int main(int argc,char**argv){
 int n=atoi(argv[1]),h=n/2,r=(1<<n)-1,N=n*(n-1)/2;
 x[0][0]=1;
 char s[68];
 while(scanf("%67s",s)==1){
   int b=0;
   fill(a,a+n,0);
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) {
     if(s[b++]=='1') a[i]|=1<<j;else a[j]|=1<<i;
   }
   for(int m=1;m<=r;m++) {
     int k=__builtin_popcount(m);
     int d=k*(k-1)/2;
     int hi=d/2;
     fill(x[m],x[m]+hi+1,0);
     for(int t=m;t;t&=t-1){
       int i=__builtin_ctz(t),l=m^(1<<i);
       int delta=__builtin_popcount(m&a[i]);
       int len=min(hi-delta,d-k+1);
       for(int j=0;j<=len;j++) x[m][delta+j]+=x[l][j];
     }
     for(int j=0;j<=hi;j++) x[m][d-j]=x[m][j];
   }
   for(int k=0;k<=h;k++) {
      int j=1;
      while(j<=(N-k)/2 && 1ll*x[r][j]*x[r][j]>=1ll*x[r][j+1]*x[r][j-1]) j++;
      if(j<=(N-k)/2) {
          if(!cnt[k]++) printf("n %d quotient exponent %d fails at %d %s\n", n,k,j,s);
          break;
      }
      for(int j=1;j<=N-k;j++) x[r][j]-=x[r][j-1];
   }
 }
 for(int k=0;k<=h;k++) printf("n %d quotient failure k=%d count=%d\n",n,k,cnt[k]);
}
