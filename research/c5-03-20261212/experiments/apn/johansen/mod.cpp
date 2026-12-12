#include <cstdio>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <numeric>
using namespace std;
using u=uint32_t;
int n; u N, M, poly;
u mul(u x,u y){u z=0;while(y){if(y&1)z^=x;y>>=1;x<<=1;if(x&N)x^=poly;}return z;}
u powr(u x,u e){u z=1;while(e){if(e&1)z=mul(z,x);e>>=1;x=mul(x,x);}return z;}
bool prim(){u m=M;for(u t=2;t*t<=m;t++)if(m%t==0){if(powr(2,M/t)==1)return false;do{m/=t;}while(m%t==0);}return (m==1||powr(2,M/m)!=1)&&powr(2,M)==1;}
int main(int argc,char**argv){
for(n=3;n<=(argc>1?atoi(argv[1]):17);n++){
N=1u<<n;M=N-1;
for(poly=N|3;!prim();poly+=2);
printf("%d %u\n",n,poly);continue;
vector<int8_t> tab(3*M); vector<u> ex(M);
u val=1;
for(u i=0;i<M;i++){ex[i]=val;val=mul(val,2);}
u mask=0;
for(int j=0;j<n;j++){u b=1u<<j;u tr=b;for(int i=1;i<n;i++){b=mul(b,b);tr^=b;}if(tr>1)return 2;if(tr)mask|=1u<<j;}
for(u i=0;i<M;i++){tab[2*M+i]=tab[M+i]=tab[i]=__builtin_parity(ex[i]&mask)?-1:1;}
for(int d=1;5*d<=n;d++)if(n%d==0){
 u q=1u<<d, h=M/(q-1);vector<int>gold(q-1),t(q-1),prime(q-1);
 bool ok=1;
 for(int s=1;2*d*s<=n;s++)if(gcd(d*s,n)==d){
   fill(t.begin(),t.end(),0);
   u e=(1u<<(s*d))+1,j=0;
   for(u i=0;i<M;i++){
     int a=tab[j];for(u b=0;b<q-1;b++)t[b]+=a*tab[M+h*b-i];
     j+=e;if(j>=M)j-=M;
   }
   if(s==1)gold=t;if(t[0]!=gold[0]){puts("COUNTER");return 1;}
   ok &= (t==gold);
   if(n/d>=5&&d>=2&&n/d!=6){printf("n=%d d=%d s=%d values",n,d,s);for(int x:t)printf(" %d",x);puts("");}
 }
 if(!ok)printf("DIFF E at n=%d d=%d\n",n,d);
}fflush(stdout);
}
}
