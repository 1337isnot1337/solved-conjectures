#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cassert>
using namespace std;
using lld=long long;
int n,binary,mask;
int plusi(int a, int b){return binary?a^b:(a+b)%n;}
int bit(int m, int b){return m>>b&1;}
int sizea(int x){return __builtin_popcount((unsigned)x);}
int shift(int m,int h){
 if(!h)return m;
 if(!binary)return (((unsigned)m<<h)&mask)|(m>>(n-h));
 int s=0; for(int v=m;v;v&=v-1)s|=1<<(h^__builtin_ctz(v));return s;
}
int d2(const int *y, int r){int d=0;for(int i=0;i<n;i++)d+=abs(y[i]-y[plusi(i,r)]);return d;}
int diff(int a,int b,int h){int c=0;for(int i=0;i<n;i++)c+=abs(a-bit(b,i)*h);return c;}
int d2v(const int*x,const int*y,int h){int c=0;for(int i=0;i<n;i++)c+=abs(x[i]-y[plusi(i,h)]);return c;}
bool addv(int*x,int*y,int l){
 for(int s=0;s<2;s++){
  int a[32]; for(int i=0;i<n;i++)a[i]=s?y[i]:x[i];
  sort(a,a+n); int sum=0,prev=0;
  for(int r=0;r<=n;r++){
    int K=l; for(int i=0;i<n;i++)K+=(i<r?1:-1)*a[i];
    int p=2*r-n;
    if(!p){continue;}
    if(p<0){p=-p;K=-K;}
    if((r==0||a[r-1]*p<=K)&&(r==n||K<=a[r]*p)){
      int dx=0,dy=0;for(int i=0;i<n;i++){dx+=abs(x[i]*p-K);dy+=abs(y[i]*p-K);}
      if(dx==p*l&&dy==p*l){printf("WIN n=%d scale=%d c=%d/%d\n",n,l,K,p);return true;}
    }
  }
 }
 return false;
}
bool representative(int a){
 if(binary)return true;
 for(int c=2;c<n;c++){
  int inv=0;
  for(int j=1;j<n;j++)if((j*c)%n==1)inv=j;
  if(!inv)continue;
  int b=0;for(int j=0;j<n;j++)if(bit(a,j))b|=1<<((c*j)%n);
  if(b<a)return false;
 }
 return true;
}
void run(int n0,int b0){
 n=n0; mask=(1<<n)-1;binary=b0;
 int nA=0,cover=0,flat=0,same=0,win=0;
 for(int A=2;A<mask;A+=2){
  int r=sizea(A);if(r<2||r>=n-1||r*(r-1)%(n-1))continue;
  int f=r*(r-1)/(n-1),u=r-f;
  int rows[32];bool ok=true;
  for(int j=0;j<n;j++){
   rows[j]=shift(A,j);
   if(j&&sizea(A&rows[j])!=f){ok=false; break;}
  }
  if(!ok||!representative(A))continue;
  nA++;
  if(binary&&nA>45)break;
  int x[32],y[32];
  for(int s=1;s<=mask;s+=2){
    int k=sizea(s);if(k<2||k>n-2)continue;
    int h=sizea(s&A);
    if(h*n<=k*r)continue;
    bool good=true;int maxw=0;
    for(int i=0;i<n;i++){
      int w=h-sizea(s&rows[i]);
      if(w<0||(w&&bit(s,i))){good=false;break;}
      maxw=max(w,maxw);y[i]=bit(s,i)-w;
    }
    if(!good)continue;
    bool lead=true;
    for(int i=1;i<n;i++)if(bit(s,i)&&shift(s,binary?i:n-i)<s){lead=false;break;}
    if(!lead)continue;
    cover++;int D=d2(y,1);if(!D||D%2)continue;
    for(int j=2;j<n;j++)if(d2(y,j)!=D){lead=false;break;}
    if(!lead)continue;
    flat++;
    int H=(n-2)*h-(r-1)*k;
    int a=D/2-H,b=f*D/2-u*a;
    if(a<f||b<maxw*f)continue;
    for(int i=0;i<n;i++){y[i]*=f;x[i]=i?bit(A,i)*a:-b;}
    D*=f;
    for(int i=0;i<n;i++){
      assert(d2v(x,y,i)==D);
      if(i)assert(d2v(x,x,i)==D&&d2v(y,y,i)==D);
    }
    same++;
    bool won=addv(x,y,D);
    if(won||same<=5)printf("EQUIL%d n=%d mode=%d A=%d S=%d h=%d a=%d b=%d t=%d D=%d\n",won,n,binary,A,s,h,a,b,f,D);
    win+=won;
  }
 }
 printf("SUMMARY n=%d mode=%d #A=%d dual=%d yself=%d xy=%d wins=%d\n",n,binary,nA,cover,flat,same,win);fflush(stdout);
}
int main(){for(int n:{7,11,13,15,16,19,21,23})run(n,0);run(16,1);}
