#include <cstdio>
#include <vector>
#include <numeric>
#include <cstdint>
#include <map>
#include <algorithm>
using namespace std;
using i64=long long;
int mods[]={0,3,7,11,19,37,67,131,285,529,1033,2053,4179,8219,16427,32771,65581,131081,262183,524327,1048585};
int mu(int d){
 int v=1;
 for(int p=2;p<=d;p++)if(d%p==0){d/=p;v*=-1;if(d%p==0)return 0;}
 return v;
}
int phi(int d){int v=0;for(int a=1;a<=d;++a)if(gcd(a,d)==1)++v;return v;}
int ram(int n,int k){int v=0;for(int a=1;a<=n;a++)if(n%a==0&&k%a==0)v+=a*mu(n/a);return v;}
struct Field{
 int n,q,m,poly;vector<int>ex,log,sign;
 int mul(int a,int b){int z=0;while(b){if(b&1)z^=a;b>>=1;a*=2;if(a&q)a^=poly;}return z;}
 Field(int n):n(n),q(1<<n),m(q-1),poly(mods[n]),ex(m*2),log(q),sign(q){
  int mask=0;
  for(int i=0;i<n;i++){int a=1<<i, t=0;for(int j=0;j<n;j++){t^=a;a=mul(a,a);}if(t>1)__builtin_abort();mask|=t<<i;}
  int a=1;for(int j=0;j<m;j++){log[a]=j;ex[j]=ex[j+m]=a;sign[a]=__builtin_parity(a&mask)?-1:1;a=mul(a,2);}
 }
 i64 G(int k){int ans=0,step=(1<<k)+1;for(int j=0;j<m;j++)ans+=sign[ex[(i64(j)*step)%m]]*sign[ex[m-j]];return ans;}
};
int main(){
 for(int n=2;n<=10;n++){
   int q=1<<n,rmax=min(7,20/n);
   Field F(n);vector<vector<i64>> traces(rmax+1,vector<i64>(n));
   vector<int>dual(q);for(int a=1;a<q;a++)for(int i=1;i<q;i*=2)if(F.sign[F.mul(a,i)]<0)dual[a]|=i;
   for(int j=0;j<q-1;j++){
     vector<i64> a(q);a[F.ex[j]]=1;
     for(int r=1;r<=rmax;r++){
      a[0]=0;
      for(int b=1;b<q;b*=2)for(int i=0;i<q;i+=b+b)for(int k=i;k<i+b;k++){
        i64 x=a[k],y=a[k+b];a[k]=x+y;a[k+b]=x-y;
      }
      vector<i64> old=a;
      for(int k=0;k<q-1;k++)a[F.ex[k]]=old[dual[F.ex[k]]]*F.sign[F.ex[q-1-k]];
      for(int s=0;s<n;s++)traces[r][s]+=a[F.ex[(j<<s)%(q-1)]];
     }
   }
   for(int r=1;r<=rmax;r++){
     Field L(n*r);i64 W=0,H=0;map<int,i64> vals;bool equal=true;
     for(int i=0;i<n;i++){
       int d=gcd(n,i);if(vals.count(d)&&vals[d]!=traces[r][i])equal=false;
       vals[d]=traces[r][i];
       W+=ram(n,i)*traces[r][i];
     }
     W/=phi(n);
     for(int e=1;e<=n;e++)if(n%e==0)H+=mu(n/e)*L.G(e);
     printf("n=%d r=%d W=%lld H=%lld %s %s ",n,r,W,H,((r&1)?W:-W)==H?"YES":"NO",equal?"equiv":"DIFF");
     for(auto p:vals)printf("%d:%lld ",p.first,p.second);
     puts("");fflush(stdout);
   }
 }
}
