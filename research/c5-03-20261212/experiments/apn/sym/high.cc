#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <numeric>
#include <set>
#include <vector>
#include <map>
using namespace std;
long inv(long a,long n) {
 long b=n,u=1,v=0;while(b){long t=a/b;a-=t*b;u-=t*v;swap(a,b);swap(u,v);}
 assert(a==1);return (u%n+n)%n;
}
int main(int argc,char**argv){
for(int n=atoi(argv[1]);n<=atoi(argv[2]);++n){
 int m=(1<<n)-1,r=n/2-(n%2==0);if(!(n&(n-1)))continue;
 vector<int> log(m+1),plus(m);int f;
 for(f=3;f<=m;f+=2){
  fill(log.begin(),log.end(),-1);int i=0,x=1;
  for(;i<m&&log[x]<0;i++){
    log[x]=i;x<<=1;if(x>m)x^=(m+1)+f;
  }
  if(i==m&&x==1)break;
 }
 assert(f<=m);
 for(int i=1;i<=m;i++)plus[log[i]]=log[i^1];
 vector<int> orb;vector<unsigned char> skip(m),wt(m+1);
 for(int i=1;i<=m;i++)wt[i]=wt[i/2]+i%2;
 for(int i=1;i<m;i++)if(!skip[i]){
  int t=i;do{skip[t]=1;t=t*2%m;}while(t!=i);
  if(wt[i]<n-r)orb.push_back(i);
 }
 stable_sort(orb.begin(),orb.end(),[&](int i,int j){return wt[i]<wt[j];});
 vector<int> reps;
 fill(skip.begin(),skip.end(),0);
 map<int,int> types;
 int high=0,passed=0;
 for(int d=3;d<m;d+=2)if(!skip[d]&&gcd(d,m)==1){
  int e=inv(d,m);
  for(int x:{d,e}){int y=x;do{skip[y]=1;y=y*2%m;}while(y!=x);}
  if(wt[e]>r+1||wt[d]>r+1)continue;
  int b=0;
  for(auto i:orb){
   b=max(b,wt[1L*i*d%m]-wt[i]);if(b>r||wt[1L*i*e%m]>wt[i]+r){b=r+1;break;}
  }
  if(b>r)continue;
  for(int i=1;i<m;++i)b=max(b,wt[1L*i*d%m]-wt[i]);
  if(b>r)continue;
  ++high;
  int V=2;set<int> degs;vector<int> counts(m);
  for(int i=1;i<m;i++){
   int j=1L*plus[i]*d%m,k=plus[1L*i*d%m];
   int l=plus[(j+m-int(1L*d*i%m))%m];assert(l>=0);
   int z=(1L*d*i+l)%m;counts[z]++;
   if(j==k){
    assert(z==0);V++;int p=i,t=0;do{p=p*2%m;t++;}while(p!=i);degs.insert(t);
   }
  }
  types[V]++;
  int g=0;for(int i=1;i<m;i++)g=gcd(g,counts[i]);
  if(V>=(1<<(n-b))||V!=(V&-V)||degs.size()>0&&*degs.rbegin()==n||(g&-g)<g){
   printf("interesting n %d d %d r %d V %d g %d deg",n,d,b,V,g);
   for(int i:degs)printf(" %d",i);
   puts("");
  }
  if(V>(1<<(n-b))&&g>(g&-g))passed++;
 }
 printf("n=%d f=%d high=%d survive=%d histogram",n,f,high,passed);
 for(auto [v,c]:types)printf(" %d:%d",v,c);
 puts("");fflush(stdout);
}
}
