#include<iostream>
#include<vector>
#include<array>
#include<algorithm>
using namespace std;
using V=array<long long,22>;
constexpr int K=1<<21;
V dp[K];
int e[21],m;
bool ok[K];
const V& f(int s) {
 if(ok[s])return dp[s];
 ok[s]=1;
 auto &a=dp[s];
 if(s==0){a[0]=1;return a;}
 int j=__builtin_ctz(s);s^=1<<j;
 auto add=[&](int r){
    auto &v=f(r);
    for(int i=1;i<=m;i++)a[i]+=v[i-1];
 };
 add(s);
 for(int u=s;u;u&=u-1){
  int k=__builtin_ctz(u);if(e[k]&e[j])continue;
  int t=s^(1<<k);
  add(t);
  for(int v=u&(u-1);v;v&=v-1){
   int l=__builtin_ctz(v);
   if(!(e[l]&(e[k]|e[j])))add(t^(1<<l));
  }
 }
 return a;
}
int main(){
 for(int n=1,g=1;n<=7;n++){
  for(int i=0;i<n-1;i++)e[m++]=(1<<i)+(1<<(n-1));
  auto a=f((1<<m)-1);int z=0;
  long long tot=0;
  cout<<n;
  for(int i=0;i<=15;i++)if(a[i]){tot+=a[i];cout<<" "<<i<<":"<<a[i]/double(g);}
  cout<<" total "<<tot<<" / "<<g<<" = "<<tot*1./g<<endl;
  g*=n;
 }
}
