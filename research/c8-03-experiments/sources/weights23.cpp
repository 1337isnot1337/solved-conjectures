#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <string>
#include <iostream>
using namespace std;
using Set=uint32_t;
constexpr int n=23;
Set adj[n];
int cnt[n+1],m[n];
void lists(Set I, Set candidates) {
 int k=popcount(I);
 ++cnt[k];
 if(!candidates)for(Set z=I;z;z&=z-1){
   auto &a=m[countr_zero(z)];a=max(a,k);
 }
 while(candidates){
  Set v=candidates & -candidates;
  candidates ^= v;
  lists(I | v, candidates & ~adj[countr_zero(v)]);
 }
}
int main(){
 int i=0;
 string line;
 while(cin>>line){
  ++i;
  fill(adj,adj+n,0);fill(m,m+n,0);fill(cnt,cnt+n+1,0);
  int E=0;
  for(int v=0,t=0;v<n;v++)for(int u=0;u<v;u++,t++)
    if((line[1+t/6]-63)>>(5-t%6)&1){
     adj[u]|=1u<<v;adj[v]|=1u<<u;E++;
    }
  lists(0,(1u<<n)-1);
  int a=0,total=0,val=E,need=n;
  for(auto f:m)a+=f;
  for(int j=n;j>=0;j--){
    total+=cnt[j];int x=min(need,cnt[j]);val+=x*j;need-=x;
  }
  cout<<i<<' '<<E<<' '<<total<<' '<<val<<' '<<E+a<<' '<<min(val,E+a)<<'\n';
 }
}
