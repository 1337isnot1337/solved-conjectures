#include <iostream>
#include <cassert>
#include <bit>
#include <algorithm>
#include <string>
#include <array>
using namespace std;
using u=unsigned;
constexpr int n=23;
constexpr u all=(1u<<n)-1;
u g[n];
bool color4(u W,array<u,4> bans={},int use=0){
 if(!W)return true;
 int best=10000,vertex=-1;u can=0;
 for(u z=W;z;z&=z-1){
  int v=countr_zero(z);u o=0;
  for(int c=0;c<4;c++)if(!(bans[c]>>v&1u))o|=1u<<c;
  if(!o)return false;
  int r=32*popcount(o)-popcount(W&g[v]);
  if(r<best){best=r;can=o;vertex=v;}
 }
 can&=(2u<<use)-1;
 while(can){
  int c=countr_zero(can);can&=can-1;
  auto b=bans;b[c]|=g[vertex];
  if(color4(W^(1u<<vertex),b,max(use,c+1)))return true;
 }
 return false;
}
int main(){
 int row=0,freq[24]={},crit[24]={};
 string line;
 while(cin>>line){
  row++;
  assert(line.size()==44);
  fill(g,g+n,0);
  for(int j=0,t=0;j<n;j++)for(int i=0;i<j;i++,t++)if((line[1+t/6]-63)>>(5-t%6)&1){g[i]|=1u<<j;g[j]|=1u<<i;}
  u good=0;int d=24;
  for(int v=0;v<n;v++){
   d=min(d,popcount(g[v]));
   if(popcount(g[v])<4||!color4(all^(1u<<v)))good|=1u<<v;
  }
  freq[popcount(good)]++;
  if(!good)crit[d]++;
  cout<<row<<' '<<d<<' '<<popcount(good)<<' '<<good<<'\n';
 }
 for(int i=0;i<24;i++)if(freq[i]||crit[i])cerr<<i<<' '<<freq[i]<<' '<<crit[i]<<'\n';
}
