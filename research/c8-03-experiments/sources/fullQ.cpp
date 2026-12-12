#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
constexpr int n=22;
using U=uint32_t;
using M=__uint128_t;
M incidence[n];
int m;
U adj[n];
struct State {
    U ban[5];
    M hit[5];
};
vector<M> constraints;
uint64_t leaves, nodes;
M selected;
void add(M clause){
    if(!clause) {cerr<<"zero\n";exit(2);}
    for(M a:constraints)if((a&clause)==a)return;
    constraints.erase(remove_if(constraints.begin(),constraints.end(),[clause](M a){return (a&clause)==clause;}),constraints.end());
    constraints.push_back(clause);
}
void test_color(U remaining, const State& s, int used){
 ++nodes;
 if(!remaining){
  ++leaves;add(s.hit[0]&s.hit[1]&s.hit[2]&s.hit[3]&s.hit[4]); return;
 }
 int v=-1,best=-1;
 for(U z=remaining;z;z&=z-1) {
  int u=countr_zero(z);
  int rank=popcount(adj[u]&remaining);
  for(auto mask:s.ban)rank+=n*((mask>>u)&1);
  if(rank>best){v=u;best=rank;}
 }
 for(int c=0;c<=min(4,used+1);c++){
  if((s.ban[c]>>v)&1)continue;
  State t=s;t.ban[c]|=adj[v];t.hit[c]|=incidence[v];
  if(t.hit[1]&t.hit[2]&t.hit[3]&t.hit[4]&selected)continue;
  test_color(remaining^(1u<<v),t,max(c,used));
 }
}
int main(){
 cin>>m;assert(m<128);
 for(U &v:adj)cin>>v;
 for(int i=0;i<m;i++){
  U a;cin>>a;
  while(a){
   incidence[countr_zero(a)]|=M(1)<<i;
   a&=a-1;
  }
 }
 int k;while(cin>>k){
  selected=0;
  for(int j=0;j<k;j++){int i;cin>>i;selected|=M(1)<<i;}
  leaves=nodes=0;constraints.clear();test_color((1u<<n)-1,{},0);
  cout<<"Q "<<nodes<<' '<<leaves<<' '<<constraints.size()<<'\n';
  for(auto q:constraints){
   for(int j=0;j<m;j++)if((q>>j)&1)cout<<j<<' ';
   cout<<'\n';
  }
  cout.flush();
 }
}
