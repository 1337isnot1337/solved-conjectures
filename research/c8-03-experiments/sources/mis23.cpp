#include <bit>
#include <algorithm>
#include <iostream>
#include <string>
#include <cassert>
using namespace std;
using u=unsigned;
constexpr int n=23;
u adj[n]; int hist[n+1],maxalpha,amax,totalct;
void bron(u P,u X,int size) {
 if(!P){
  if(!X){
   ++hist[size];
   amax=max(amax,size);if(size>=5)totalct++;
  }
  return;
 }
 int v=countr_zero(P|X);
 u cut=P&(adj[v]|(1u<<v));
 while(cut){
  u b=cut&-cut;cut^=b;
  u free=~(adj[countr_zero(b)]|b);
  bron(P&free,X&free,size+1);P&=~b;X|=b;
 }
}
int main(){
 int rows=0,mm=0;
 string graph;
 while(cin>>graph){
  fill(adj,adj+n,0);
  for(int y=0,t=0;y<n;y++)for(int x=0;x<y;x++,t++)if(((graph[1+t/6]-63)>>(5-t%6))&1){adj[x]|=1u<<y;adj[y]|=1u<<x;}
  totalct=amax=0;
  bron((1u<<n)-1,0,0);
  mm=max(mm,totalct);maxalpha=max(maxalpha,amax);
  ++rows;cout<<rows<<' '<<totalct<<' '<<amax<<'\n';
 }
 cerr<<rows<<" rows max MIS count "<<mm<<" max alpha "<<maxalpha<<'\n';
 for(int i=0;i<=n;i++)if(hist[i])cerr<<i<<':'<<hist[i]<<' ';
 cerr<<'\n';
}
