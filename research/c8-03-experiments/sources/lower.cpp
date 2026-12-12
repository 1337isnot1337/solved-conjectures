#include <cstdint>
#include <algorithm>
#include <bit>
#include <iostream>
#include <fstream>
#include <vector>
#include <string>
#include <cassert>
#include <numeric>
#include <unordered_set>
using namespace std;
using u=unsigned;
using m=__uint128_t;
constexpr int h=22,k=5;
u g[h]={};
vector<u> maximal;
m all,verts[h];
vector<m> clauses;
unsigned long long cnt,tot;
int bad=0,pass=0;
int low(m x){if((uint64_t)x)return countr_zero((uint64_t)x);return 64+countr_zero((uint64_t)(x>>64));}
int len(m x){return popcount((uint64_t)x)+popcount((uint64_t)(x>>64));}
void put(m x){
 ++tot; assert(x);
 for(m y:clauses)if((x&y)==y)return;
 auto it=remove_if(clauses.begin(),clauses.end(),[x](m y){return (x&y)==x;});
 clauses.erase(it,clauses.end());clauses.push_back(x);
}
struct state{m seen[k];u ban[k];};
void rec(u rem,state s,int used){
 if(!rem){
   assert(used==k); ++cnt;
   m good=all;
   for(int c=0;c<k;c++)good&=s.seen[c];
   if(good)++pass;else ++bad;

   for(int a=0;a<k;a++){
    m hit=all;for(int c=0;c<k;c++)if(c!=a)hit&=s.seen[c];
    put(hit);
   }
   return;
 }
 int best=0,rank=1<<20;u options=0;
 for(u z=rem;z;z&=z-1){
  int v=countr_zero(z);u opt=0;
  for(int c=0;c<k;c++)if(!((s.ban[c]>>v)&1))opt|=1u<<c;
  if(!opt)return;
  int score=32*popcount(opt)-popcount(g[v]&rem);
  if(score<rank){best=v;rank=score;options=opt;}
 }
 if(used<k)options&=(2u<<used)-1;
 while(options){
  int c=countr_zero(options);options&=options-1;
  state t=s;
  t.ban[c]|=g[best];t.seen[c]|=verts[best];
  rec(rem^(1u<<best),t,max(used,c+1));
 }
}
void bron(u S,u P,u X){
 if(!P){if(!X && popcount(S)>=k-1)maximal.push_back(S);return;}
 int v=countr_zero(P|X);
 u rem=P&(g[v]|(1u<<v));
 while(rem){
  int w=countr_zero(rem);rem&=rem-1;u b=1u<<w;
  u z=~(g[w]|b);
  bron(S|b,P&z,X&z);P^=b;X|=b;
 }
}
int main(int argc,char**argv){
 int idx=atoi(argv[1]);string line;
 for(int i=1;i<=idx;i++)cin>>line;
 for(int j=0,t=0;j<h;j++)for(int i=0;i<j;i++,t++)if(((line[t/6+1]-63)>>(5-t%6))&1){g[i]|=1u<<j;g[j]|=1u<<i;}
 bron(0,(1u<<h)-1,0);assert(maximal.size()<128);
 all=(m(1)<<maximal.size())-1;
 for(int j=0;j<(int)maximal.size();j++)for(int v=0;v<h;v++)if(maximal[j]&(1u<<v))verts[v]|=m(1)<<j;
 rec((1u<<h)-1,{},0);
 cerr<<idx<<" colorings "<<cnt<<" no-rainbow "<<bad<<" has-rainbow "<<pass<<" total "<<tot<<" clauses "<<clauses.size()<<" MIS "<<maximal.size()<<"\n";
 for(u x:maximal)cout<<x<<" ";cout<<"\n";
 for(m x:clauses){while(x){cout<<low(x)<<' ';x&=x-1;}cout<<'\n';}
}
