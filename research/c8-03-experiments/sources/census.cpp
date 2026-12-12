#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <string>
using namespace std;
using u=unsigned;
constexpr int n=23;
constexpr u ALL=(1u<<n)-1;
u g[n];
int countsets(u rem) {
 if(!rem)return 1;
 int v=countr_zero(rem); rem&=rem-1;
 return countsets(rem)+countsets(rem&~g[v]);
}
bool bip(u rem) {
 u a=0,b=0;
 while(rem) {
  u layer=rem&-rem;
  do {
   a|=layer;rem^=layer;
   u nxt=0;
   while(layer){nxt|=g[countr_zero(layer)];layer&=layer-1;}
   if(nxt&a)return false;
   layer=nxt&rem;swap(a,b);
  }while(layer);
 }
 return true;
}
int fail(u rem,int k){
 if(popcount(rem)<(k==4?12:k==3?6:k==2?3:1)) return k;
 if(k==3 && bip(rem)) return 6;
 if(k==2) {
  int v=countr_zero(rem);
  u A=rem&~g[v],B=rem&g[v];
  for(u z=A;z;z&=z-1)if((g[countr_zero(z)]&rem)!=B)return 0;
  for(u z=B;z;z&=z-1)if((g[countr_zero(z)]&rem)!=A)return 0;
  return 7;
 }
 for(u z=rem;z;z&=z-1) {
  int v=countr_zero(z);
  u next=rem&~(g[v]|(1u<<v));
  if(k==5&&popcount(next)<12)return 4;
  if(k==4&&popcount(next)<6)return 3;
  if(k==3&&popcount(next)<3)return 2;
 }
 for(u z=rem;z;z&=z-1){
  int v=countr_zero(z);
  auto q=fail(rem&~(g[v]|(1u<<v)),k-1);
  if(q)return q;
 }
 return 0;
}
int main(){
 string s;
 int rows=0,freq[16]={},mindist[23]={},maxcnt=0,maxdeg=0,maxE=0;
 while(cin>>s){
   ++rows;
   assert(s.size()==44 && s[0]==63+n);
   fill(g,g+n,0);
   int E=0;
   for(int j=0,t=0;j<n;j++)for(int i=0;i<j;i++,t++) if((s[1+t/6]-63)>>(5-t%6)&1){g[i]|=1u<<j;g[j]|=1u<<i;E++;}
   int q=fail(ALL,5);freq[q]++;if(q)continue;
   int d=n;
   for(u nei:g){d=min(d,popcount(nei));maxdeg=max(maxdeg,popcount(nei));}
   int ct=countsets(ALL);maxcnt=max(maxcnt,ct);maxE=max(maxE,E);
   mindist[d]++;
   cout<<rows<<' '<<E<<' '<<d<<' '<<ct<<'\n';
 }
 cerr<<rows<<" records, max independent set count "<<maxcnt<<", maxdegree "<<maxdeg<<", max E "<<maxE<<"\n";
 for(int j=0;j<16;j++)if(freq[j])cerr<<j<<":"<<freq[j]<<" ";cerr<<"\nmin degrees ";
 for(int j=0;j<n;j++)if(mindist[j])cerr<<j<<":"<<mindist[j]<<" ";cerr<<"\n";
}
