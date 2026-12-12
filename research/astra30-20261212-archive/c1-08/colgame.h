#pragma once
#include <bits/stdc++.h>
using namespace std;
using U=unsigned;
using LL=unsigned long long;
using L2=__uint128_t;
constexpr int MAX=16;
using Graph=array<U,MAX>;
inline U lo(U u) {return u&-u;}
inline int idx(U u) {return __builtin_ctz(u);}
inline int pop(U u) {return __builtin_popcount(u);}
#define BITS(t,b) for(U t=(b);t;t&=t-1)
struct Game {
  Graph e{};
  int n=0;
  U all=0;
  void init(int m) {n=m;all=(1u<<m)-1;e.fill(0);}
  void edge(int v,int w) {e[v]|=1u<<w;e[w]|=1u<<v;}
  void toggle(int v,int w) {e[v]^=1u<<w;e[w]^=1u<<v;}
  void g6(string s){
    init(s[0]-63);assert(n<=MAX);int p=0;
    for(int i=0;i<n;i++)for(int j=0;j<i;j++,p++)
      if((s[1+p/6]-63)>>(5-p%6)&1)edge(i,j);
  }
  string code() const {
    string s=string(1,n+63);int p=0,x=0;
    for(int i=0;i<n;i++)for(int j=0;j<i;j++){x=(x<<1)|((e[i]>>j)&1);if(++p==6){s+=char(x+63);x=p=0;}}
    if(p)s+=char((x<<(6-p))+63);
    return s;
  }
};
inline LL mix(LL a){
  a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;a*=0x94d049bb133111ebULL;return a^(a>>31);
}
template<int K,int LOG=17> struct Eval:Game{
  using Masks=array<U,K>;
  struct Record { L2 key; unsigned ver; bool side,answer;};
  vector<Record> tab;
  unsigned version=0;
  LL nodes=0,hits=0;
  Eval():tab(1u<<LOG){}
  void set(const Game&g){(Game&)*this=g;if(!++version){for(auto &q:tab)q.ver=0;version++;}}
  bool root(U f=0,bool alice=false){Masks b{};b[K-1]=f;return solve(all,b,alice);}
  static inline void sortm(Masks&b){
    for(int i=1;i<K;i++){U x=b[i];int j=i;while(j && x<b[j-1]){b[j]=b[j-1];--j;}b[j]=x;}
  }
  inline bool after(U u,Masks b,bool alice,int v,int c) {
    u^=1u<<v;b[c]|=e[v];for(auto &x:b)x&=u;sortm(b);
    return solve(u,b,!alice);
  }
  bool solve(U u,const Masks& b,bool alice) {
    nodes++;
    U blocked=u;
    for(U x:b)blocked&=x;
    if(blocked)return false;
    if(!(u&(u-1)))return true;
    L2 key=u;
    for(U x:b)key=(key<<16)|x;
    static_assert(K<=7);
    Record &r=tab[mix((LL)key^((LL)(key>>64)*0x9e3779b97f4a7c15ULL))>>(64-LOG)];
    if(r.ver==version&&r.key==key&&r.side==alice){hits++;return r.answer;}
    bool a=search(u,b,alice);
    r={key,version,alice,a};return a;
  }
  bool search(U u,const Masks& b,bool alice){
    U dg=0, danger1=0, threat=0;
    int counts[K+1]={};
    U opt[MAX]={};int score[MAX]={};
    BITS(t,u){
      U bit=lo(t);int v=idx(t);
      U colors=0;int degree=pop(e[v]&u);
      for(int j=0;j<K;j++)if(!(bit&b[j]))colors|=1u<<j;
      opt[v]=colors;
      int free=pop(colors);
      if(degree>=free){
        dg|=bit;counts[free]++;score[v]=64*(K+1-free)+degree*4;
        if(free==1){
          danger1|=bit;U killers=e[v]&u&~b[idx(colors)];
          if(killers){if(!alice)return false;threat|=bit;}
        }
      }else score[v]=degree;
    }
    if(!dg)return true;
    int i=0;
    for(int f=1;f<=K;f++)if(counts[f]){
      i+=counts[f];
      if(f<2*i-int(alice))break;
      if(i==pop(dg))return true;
    }
    U choices=u;
    if(threat){
      BITS(t,threat){
        int v=idx(t);
        U killers=e[v]&u&~b[idx(opt[v])];
        U replies=lo(t);
        if(!(killers&(killers-1)))replies|=killers;
        U common=u;
        BITS(k,killers)common&=e[idx(k)];
        replies|=common&~e[v]&~b[idx(opt[v])];
        choices&=replies;
        if(!choices)return false;
      }
    }
    U seen=0;
    while(choices){
      int v=-1,h=-1;
      BITS(t,choices){
        int w=idx(t);
        int s=alice?score[w]:(16*pop(e[w]&dg)+8*pop(e[w]&danger1)+pop(e[w]&u));
        if(s>h){h=s;v=w;}
      }
      U bit=1u<<v;choices^=bit;
      bool twin=false;
      BITS(t,seen){
        int w=idx(t);
        if(opt[w]==opt[v] && !((e[v]^e[w])&(u^bit^lo(t)))){twin=true;break;}
      }
      if(twin)continue;
      seen|=bit;
      U cols=opt[v];
      while(cols){
        int c=-1;int best=-1000;
        BITS(t,cols){
          int j=idx(t);
          int rank=pop(b[j]&e[v]&dg)*8+pop(b[j]);
          if(!alice)rank=-rank;
          if(rank>best){c=j;best=rank;}
        }
        cols^=1u<<c;
        if(c>0&&b[c-1]==b[c])continue;
        if(after(u,b,alice,v,c)==alice)return alice;
      }
    }
    return !alice;
  }
};
