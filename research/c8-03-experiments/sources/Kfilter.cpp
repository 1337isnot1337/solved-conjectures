#include <algorithm>
#include <bit>
#include <cassert>
#include <iostream>
#include <vector>
#include <cstdint>
#include <string>
#include <set>
using namespace std;
using u=unsigned;
constexpr int n=22,k=5;
constexpr u all=(1u<<n)-1;
u g[n];
struct choice{u a,closed;int gain;bool alive=true;};
vector<choice> cand;
vector<int> tags[n];
int remain=0,maxbad=-1000,id; long long cnt=0;
void indep(u A,u B,u P,int sum) {
 if(popcount(A)>=2){
   int gain=(n+1)*popcount(A)-2*sum-2*popcount(B);
   if(gain>maxbad){
    for(u z=A;z;z&=z-1)tags[countr_zero(z)].push_back(cand.size());
    cand.push_back({A,A|B,gain});++remain;
   }
 }
 while(P){
  int v=countr_zero(P);P&=P-1;
  indep(A|(1u<<v),B|g[v],P&~g[v],sum+popcount(g[v]));
 }
}
struct state{u ban[k];u cls[k];};
void eliminate(state s){
 cnt++;
 for(int c=0;c<k;c++){
   u b=s.cls[c];
   for(int a=0;a<k;a++)if(a!=c)b&=s.ban[a];
   assert(b);
   auto &list=tags[countr_zero(b)];
   if(list.empty())continue;
   int j=0;
   for(auto idx:list){
    auto &p=cand[idx];
    if(!p.alive)continue;
    if((b&p.a)==b){
     for(int d=0;d<k;d++)if(d!=c && !(p.a&s.cls[d])){
       u b2=(s.cls[c]|s.cls[d])&~p.closed;
       for(int t=0;t<k;t++)if(t!=c && t!=d)b2&=s.ban[t];
       if(!b2){p.alive=false;--remain;break;}
     }
    }
    if(p.alive)list[j++]=idx;
   }
   list.resize(j);
 }
}
void rec(u rem,state s,int used){
 if(rem==0){eliminate(s);return;}
 int rank=999,v=0;u opt=0;
 for(u z=rem;z;z&=z-1){
  int a=countr_zero(z);u o=0;
  for(int c=0;c<k;c++)if(!(s.ban[c]>>a&1))o|=1u<<c;
  if(!o)return;
  int r=32*popcount(o)-popcount(g[a]&rem);
  if(r<rank){rank=r;v=a;opt=o;}
 }
 if(used<k)opt&=(2u<<used)-1;
 while(opt && remain){
   int c=countr_zero(opt);opt&=opt-1;
   state t=s;t.ban[c]|=g[v];t.cls[c]|=1u<<v;
   rec(rem^(1u<<v),t,max(used,c+1));
 }
}
int main(int argc,char**argv){
 id=atoi(argv[1]);if(argc>2)maxbad=atoi(argv[2]);
 string line;for(int i=1;i<=id;i++)cin>>line;
 int m=0;
 for(int j=0,t=0;j<n;j++)for(int i=0;i<j;i++,t++)if((line[t/6+1]-63)>>(5-t%6)&1){g[i]|=1u<<j;g[j]|=1u<<i;m++;}
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(!(g[i]>>j&1)&&!(g[i]&g[j]))return 0;
 indep(0,0,all,0);
 rec(all,{},0);
 cerr<<id<<" order "<<n<<" m "<<m<<" candidates "<<cand.size()<<" remaining "<<remain<<" tests "<<cnt<<'\n';
 for(auto &p:cand)if(p.alive)cout<<9*m+2*n-2*n*n+p.gain<<' '<<id<<' '<<p.a<<' '<<p.gain<<'\n';
}
