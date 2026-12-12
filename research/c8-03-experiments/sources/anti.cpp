#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using u=unsigned;
constexpr int n=23;
constexpr u ALL=(1u<<n)-1;
u g[n];
struct Solver{
 vector<u> sets[n];
 int k;
 uint64_t calls=0,total=0,limit=0;
 u solution[5]={};
 void bron(u S,u P,u X){
   if(!P){
    if(!X && popcount(S)>=k)for(u w=S;w;w&=w-1)sets[countr_zero(w)].push_back(S);
    return;
   }
   int pivot=countr_zero(P|X);
   u choices=P&(g[pivot]|(1u<<pivot));
   while(choices){
    const int v=countr_zero(choices);u bit=1u<<v;
    u nbr=~(g[v]|bit);
    bron(S|bit,P&nbr,X&nbr);
    P^=bit;X|=bit;choices^=bit;
   }
 }
 struct State{u color[5];u ban[5];};
 bool rec(u rem,State st,int used) {
   ++total;
   if(++calls>limit)return false;
   if(!rem){copy(st.color,st.color+5,solution);return true;}
   int best=0,rank=10000;u options=0;
   for(u m=rem;m;m&=m-1){
     int v=countr_zero(m);u opt=0;
     for(int i=0;i<k;i++)if(!((st.ban[i]>>v)&1))opt|=1u<<i;
     if(!opt)return false;
     int r=32*popcount(opt)-popcount(g[v]&rem);
     if(r<rank){best=v;rank=r;options=opt;}
   }
   u b=1u<<best;
   if(used<k)options&=(2u<<used)-1;
   while(options){
     int c=countr_zero(options);options&=options-1;
     auto next=st;
     next.color[c]|=b;next.ban[c]|=g[best];
     int nextused=max(used,c+1);
     if(nextused>=k-1) for(u z:sets[best]){
       if(z&st.color[c])continue;
       int missing=-1;
       for(int i=0;i<k;i++)if(!(z&next.color[i])){if(missing>=0){missing=-2;break;}missing=i;}
       assert(missing!=-1);
       if(missing>=0)next.ban[missing]|=z;
     }
     if(rec(rem^b,next,nextused))return true;
     if(calls>limit)return false;
   }
   return false;
 }
 bool check(u W,int colors,long long maxnodes){
   calls=0;limit=maxnodes;k=colors;
   for(int i=0;i<n;i++)sets[i].clear();
   bron(0,W,0);
   return rec(W,{},0);
 }
};
int main(int argc,char**argv){
 int from=1,to=315457;
 long long cutoff=100000;
 if(argc>1)to=atoi(argv[1]);
 if(argc>2)cutoff=atoll(argv[2]);
 if(argc>3)from=atoi(argv[3]);
 Solver solver;
 string s;int rows=0,sol=0,tries=0,limited=0;
 int freq[24]={};
 while(cin>>s){
   if(++rows>to)break;if(rows<from)continue;
   assert(s.size()==44 && s[0]==63+n);
   fill(g,g+n,0);
   int E=0;
   for(int j=0,t=0;j<n;j++)for(int i=0;i<j;i++,t++) if((s[1+t/6]-63)>>(5-t%6)&1){g[i]|=1u<<j;g[j]|=1u<<i;E++;}
   int ord[n];
   for(int i=0;i<n;++i)ord[i]=i;
   sort(ord,ord+n,[](int a,int b){return popcount(g[a])>popcount(g[b]);});
   bool ok=false;int trunc=0;
   for(int v:ord){
     ++tries;u W=ALL&~(g[v]|(1u<<v));
     if(solver.check(W,4,cutoff)){
       ok=true;sol++;
       break;
     }
     trunc+=solver.calls>solver.limit;
   }
   if(!ok){
    freq[popcount(g[ord[n-1]])]++;
    limited+=trunc>0;
    cout<<rows<<' '<<E<<' '<<popcount(g[ord[0]])<<' '<<popcount(g[ord[n-1]])<<' '<<trunc<<'\n';
   }
   if(rows%10000==0)cerr<<rows<<" rows, "<<sol<<" solved, "<<tries<<" tries, "<<solver.total<<" nodes\n";
 }
 cerr<<sol<<" solved, "<<tries<<" tries, "<<solver.total<<" nodes, "<<limited<<" limited\n";
 for(int i=0;i<n;i++)if(freq[i])cerr<<i<<":"<<freq[i]<<" ";cerr<<"\n";
}
