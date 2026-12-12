#include "colgame.h"
template<int K> using Mask=array<U,K>;
template<int K> struct Lift {
 Eval<K,13> small;
 Eval<K+1,13> big;
 int depth=2;
 long long s[7]={},ok[7]={};
 void go(Game g,Mask<K> old,int d=1) {
   U b=1u<<g.n;
   Game h=g; h.n++; h.all|=b;
   bool alice=d&1;
   for(int i=0;i<K;++i){
    if(i&&old[i-1]==old[i])continue;
    for(U t=old[i];;t=(t-1)&old[i]){
     h.e[g.n]=t;
     BITS(u,t)h.e[idx(u)]|=b;
     if(alice) big.set(h); else small.set(h);
     for(U v=t;;v=(v-1)&t){
      for(U allowed=(1u<<K)-1;allowed;--allowed){
       if(!(allowed>>i&1))continue;
       auto p=old; p[i]^=v;
       for(int j=0;j<K;j++)if(!(allowed>>j&1))p[j]|=b;
       sort(p.begin(),p.end());
       if((int)count(p.begin(),p.end(),0)<max(0,K-1-(depth-d)))continue;
       s[d]++;
       if(alice){
          Mask<K+1> q{}; copy(p.begin(),p.end(),q.begin()+1);
          if(big.solve(h.all,q,true)) continue;
       } else if(!small.solve(h.all,p,false))continue;
       ok[d]++;
       if(d==depth||!(d&1)){
         if(ok[d]<8||d==depth){
          cout<<d<<" "<<h.code();for(U c:p)cout<<" "<<c;
          cout<<" last: "<<i<<" "<<t<<" "<<v<<" "<<allowed<<endl;
         }
       }
       if(d<depth){go(h,p,d+1); if(alice)big.set(h);else small.set(h);}
      }
      if(!v)break;
     }
     BITS(u,t)h.e[idx(u)]^=b;
     if(!t)break;
    }
   }
 }
 void seed(Game g,Mask<K> p){
   sort(p.begin(),p.end());small.set(g);big.set(g);
   Mask<K+1> q{};copy(p.begin(),p.end(),q.begin()+1);
   assert(small.solve(g.all,p,false)&&!big.solve(g.all,q,false));
   go(g,p);
   for(int i=1;i<=depth;i++)cerr<<i<<": "<<s[i]<<" "<<ok[i]<<" ";cerr<<" cpu "<<1.*clock()/CLOCKS_PER_SEC<<endl;
 }
};
int main(int argc,char**argv){
 Lift<4> h; h.depth=argc==1?4:atoi(argv[1]);Game g;g.init(6);
 for(int m:{1,12,13,15,23,25,34,35})g.edge(m/10,m%10);
 h.seed(g,{57,37,35,30});
}
