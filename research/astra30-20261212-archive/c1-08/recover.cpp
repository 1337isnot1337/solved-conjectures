#include "colgame.h"
using M=array<U,4>;
struct Recover{
 Eval<4,12> small;
 Eval<5,12> big;
 long long n=0,step=0,survive=0,win=0,multi=0,ordinary=0;
 bool can(const Game&h,const M&p){
    U a=p[0]&p[1]&p[2]&p[3]; if(a)return false;
    for(int i=0;i<4;i++){
        U f=h.all;for(int j=0;j<4;j++)if(i!=j)f&=p[j];
        BITS(v,f)if(h.e[idx(v)]&~p[i])return false;
    }
    return true;
 }
 void bob(Game h,M q) {
   int u=h.n++;h.all|=1u<<u;
   for(int c=0;c<4;c++){
     if(c&&q[c]==q[c-1])continue;
     auto g=h;BITS(t,q[c])g.edge(u,idx(t));
     small.set(g);
     for(U mask=0;mask<16;mask++)if(!(mask>>c&1)){
      auto p=q;p[c]=0;
      for(int i=0;i<4;i++)if(mask>>i&1)p[i]|=1u<<u;
      ++step;if(!can(g,p))continue;
      sort(p.begin(),p.end());++survive;
      if(!small.solve(g.all,p,false))continue;
      ++win;
      if(!p[1])++multi;
      if(!p[2])++ordinary;
      if(win<4||(!p[1]&&multi<4)){cout<<g.code();for(auto x:p)cout<<" "<<x;cout<<" trigger "<<c<<endl;}
     }
   }
 }
 void recover(Game g,M p){
  int a=g.n++;g.all|=1u<<a;
  for(int c=0;c<4;c++){
   if(c&&p[c]==p[c-1])continue;
   for(U nb=p[c];;nb=(nb-1)&p[c]){
     auto h=g; BITS(t,nb)h.edge(a,idx(t));
     for(U rest=nb;;rest=(rest-1)&nb){
       for(U mask=0;mask<16;mask++)if(!(mask>>c&1)){
         ++n;auto q=p;q[c]^=rest;
         for(int i=0;i<4;i++)if(mask>>i&1)q[i]|=1u<<a;
         sort(q.begin(),q.end());bob(h,q);
       }
       if(!rest)break;
     }
     if(!nb)break;
   }
  }
 }
 void stat(){cerr<<n<<" "<<step<<" "<<survive<<" "<<win<<" "<<multi<<" "<<ordinary<<" cpu "<<clock()*1./CLOCKS_PER_SEC<<endl;}
};
int main(){
 Recover check;string code;M p;int a,b;
 while(cin>>code>>p[0]>>p[1]>>p[2]>>p[3]>>a>>b){Game g;g.g6(code);check.recover(g,p);}
 check.stat();
}
