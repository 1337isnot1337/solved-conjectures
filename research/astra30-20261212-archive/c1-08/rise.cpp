#include "colgame.h"
Eval<4,13> a; Eval<5,13> b;
int main(){
 string s;array<U,4> p;int x,y;int ix=0;int hist[32]={},hits=0;
 while(cin>>s>>p[0]>>p[1]>>p[2]>>p[3]>>x>>y){
   Game g;g.g6(s);g.n++;g.all|=64;
   a.set(g); b.set(g);int bad=0;U badmask=0;
   for(int i=0;i<6;i++)for(int c=0;c<4;c++)if(!(p[c]>>i&1)&&!a.after(g.all,p,true,i,c)){bad++;badmask|=1<<i;}
   hist[bad]++;
   for(int c=0;c<4;c++){
    auto q=p;q[c]=0;a.sortm(q);
    if(!a.solve(63,q,false))continue;
    hits++;cout<<ix<<" "<<s<<" del "<<c<<" bad "<<bad<<" "<<badmask<<" "<<a.solve(127,q,false)<<a.solve(63,q,true)<<endl;
   }
   ++ix;
 }
 cerr<<hits<<" passing, bad histogram ";for(int j=0;j<32;j++)if(hist[j])cerr<<j<<":"<<hist[j]<<" ";cerr<<endl;
}
