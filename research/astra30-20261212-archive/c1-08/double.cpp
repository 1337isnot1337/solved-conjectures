#include "colgame.h"
Game g; Eval<4> a;Eval<5>b;using M=array<U,4>;
int main(){
 g.init(14); for(int m:{1,12,13,15,23,25,34,35}) {g.edge(m/10,m%10);g.edge(6+m/10,6+m%10);}
 M mask{57,37,35,30};for(auto&v:mask)v|=v<<6;
 for(int c=0;c<4;c++){
   Game h=g; BITS(t,mask[c])h.edge(13,idx(t));M r=mask;r[c]=0;
   a.set(h);b.set(h); 
   // Bob plays 13 with c. This leaves two copies plus a wait.
   auto bad=b.after(h.all,{r[0],r[1],r[2],r[3],0},false,13,c);
   cout<<c<<" after="<<bad<<" good:";cout.flush();
   for(int i=0;i<14;i++)for(int j=0;j<4;++j) if(!(r[j]>>i&1)&&a.after(h.all,r,false,i,j)) cout<<" "<<i<<"/"<<j;
   cout<<" "<<clock()*1./CLOCKS_PER_SEC<<endl;
 }
}
