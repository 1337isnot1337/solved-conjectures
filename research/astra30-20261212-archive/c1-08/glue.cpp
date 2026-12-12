#include "colgame.h"
using M=array<U,4>; Eval<4,15> a;Eval<5,15>b;
struct P {Game g;M p;};
P duplicate(P q,U add){
  P p=q;int start=8;int vert[8]={};
  U shared=add+192;
  for(int i=0;i<8;i++)vert[i]=(shared>>i&1)?i:start++;
  p.g.n=start;p.g.all=(1u<<start)-1;
  for(int i=0;i<8;i++){
   for(int j=0;j<i;j++)if(q.g.e[i]>>j&1)p.g.edge(vert[i],vert[j]);
   for(int c=0;c<4;c++)if(q.p[c]>>i&1)p.p[c]|=1u<<vert[i];
  }
  return p;
}
int main(int argc,char**argv){
 string l; int n=0;long long ok=0,hits=0,wins=0,tests=0;int hist[8][4]={};
 while(getline(cin,l)){
    istringstream in(l);string m,t,c;int av,uv;P q;in>>m>>t>>av>>uv>>c>>q.p[0]>>q.p[1]>>q.p[2]>>q.p[3];q.g.g6(c);n++;
    if(m[0]!='_')continue;
    for(U sh=0;sh<64;sh++){
     P p=duplicate(q,sh);tests++;int j=pop(sh);
     auto&g=p.g;auto&v=p.p;bool good=true;
     a.set(g);b.set(g);
     array<U,5> w={0,v[0],v[1],v[2],v[3]};
     if(!a.solve(g.all,v,false))good=false;
     if(good){ok++;hist[j][0]++;}
     if(!b.after(g.all,w,false,7,0)){
       hits++;hist[j][1]++;
       if(good)wins++;
       if(good||hits<5){
        cout<<(good?"WIN":"hit")<<" "<<n<<" "<<sh<<" "<<g.code();for(auto r:v)cout<<" "<<r;cout<<endl;
       }
       if(good)return 0;
     }
    }
    if(n%10==0)cerr<<n<<" "<<tests<<" ok="<<ok<<" hits="<<hits<<" "<<wins<<" cpu="<<clock()*1./CLOCKS_PER_SEC<<endl;
 }
 cerr<<n<<" "<<tests<<" ok="<<ok<<" hits="<<hits<<" "<<wins<<" cpu="<<clock()*1./CLOCKS_PER_SEC<<endl;
 for(int i=0;i<=6;i++)cerr<<i<<" "<<hist[i][0]<<" "<<hist[i][1]<<endl;
}
