#include "colgame.h"
template<int K> void score(Game g,array<U,K> p) {
    Eval<K> a; Eval<K+1>b;
    sort(p.begin(),p.end()); array<U,K+1> q{};
    copy(p.begin(),p.end(),q.begin()+1);
    for(int i=0;i<3;i++){
      a.set(g);b.set(g);
      cout<<K<<" "<<g.n<<": "<<a.solve(g.all,p,false)<<a.solve(g.all,p,true)<<"->"<<b.solve(g.all,q,false)<<b.solve(g.all,q,true)<<endl;
      g.all|=1u<<g.n;g.n++;
    }
}
int main(){
 Game g;g.init(8);for(int m:{4,5,14,15,25,60,61,63,64,65,70,71,72,73,74,75})g.edge(m/10,m%10);
 score<3>(g,{72,64,0});
 g.n=7;g.all=127;g.e[7]=0;for(U &x:g.e)x&=127;score<3>(g,{72,64,63});
 g.init(6);for(int m:{1,12,13,15,23,25,34,35})g.edge(m/10,m%10);
 score<4>(g,{57,37,35,30});
 g.init(11);for(int v:{0,1})for(int w:{2,3,4,5,6,7})g.edge(v,w);g.edge(8,2);g.edge(8,3);g.edge(9,4);g.edge(9,5);
 score<3>(g,{1920,1920,127});
}
