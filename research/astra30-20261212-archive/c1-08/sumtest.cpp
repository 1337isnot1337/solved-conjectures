#define main main0
#include "pos.cpp"
#undef main
template<int K> void sum(Game g,array<U,K> p) {
    auto h=g; h.init(2*g.n);for(int i=0;i<g.n;i++){h.e[i]=g.e[i];h.e[i+g.n]=g.e[i]<<g.n;}
    for(U&c:p)c|=c<<g.n;
    score<K>(h,p);
}
int main(){
 Game g; g.init(6);for(int m:{1,12,13,15,23,25,34,35})g.edge(m/10,m%10);
 sum<4>(g,{57,37,35,30});
 g.init(7); for(int m:{4,5,14,15,25,60,61,63,64,65})g.edge(m/10,m%10);
 sum<3>(g,{72,64,63});
}
