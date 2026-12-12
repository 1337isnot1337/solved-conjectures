#define main main1
#include "unbounded.cpp"
#undef main
int main(){
 Lift<4> h;
 string s;array<U,4> p;int x,y;h.depth=1;
 while(cin>>s>>p[0]>>p[1]>>p[2]>>p[3]>>x>>y){
    Game g;g.g6(s);h.seed(g,p);
 }
}
