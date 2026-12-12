#include "colgame.h"
using M=array<U,4>;
Game g;Eval<4,13>a;Eval<5,13>b;
template<int K> string table(Eval<K,13>&z,typename Eval<K,13>::Masks p){
 string s;z.set(g);
 for(int i=0;i<K;i++){
    if(p[i]&128){s+="-/";continue;}
    auto t=p;t[i]|=g.e[7];bool played=false;
    for(int j=0;j<K;j++)if(!(t[j]&64)){
        auto f=t;f[j]|=g.e[6];for(auto &m:f)m&=63;z.sortm(f);
        if(z.solve(63,f,false)){s+=char('0'+j);played=true;}
    }
    if(!played)s+="_";s+="/";
 }
 return s;
}
int main(){
 string s,k,tmp;M p;
 while(cin>>s>>p[0]>>p[1]>>p[2]>>p[3]>>k>>tmp){
   g.g6(s); array<U,5> q{p[0],p[1],p[2],p[3],0};
   string t=table<4>(a,p),l=table<5>(b,q);
   U av=0,uv=0;for(int i=0;i<4;i++){if(!(p[i]&64))av|=1u<<i;if(!(p[i]&128))uv|=1u<<i;}
   cout<<l<<" "<<t<<" "<<av<<" "<<uv<<" "<<s;for(auto m:p)cout<<" "<<m;
   cout<<" "<<(int)b.after(g.all,q,false,7,0)<<" "<<(int)b.solve(127,{0,0,0,0,0},true)<<endl;
 }
}
