#include "colgame.h"
#include "gen.h"
struct Count{
 Eval<4,12> a; Eval<5,12>b;
 long long cnt=0,win=0,flip=0;int n=0;
 void run(const OGraph &o){
  Game g; g.init(o.n); n=o.n;
  for(int i=0;i<n;i++)g.e[i]=o.adj[i];
  a.set(g);b.set(g);
  U m=g.all;U hood[128]={};
  for(U i=1;i<=m;++i)hood[i]=hood[i^lo(i)]|g.e[idx(i)];
  for(U i=0;i<=m;i++)for(U j=i;j<=m;j++)for(U k=j;k<=m;k++){
    U must=hood[i&j&k];
    U blocked=i&j&k;
    U never=blocked|(i&j&hood[m^k])|(i&k&hood[m^j])|(j&k&hood[m^i]);
    if(never&must)continue;
    U opt=m&~(never|must);
    for(U s=opt;;s=(s-1)&opt){
     U l=s|must;if(l<k)break;
     ++cnt;
     if(a.solve(m,{i,j,k,l},false)){
        win++; if(!b.solve(m,{0,i,j,k,l},false)){
          ++flip;
          cout<<g.code()<<" "<<i<<" "<<j<<" "<<k<<" "<<l<<" "<<b.solve(m,{0,i,j,k,l},true)<<" "<<a.solve(m,{i,j,k,l},true)<<'\n';
        }
     }
     if(!s)break;
    }
  }
 }
};
int main(){
  vector<OGraph> V(1);Count c;
  for(int n=1;n<=6;++n){
    V=extend(V);
    if(n==6)for(auto &g:V)c.run(g);
    cerr<<n<<" "<<V.size()<<" "<<c.cnt<<" "<<c.win<<" "<<c.flip<<" "<<clock()*1./CLOCKS_PER_SEC<<endl;
  }
}
