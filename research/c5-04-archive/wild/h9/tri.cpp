#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include <vector>
#include <array>
using namespace std;
using I=uint64_t;
struct Hash{size_t operator()(I x)const noexcept{return (x*11400714819323198485ull)^(x>>21);}};
using Map=unordered_map<I,I,Hash>;
using Row=array<Map,3>;
int cap;
int dg(I x,int j){return x>>(6*j)&63;}
I unit(int i,int j){return I(1)<<(6*(3*i+j));}
int ce(int a){return (a+2)/3;}
bool ok(I k){
 int c=ce(dg(k,8));if(c>cap)return false;
 return c+ce(dg(k,6))+ce(dg(k,7))<=cap&&c+ce(dg(k,2))+ce(dg(k,5))<=cap;
}
bool fin(I k){
 int q=(dg(k,3)+dg(k,4)+dg(k,5))%3;
 int v=(dg(k,1)+dg(k,4)+dg(k,7))%3;
 return !q&&!v&&!(dg(k,2)%3+dg(k,5)%3+dg(k,6)%3+dg(k,7)%3+dg(k,8)%3);
}
void combine(Map&out,const Map&A,const Map&B,bool last=false){
 for(auto [k,v]:A)for(auto [s,u]:B)if(ok(k+s)&&(!last||fin(k+s)))out[k+s]+=v*u;
}
Map cycle(int len,bool root){
 Map R;
 for(int start=0;start<(root?1:3);start++){
  Row a;
  for(int s=0;s<3;s++)if(root||start==s)a[s][0]++;
  for(int h=0;h<len;h++){
   bool last=h+1==len;
   Row b;
   for(int s=0;s<3;s++)for(auto[k,w]:a[s])for(int j=0;j<3;j++){
    I one=k+unit(s,j);
    if(last){
     I z=one+(root?0:unit(start,j));
     if(ok(z))R[z]+=w;
    }else for(int i=0;i<3;i++){
     I z=one+unit(i,j);
     if(ok(z))b[i][z]+=w;
    }
   }
   a=move(b);
  }
 }
 return R;
}
int main(int argc,char**argv){
 assert(argc>2);
 cap=atoi(argv[1]);int n=-1;
 Map T;
 for(int q=argc-1;q>=2;q--){
  int sz=atoi(argv[q]);n+=2*sz;
  Map C=cycle(sz,q==2),Q;
  if(T.empty())T=move(C);else{
   combine(Q,T,C,q==2);T=move(Q);
  }
  fprintf(stderr,"level %d (%d) %zu entries\n",q,sz,T.size());
 }
 assert(n<40);
 for(auto[k,w]:T)if(fin(k)){
  for(int j=0;j<9;j++)printf("%d ",dg(k,j));
  printf("%llu\n",(unsigned long long)w);
 }
}
