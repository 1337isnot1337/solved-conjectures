#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <cassert>
#include <cstring>
#include <vector>
#include <set>
#include <utility>
using namespace std;
using U=unsigned;
int pc(U x){return popcount(x);}
U bit(int i){return 1u<<i;}
#define EACH(i,S) for(U temp##i=(S),i; temp##i && (i=countr_zero(temp##i),1); temp##i&=temp##i-1)
constexpr int M=32;
int loss(U*g,int a,int b){
 int s=5*pc(g[a]&g[b]);U m=(g[a]|g[b])&~(bit(a)|bit(b));
 while(m){int i=countr_zero(m);m&=m-1;s+=pc(g[i]&m);}
 return s;
}
double wt(int l){return l>9?0.:3./(17+3*l);}
struct Model{
 int id,n,k;
 U g[M]{},red[M]{},deep[M]{},sat=0,parts=0;
 int d[M]{};
 int base[M][M]{};
 vector<pair<int,int>>Q;
 double w=0;
 bool tri(int x){
  EACH(i,g[x])if(g[i]&g[x])return true;
  return false;
 }
 bool twin(int x,int y){
  EACH(z,g[y]&~bit(x))if(pc(g[x]&g[z])>=4)return true;
  return false;
 }
 bool rich(int x,int y){
  if(tri(x)||tri(y)||!twin(x,y)||!twin(y,x))return false;
  EACH(z,g[y]&~bit(x))EACH(t,g[y]&~(bit(x)|bit(z)))if(pc(g[x]&g[z]&g[t])>=3)return true;
  return false;
 }
 bool read(int num){
  if(scanf("%d%d",&n,&k)!=2)return false;
  id=num;
  for(int i=0;i<n;i++){assert(scanf("%u",&g[i])==1);if(pc(g[i])==5)sat|=bit(i);}
  for(int j=0;j<k;j++){
    int x,y;assert(scanf("%d%d",&x,&y)==2);Q.emplace_back(x,y);
    red[x]|=bit(y);red[y]|=bit(x);
    d[x]++;d[y]++;parts|=bit(x)|bit(y);
    base[x][y]=base[y][x]=loss(g,x,y);
    w+=wt(base[x][y]);
  }
  for(auto[x,y]:Q)if(d[x]==5&&d[y]==5)deep[x]|=bit(y),deep[y]|=bit(x);
  return true;
 }
};
vector<Model> V;
long long nodes=0;
int lim=2050;
struct Map{
 U dom=0,ran=0;int f[M],b[M];
 void add(int x,int y){dom|=bit(x);ran|=bit(y);f[x]=y;b[y]=x;}
};
struct Glue{
 Model &A,&B;
 int z,zz;
 bool test(const Map&m){
  ++nodes;
  U options=B.deep[zz];
  EACH(y,options&m.ran)if(A.red[z]&bit(m.b[y]))options^=bit(y);
  if(!options)return false;
  U a[M],b[M];
  memcpy(a,A.g,sizeof(a));memcpy(b,B.g,sizeof(b));
  int lft=0,rgt=0;U left=0,right=0;int best=100;
  EACH(x,m.dom){
    int y=m.f[x];
    EACH(i,A.g[x]&m.dom)b[y]|=bit(m.f[i]);
    EACH(i,B.g[y]&m.ran)a[x]|=bit(m.b[i]);
    if(pc(a[x])>5||pc(b[y])>5)return false;
    U p=a[x]&~m.dom,q=b[y]&~m.ran;
    int forced=pc(a[x])+pc(q)-5;
    if(forced>0){
     if(pc(p)<forced||pc(q)<forced)return false;
     int cost=pc(p)*pc(q);
     if(forced==pc(p))p&=-p,cost=pc(q);
     else if(forced==pc(q))q&=-q,cost=pc(p);
     if(cost<best)best=cost,left=p,right=q,lft=x,rgt=y;
    }
  }
  double S=A.w,T=B.w;
  for(auto[x,y]:A.Q){
   int l=loss(a,x,y);
   if(m.dom&bit(x)&&m.dom&bit(y))l=max(l,loss(b,m.f[x],m.f[y]));
   if(l>9)return false;
   S-=wt(A.base[x][y])-wt(l);
   if(S<2.-1.e-9)return false;
  }
  for(auto[x,y]:B.Q){
   int l=loss(b,x,y);
   if(m.ran&bit(x)&&m.ran&bit(y))l=max(l,loss(a,m.b[x],m.b[y]));
   if(l>9)return false;
   T-=wt(B.base[x][y])-wt(l);
   if(T<lim/1000.-1.e-9)return false;
  }
  if(!left)return true;
  EACH(x,left)EACH(y,right){
   Map h=m;h.add(x,y);
   if(test(h))return true;
  }
  return false;
 }
};
bool can(Model&A,int x,int z){
 for(auto&B:V){
  if(B.k==16||B.id==103||B.id==165)continue;
  for(int zz=0;zz<B.n;zz++)if(B.deep[zz]){
   EACH(xx,B.g[zz]){
     if(!(B.deep[zz]&~bit(xx)))continue;
     Map m{};m.add(x,xx);m.add(z,zz);
     if(Glue{A,B,z,zz}.test(m)){printf("confirmed possible %d/%d %d-%d with %d/%d %d-%d\n",A.id,A.k,x,z,B.id,B.k,xx,zz);return true;}
   }
  }
 }
 return false;
}
int main(int argc,char**argv){
 if(argc>1)lim=atoi(argv[1]);
 while(1){Model a{};if(!a.read(V.size()))break;V.push_back(a);}
 int ok=0,bad=0;
 for(auto &A:V){
  if(A.id!=50&&A.id!=103&&A.id!=110&&A.id!=145&&A.id!=165)continue;
  U free=0,blocked=0;
  for(int x=0;x<A.n;x++)if(A.d[x]==5){
    bool safe=true;
    EACH(z,A.g[x])if(can(A,x,z)){safe=false;break;}
    if(safe)free|=bit(x);else blocked|=bit(x);
  }
  bool hit=false;double w=A.w;
  for(auto [x,y]:A.Q)if((free&bit(x))&&(free&bit(y))){
    if(A.deep[x]&bit(y))hit=true;
    w-=wt(A.base[x][y])/41.;
  }
  if((hit&&A.w>=lim/1000.)||w<2.)ok++;
  else bad++;
  printf("%d %.6f %s %.6f free=%x bad=%x n=%lld\n",A.id,A.w,hit?"hit":"miss",w,free,blocked,nodes);fflush(stdout);
 }
 printf("ok %d bad %d\n",ok,bad);
}
