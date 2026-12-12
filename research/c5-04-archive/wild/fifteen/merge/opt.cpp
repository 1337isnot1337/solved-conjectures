#include<algorithm>
#include<array>
#include<cmath>
#include<cstdint>
#include<iostream>
#include<map>
#include<random>
#include<vector>
#include<cassert>
using namespace std;
constexpr int X=511,A=512,W=280;
using K=uint64_t;
array<int,45> edge;
array<array<int,3>,W> q;
struct Row {int h,j;array<int16_t,W> r;};
map<K,Row> rows;
void init(){
 int p=0,z=0;
 for(int i=0;i<10;i++)for(int j=0;j<i;j++)edge[p++]=(1<<i)+(1<<j);
 vector<int> T;
 for(int i=0;i<=X;i++)if(__builtin_popcount(i)==3)T.push_back(i);
 for(int t:T) for(int u:T)if(t<u&&!(t&u)&&(X^t^u)>u)q[z++]={t,u,X^t^u};
 assert(z==280);
}
int bits(K k){
 int v=0;while(k){v|=edge[__builtin_ctzll(k)];k&=k-1;}
 return v;
}
const Row* build(K k){
 if(rows.count(k))return &rows.at(k);
 int z=0,E=0,a[3],t=0;
 for(K m=k;m;m&=m-1){
  int x=edge[__builtin_ctzll(m)];assert(!(E&x));E|=x;
  if(x&A)z=x^A;else a[t++]=x;
 }
 int ext=X&~E,r=t-1-(z==0);
 assert(0<=r&&r<=2&&t<=3);
 Row& w=rows[k];w.h=z?0:r;w.j=r==2;
 auto cost=[&](int c){
  if((X^c)==(E&X&~z)&&t==3)return 10;
  if((ext&c)==c)return 1;
  for(int i=0;i<t;i++)if((a[i]&c)==a[i]){
   if(z==(c^a[i]))return 10;
   return (ext&c)?r:0;
  }
  return 0;
 };
 for(int p=0;p<W;p++){
  int d=0;for(int c:q[p])d+=cost(c);w.r[p]=d;
 }
 return &w;
}
mt19937 rnd(1019);
int load(int wantedh,int wantedj,array<K,15>&base){
 string name;
 while(cin>>name){
  int f[16][16];for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){cin>>f[i][j];f[j][i]=--f[i][j];}
  for(int m=1;m<(1<<15);m++)if(__builtin_popcount(m)==9){
   int v[10],p=0;v[9]=0;
   for(int i=0;i<15;i++)if(m>>i&1)v[p++]=i+1;
   int h=0,j=0;bool ok=true;
   base.fill(0);
   for(int i=0,e=0;i<10;i++)for(int b=0;b<i;b++,e++)base[f[v[i]][v[b]]]|=1ULL<<e;
   for(auto k:base){
    int t=__builtin_popcountll(k);
    if(t<2||__builtin_popcountll(k&((1ULL<<36)-1))>3){ok=false;break;}
    auto r=build(k);
    h+=r->h;j+=r->j;
   }
   if(ok&&h==wantedh&&j==wantedj)return 1;
  }
 }
 return 0;
}
int main(int argc,char**argv){
 init();
 int h=atoi(argv[1]),j=atoi(argv[2]);array<K,15> base;
 if(!load(h,j,base)){cerr<<"missing "<<h<<" "<<j<<endl;return 2;}
 int best=10000;
 for(int run=0;run<atoi(argv[3]);run++){
  auto k=base;
  array<int16_t,W> r;r.fill(h);
  for(K z:k)for(int p=0;p<W;p++)r[p]+=build(z)->r[p];
  auto eval=[](auto& a){
   int s=0;for(int p=0;p<W;p++)s+=max(0,10-a[p]);return s;
  };
  int val=eval(r);
  auto at=[](K m){
   int i=rnd()%__builtin_popcountll(m);
   while(i--)m&=(m-1);
   return m&-m;};
  int limit=atoi(argv[4]);
  for(int i=0;i<limit;i++){
   int x=rnd()%15,y=rnd()%15;if(x==y)continue;
   K a=at(k[x]),b=at(k[y]);
   if((a>>36)!=(K)0){if(!(b>>36))continue;}else if(b>>36)continue;
   if((bits(k[x]^a)&bits(b))||(bits(k[y]^b)&bits(a)))continue;
   K v=k[x]^a^b,w=k[y]^a^b;
   auto u=build(k[x]);auto t=build(k[y]);auto f=build(v);auto g=build(w);
   array<int16_t,W> m;
   for(int p=0;p<W;p++)m[p]=r[p]-u->r[p]-t->r[p]+f->r[p]+g->r[p];
   int score=eval(m);
   double T=max(.15,6-7.*i/limit);
   if(score<=val||log((rnd()+.5)/4294967296.)<(val-score)/T){
    r=m;val=score;k[x]=v;k[y]=w;
    if(val<best){
     best=val;
     if(val<=5){
      cout<<h<<" "<<j<<" "<<run<<" "<<i<<" "<<val;
      for(auto z:k)cout<<" "<<z;cout<<endl;
     }
     if(!val)return 0;
    }
   }
  }
  if(run%4==0)cerr<<h<<" "<<j<<" "<<run<<" "<<best<<endl;
 }
 cout<<"end "<<h<<" "<<j<<" "<<best<<endl;
}
