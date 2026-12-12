#include<algorithm>
#include<array>
#include<cstdint>
#include<iostream>
#include<unordered_map>
#include<vector>
#include<map>
#include<random>
#include<ctime>
#include<cstdio>
#include<cassert>
#include<string>
using namespace std;
using S=uint64_t;
using L=uint32_t;
using Coord=array<int,21>;
using Perm=array<int,6>;
int cc(int k){return __builtin_popcount(k);}
double elapsed(){return double(clock())/CLOCKS_PER_SEC;}
struct Info {
 int n;
 Perm list;
};
struct Group {
 Coord c;
 Coord u;
 int distinct=0;
 int trip=0;
 vector<Perm> sym;
};
vector<Group> g;
int e[7][7],b[21],l[21],r[21];
unordered_map<S,Info> tab;
S name6(const Coord& c,const Perm& p){
 int v[21]={};S k=0;
 for(int i=0;i<15;++i){
  int j=c[e[p[l[i]]][p[r[i]]]];
  if(!v[j])v[j]=i+1;
  k=(k<<4)+v[j];
 }
 return k;
}
Perm id{0,1,2,3,4,5};
void make6(Coord& c,Coord& u,int i){
 if(i==15){
  S nm=name6(c,id);
  if(tab.contains(nm))return;
  Perm p=id;int q=g.size();
  Group h;h.c=c;h.u=u;
  for(auto z:u)if(z){h.distinct++;h.trip+=cc(z)==6;}
  do{
   S f=name6(c,p);
   tab.emplace(f,Info{q,p});
   if(f==nm)h.sym.push_back(p);
  }while(next_permutation(p.begin()+1,p.end()));
  g.push_back(h);return;
 }
 for(int j=i;j>=0;j--)if((j==i||u[j])&&!(b[i]&u[j])){
   u[j]|=b[i];c[i]=j;
   make6(c,u,i+1);
   u[j]^=b[i];
 }
}
void init(){
 int n=0;
 for(int j=1;j<=6;++j)for(int i=0;i<j;++i){
  e[i][j]=e[j][i]=n;
  b[n]=(1<<i)+(1<<j);l[n]=i;r[n]=j;n++;
 }
 Coord c{},u{};
 tab.reserve(300000);
 make6(c,u,0);
 vector<int> o(g.size());for(int i=0;i<(int)o.size();i++)o[i]=i;
 sort(o.begin(),o.end(),[&](int i,int j){return array{-g[i].distinct,g[i].trip,i}<array{-g[j].distinct,g[j].trip,j};});
 vector<Group> v;vector<int> gi(g.size());
 for(int i:o){gi[i]=v.size();v.push_back(g[i]);}
 g=move(v);
 for(auto&[k,d]:tab)d.n=gi[d.n];
 cerr<<"groups "<<g.size()<<" tab "<<tab.size()<<" "<<elapsed()<<endl;
}
int pubtest(const Coord& u){
 int h=0,d=0,w=0,j=0;
 int ci[6],cj[8],bad=0;
 for(int p=0;p<21;p++){
  int v=u[p];
  int k=cc(v);
  if(k==6)return -1;
  if(k!=4)continue;
  if(v&1){
   ci[h++]=b[p]&1?b[p]^v:b[p];
   int t=v^1;
   if(!(t&2))t^=126;
   bad|=1<<(t>>2);
  }
  else cj[d++]=v;
 }
 int gain=90,positive=0,ww=0;
 for(int m=2;m<128;m+=4)if(cc(m)==3&&!(bad>>(m>>2)&1)){
  int j=0,w=0;
  for(int i=0;i<d;i++)j+=cc(m&cj[i])==2;
  for(int i=0;i<h;i++)w+=cc(m&ci[i])==1;
  int s=h+3*j;
  if(s<=3||(s==4&&(h+d>6||w>=2))||(h==2&&j==1)||(h==0&&j==2)||(h==5&&j==0&&h+d>=9))positive=1;
  if(s==4&&w==1)ww++;
  gain=min(s,gain);
 }
 return gain+16*(positive||ww>=2)+32*h+256*d;
}
int canstar(const Coord& c,int v,const Perm& to, int ix){
 int val[21];fill_n(val,21,15);
 auto &q=g[ix];
 for(int i=0;i<15;i++)
  val[c[e[to[l[i]]][to[r[i]]]]]=q.c[i];
 int f[6];
 for(int j=0;j<6;++j)f[j]=val[c[e[to[j]][v]]];
 int best=1<<24;
 for(auto& p:q.sym){
   int x=0;
   for(int j=5;j>=0;--j){
     int a=f[p[j]];
     if(a!=15){
      int j1=find(p.begin(),p.end(),l[a])-p.begin();
      int j2=find(p.begin(),p.end(),r[a])-p.begin();
      a=q.c[e[j1][j2]];
     }
     x=(x<<4)+a;
   }
   best=min(best,x);
 }
 return best;
}
FILE* out;
long long all=0,visited=0;
long long totals[22]={},ok[22]={};
struct Rec {
 uint16_t id[6];
 uint32_t a[6];
 int16_t win;
 int16_t n;
};
void record(Coord& c,Coord& u,int n,int key,int distinct){
 visited++;
 auto &q=g[n];
 int k0=canstar(c,6,id,n);
 if(k0!=key)return;
 Rec rec{};
 rec.id[0]=n;rec.a[0]=key;
 int rep=1;
 for(int v=1;v<6;v++){
  int d=distinct;
  for(int j=0;j<7;j++)if(j!=v)d-=cc(u[c[e[j][v]]])==2;
  if(d>q.distinct)return;
 }
 for(int v=1;v<6;v++){
  Perm order=id;order[v]=6;
  auto it=tab.find(name6(c,order));
  assert(it!=tab.end());
  auto& z=it->second;
  if(z.n<n)return;
  Perm to;
  for(int j=0;j<6;++j)to[z.list[j]]=order[j];
  int code=canstar(c,v,to,z.n);
  if(z.n==n&&code<key)return;
  rec.id[v]=z.n;rec.a[v]=code;
  if(z.n==n&&code==key)rep++;
 }
 rec.win=pubtest(u);
 rec.n=distinct;
 all++;
 totals[q.distinct]++;
 if(rec.win>=0&&(rec.win&16))ok[q.distinct]++;
 fwrite(&rec,sizeof(Rec),1,out);
}
void gen(Coord& c, Coord& u,int n,int i,int key,int distinct){
 if(i==6){record(c,u,n,key,distinct);return;}
 int f=1+(i>0);
 for(int j=0;j<15;++j)if(u[j]&&!(u[j]&b[i+15])){
  int p=i+15;u[j]|=b[p];c[p]=j;
  gen(c,u,n,i+1,key+(j<<(4*i)),distinct);
  u[j]^=b[p];
 }
 if(distinct<15){
  int p=i+15;u[p]=b[p];c[p]=p;
  gen(c,u,n,i+1,key+(15<<(4*i)),distinct+1);
  u[p]=0;
 }
}
#ifndef NO7GEN
int main(int argc,char**argv){
 init();
 FILE* t=fopen("group6","w");
 for(auto&h:g){
  fprintf(t,"%d %d %zu",h.distinct,h.trip,h.sym.size());
  for(int i=0;i<15;i++)fprintf(t," %d",h.c[i]);
  fprintf(t,"\n");
 }
 fclose(t);
 out=fopen("orbit7","wb");
 int prev=16;
 for(int n=0;n<(int)g.size();n++){
  auto&q=g[n];
  if(prev!=q.distinct){
   if(prev!=16)cerr<<prev<<" cnt "<<totals[prev]<<" ok "<<ok[prev]<<" all "<<all<<" visited "<<visited<<" "<<elapsed()<<endl;
   prev=q.distinct;
   if(argc>1&&prev<atoi(argv[1]))break;
  }
  auto c=q.c,u=q.u;gen(c,u,n,0,0,q.distinct);
 }
 fclose(out);
 cerr<<"all "<<all<<" visits "<<visited<<" "<<elapsed()<<endl;
}
#endif
