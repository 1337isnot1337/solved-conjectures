#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdint>
#include <vector>
#include <unordered_map>
#include <map>
using namespace std;
using U=uint64_t;
using V=vector<double>;
int lengths[21],base[40],cid[40],nb,n0;
int len[40],nxt[40];
int ctz(U x){return __builtin_ctzll(x);}
int layer[3]={2,8,32};
int maskid[2048];
vector<V> tables[3];
void load(){
 for(int k=0;k<3;k++){
  char name[32];sprintf(name,"sv%d.raw",k);
  FILE*f=fopen(name,"rb");assert(f);
  V x(layer[k]*layer[k]*(40-3*k));
  auto u=fread(x.data(),sizeof(double),x.size(),f);assert(u==x.size());fclose(f);
  tables[k].push_back(move(x));
 }
}
void init(vector<int> p){
 nb=p.size();int s=0;
 for(int j=0;j<nb;j++){
  int a=lengths[j]=p[j]*2;
  for(int i=0;i<a;i++){
   base[s+i]=s;cid[s+i]=j;len[s+i]=a;nxt[s+i]=s+(i+1)%a;
  }
  s+=a;
 }
 assert(s==40);
 fill(maskid,maskid+2048,-1);
 map<vector<int>,int> ids;
 for(int k=0;k<3;k++)tables[k].resize(1);
 for(int mask=0;mask<(1<<nb);mask+=2){
  vector<int> key;
  for(int j=0;j<nb;j++)if(mask>>j&1)key.push_back(lengths[j]);
  auto [it,fresh]=ids.emplace(key,ids.size());maskid[mask]=it->second;
  if(fresh&&mask){
   int prev=maskid[mask&(mask-1)];
   for(int k=0;k<3;k++){
    auto &q=tables[k][prev];int d=layer[k]*layer[k]*lengths[ctz(mask)];
    V b(q.size()>d?q.size()-d:0);
    for(int i=0;i<int(b.size());i++)b[i]=q[i]+q[i+d];
    tables[k].push_back(move(b));
   }
  }
 }
}
U canon(U x){
 // quotient rotations by two and colour-preserving reflections and equal components
 U rep=x&((U(1)<<lengths[0])-1),tmp[10];
 int m=0,s=lengths[0];
 for(int i=1;i<nb;i++){
  int l=lengths[i];
  U q=(x>>s)&((U(1)<<l)-1);s+=l;
  U y=q;
  if(q)for(int j=0;j<l;j++){
   U z=0;int a=j&~1;
   for(U v=q;v;v&=v-1){
    int r=ctz(v);int u=j%2?j+l-r:a+r;
    z|=U(1)<<(u%l);
   }
   y=min(y,z);
  }
  tmp[m++]=y;
  if(i+1==nb||lengths[i+1]!=l){
   sort(tmp,tmp+m);
   for(int k=0;k<m;k++)rep|=tmp[k]<<(s-(m-k)*l);
   m=0;
  }
 }
 return rep;
}
int endpoint[40];
template<int s> inline double kernel(U x,U y=0){
 constexpr int b=2*(1<<(2*s));int paths[8],k=0;
 int mask=(1<<nb)-1;
 U a=x|y|1;
 while(a){
  int i=ctz(a),j=i;
  int m=cid[i];mask^=1<<m;
  do{
   a&=a-1;
   int r=a?ctz(a):40;
   int v=(r<40 && cid[r]==m)?r:i;
   int t=v-j-1+(v==i?len[i]:0);
   int u1=!j?1:(x>>j&1)?2:8;
   int u2=!v?1:(x>>v&1)?2:8;
   paths[k++]=b*b*t+(j%2?u1:b*u1)+(v%2?b*u2:u2);
   j=v;
  }while(j!=i);
 }
 const double*Q=tables[s][maskid[mask]].data();
 if(s==0)return 2*Q[0];
 auto eight=[&](int v){
  int i=paths[0],j=paths[1],k=paths[2];
  auto four=[&](int r){return Q[r]+Q[r+i]+Q[r+j]+Q[r+i+j];};
  return four(v)+four(v+k);
 };
 if(s==1)return 2*eight(0);
 int i=paths[3],j=paths[4],l=paths[5];
 return 2*(eight(0)+eight(i)+eight(j)+eight(i+j)+eight(l)+eight(l+i)+eight(l+j)+eight(l+i+j));
}
constexpr int R=36,J=R*(R-1)/2,M=R*(R-1)*(R-2)/6;
struct Row {int a,b,c;};
Row triples[M],faces[M];
int edge(int a,int b){return a*(a-1)/2+b;}
int adj[J][R-2];
int eid[J][2];
void link(){
 int u=0,ps[J]={};
 for(int i=1;i<R;i++)for(int j=0;j<i;j++){
  int z=edge(i,j);eid[z][0]=i;eid[z][1]=j;
  for(int k=0;k<j;k++){
   int a=edge(i,k),b=edge(j,k);faces[u]={z,a,b};triples[u]={i,j,k};
   adj[z][ps[z]++]=u;adj[a][ps[a]++]=u;adj[b][ps[b]++]=u;u++;
  }
 }
 assert(u==M);
}
double price(double *u,int multiplicity){
 double total=0,mean[R]={},z[R]={};
 for(int j=0;j<J;j++){
  total+=u[j];mean[eid[j][0]]+=u[j];mean[eid[j][1]]+=u[j];
 }
 for(int i=0;i<R;i++)z[i]=(mean[i]-total/(R-1))/(R-2);
 double down[R]={};
 for(int j=0;j<J;j++){
  int a=eid[j][0],b=eid[j][1];double d=z[a]+z[b]-u[j];
  down[a]=max(down[a],d);down[b]=max(down[b],d);
 }
 for(int i=0;i<R;i++)z[i]-=.5*down[i];
 for(int i=0;i<R;i++){
  double l=1e50;
  for(int j=0;j<R;j++)if(i!=j)l=min(l,u[edge(max(i,j),min(i,j))]-z[j]);
  z[i]=l;
 }
 double bound=3*total;
 for(double q:z)bound-=9*q;
 return bound+2*(9-3*multiplicity)*(*max_element(z,z+R));
}
array<double,4> evaluate(U x){
 U n[R];int q=0;
 for(int j=1;j<40;j++)if(!(x>>j&1))n[q++]=U(1)<<j;
 assert(q==36);
 double f[M],p[J]={},d[R]={},sum=0;
 for(int i=0;i<M;i++){
  auto [a,b,c]=triples[i];auto [r,s,t]=faces[i];
  double z=f[i]=kernel<2>(x,n[a]|n[b]|n[c]);
  p[r]+=z;p[s]+=z;p[t]+=z;sum+=z;
 }
 double k=kernel<1>(x);assert(abs(k-sum/M)<1e-12);
 for(int j=0;j<J;j++){d[eid[j][0]]+=p[j];d[eid[j][1]]+=p[j];}
 for(double &v:d)v=(v-2*sum/(R-2))/(2*R-6);
 for(int j=0;j<J;j++)p[j]=(p[j]-d[eid[j][0]]-d[eid[j][1]])/(R-4);
 double change[J];fill(change,change+J,-1e6);
 for(int i=0;i<M;i++){
  auto [r,s,t]=faces[i];
  double z=f[i]-p[r]-p[s]-p[t];f[i]=z;
  change[r]=max(change[r],z);change[s]=max(change[s],z);change[t]=max(change[t],z);
 }
 for(int i=0;i<M;i++){
  auto [r,s,t]=faces[i];f[i]-=(change[r]+change[s]+change[t])/3;
 }
 for(int j=0;j<J;j++){
  double a=-1e6;
  for(int i:adj[j])a=max(a,f[i]);
  p[j]+=change[j]/3+a;
  for(int i:adj[j])f[i]-=a;
 }
 return {k,price(p,1),price(p,2),price(p,3)};
}
int main(){
 load();link();
 int r;
 while(scanf("%d",&r)==1){
  vector<int>P(r);
  for(int &v:P)if(scanf("%d",&v)!=1)return 2;
  init(P);
  printf("%d",r);for(int z:P)printf(" %d",z);
  printf(" %.14g\n",kernel<0>(0));
  map<U,array<double,4>> rows;
  for(int i=1;i<40;i++)for(int j=1;j<i;j++)for(int k=1;k<j;k++){
   U x=canon((U(1)<<i)|(U(1)<<j)|(U(1)<<k));
   if(!rows.count(x))rows[x]=evaluate(x);
  }
  printf("%zu\n",rows.size());
  for(auto [x,w]:rows)printf("%llu %.16g %.16g %.16g %.16g\n",x,w[0],w[1],w[2],w[3]);
  fflush(stdout);
  fprintf(stderr,"roots %d rows %zu\n",P[0],rows.size());
 }
}
