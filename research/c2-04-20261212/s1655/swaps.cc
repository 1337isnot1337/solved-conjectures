#include <cstdio>
#include <array>
#include <algorithm>
#include <vector>
#include <numeric>
using namespace std;
const int n=9;
const int E[n][2]={{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}};
int id[5][5];
int typ[n],mate[2*n],total,bad,sw, direct,swaponly;
int g[11],lo[5];
bool test(int k,bool swaps){
 if(k==n){
  if(!swaps) return true;
  int L=accumulate(lo,lo+5,0);
  for(int a=0;a<5;a++)for(int b=0;b<a;b++){
   int z=g[id[a][b]];
   if(z>lo[a]+lo[b]||z<lo[a]+lo[b]-L)return false;
  }return true;
 }
 int j=typ[k], u=E[j][0],v=E[j][1];
 auto mod=[&](int a,int b,int d){if(a==b) lo[a]+=d;else g[id[a][b]]-=d;};
 for(int b=0;b<2;b++){
  int i=mate[2*k],l=mate[2*k+1];
  int a0=E[typ[i/2]][(i&1)^((sw>>(i/2))&1)];
  int a1=E[typ[l/2]][(l&1)^((sw>>(l/2))&1)];
  if(i/2==k){a0=v;}
  if(i<2*k)mod(a0,u,1);
  if(l<2*k+2)mod(l/2==k?u:a1,v,1);
  sw=(sw&~(1<<k))|(b<<k);
  if((swaps||all_of(g,g+10,[](int a){return a>=0;}))&&test(k+1,swaps))return true;
  if(i<2*k)mod(a0,u,-1);
  if(l<2*k+2)mod(l/2==k?u:a1,v,-1);
  swap(u,v);
 }
 return false;
}
void show(){
 array<bool,n> seen={};
 for(int i=0;i<n;i++)if(!seen[i]){
  int x=i*2; printf("(");
  while(!seen[x/2]){seen[x/2]=1;printf("%d",typ[x/2]);x=mate[x^1];}
  printf(")");
 }puts("");
}
void check(){
 for(int v=0;v<n;v++) if(mate[2*v]==2*v+1) return; total++;fill(g,g+11,0); fill(lo,lo+5,0);
 for(int v:typ)g[v]++;
 sw=0;
 if(test(0,false))direct++;
 else if(test(0,true)){if(swaponly++<18)show();}
 else {if(bad++<20)show();}
}
void rec(int start,int last,int left){
 if(left==0){mate[2*last+1]=2*start;mate[2*start]=2*last+1;check();return;}
 if(last>=0){
  mate[2*last+1]=2*start;mate[2*start]=2*last+1;
  int i=__builtin_ctz(left);rec(i,i,left^(1<<i));
 }
 if(last<0){rec(0,0,left^1);return;}
 for(int mask=left;mask;mask&=mask-1){
  int i=__builtin_ctz(mask);mate[2*last+1]=2*i;mate[2*i]=2*last+1;rec(start,i,left^(1<<i));
 }
}
int main(){
 for(int i=0;i<n;i++){typ[i]=i;id[E[i][0]][E[i][1]]=id[E[i][1]][E[i][0]]=i;}
 id[0][1]=id[1][0]=9;
 rec(-1,-1,(1<<n)-1);
 printf("total %d direct %d swaps %d fail %d\n",total,direct,swaponly,bad);
}
