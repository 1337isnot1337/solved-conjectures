#include<cstdint>
#include<cstdio>
#include<vector>
#include<array>
#include<cassert>
using namespace std;
using L=long long;
using S=array<array<L,4>,4>;
constexpr int MAX=1<<16,A=MAX-2;
vector<int>T;
struct Form{
 int d[17][4]{};
 void populate(const int*u,int a,int b,int w){
  for(int t=w;t;t=(t-1)&w)if(__builtin_popcount(t)==3){
   int c[4]={u[t|1],u[a|t],u[b|t],u[w^t]};
   if(!c[0]&&!c[1]&&!c[2]&&!c[3])continue;
   for(int j=0;j<4;j++)if(c[j]){
    d[0][j]++;
    for(int z=t;z;z&=z-1)d[__builtin_ctz(z)][j]++;
   }
  }
 }
};
void add(S&dest,const Form& f,const Form& g){
 for(int x=0;x<4;x++)for(int y=0;y<4;y++){
  int s=-f.d[0][x]*g.d[0][y];
  for(int i=1;i<16;i++)s+=f.d[i][x]*g.d[i][y];dest[x][y]+=s;
 }
}
int c[2][MAX];
int main(){
 for(int t=2;t<MAX;t+=2)if(__builtin_popcount(t)==3)T.push_back(t);
 vector<vector<int>> cyc={{16},{4,12},{12,4},{6,10},{10,6},{8,8},{4,4,8},{8,4,4},{4,6,6},{6,4,6},{4,4,4,4}};
 for(auto p:cyc){
  int r=0;array<vector<int>,2> e;
  for(int j:p){
   for(int i=0;i<j;i++)e[i&1].push_back((1<<(i+r))|(1<<(r+(i+1)%j)));
   r+=j;
  }
  for(int i=0;i<2;i++){
   fill(c[i],c[i]+MAX,0);
   c[i][0]=1;
   for(int x:e[i])for(int t=MAX-1;t>=0;t--)if(c[i][t])c[i][x|t]=1;
  }
  S both{},diag{};int count=0;
  for(int a:T)for(int b:T)if(!(a&b)){
   int w=A^a^b;Form f,g;
   f.populate(c[0],a,b,w);g.populate(c[1],a,b,w);
   add(diag,f,f);add(both,f,g);count++;
  }
  assert(count==100100);
  for(int i=0;i<4;i++)for(int j=0;j<4;j++)
   printf("%lld ",15*diag[i][j]+105*(both[i][j]+both[j][i]));
  printf("\n");fflush(stdout);
 }
}
