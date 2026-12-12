#include <bits/stdc++.h>
using namespace std;
using u64=uint64_t;
struct Range {int lo=INT_MAX,hi=-1;void keep(int k){lo=min(lo,k);hi=max(hi,k);}};
static Range tab[8][36][71][106];
int combi[35],ix[128],pairset[6][6];
u64 adj[35][3],mis[35][7],ct[7];
int main(){
 int id=0;
 for(int j=0;j<128;j++)if(__builtin_popcount(j)==3){combi[id]=j;ix[j]=id++;}
 assert(id==35);
 for(int i=0;i<35;i++)for(int j=0;j<35;j++)if(i!=j){
   int r=__builtin_popcount(combi[i]&combi[j]);
   adj[i][r]|=1ULL<<j;
   if(!r)mis[i][__builtin_ctz(127^combi[i]^combi[j])]|=1ULL<<j;
 }
 for(int j=0;j<35;j++)for(int v=0;v<7;v++)if(combi[j]>>v&1)ct[v]|=1ULL<<j;
 int mask;int count=0;
 while(cin>>mask){
  count++;
  u64 B=(u64)mask<<20;
  int D=0,H=0,b=__builtin_popcount(mask);
  for(int i=20;i<35;i++)if(B>>i&1)H+=__builtin_popcountll(B&adj[i][2]);
  H/=2;
  int uncov=10;
  for(int t=0;t<1<<20;t++){
   if(t){
    int i=__builtin_ctz(t),s=(B>>i&1)?-1:1;
    b+=s;
    D+=s*__builtin_popcountll(B&adj[i][0]);
    H+=s*__builtin_popcountll(B&adj[i][2]);
    if(!(B&mis[i][6]))uncov-=s;
    B^=1ULL<<i;
   }
   tab[0][b][D][0].keep(H);
   if(uncov)continue;
   int g[6],z=0;
   for(int v=0;v<6;v++){
    u64 R=~B&ct[6]&~ct[v];bool good=true;
    while(R){int i=__builtin_ctzll(R);if(!(B&mis[i][v])){good=false;break;}R&=R-1;}
    if(good)g[z++]=__builtin_popcountll(B&ct[v]);
   }
   sort(g,g+z);
   int l=__builtin_popcount(mask),r=l;
   tab[1][b][D][l].keep(H);
   for(int k=0;k<z;k++){l+=g[k];r+=g[z-1-k];tab[k+2][b][D][l].keep(H);tab[k+2][b][D][r].keep(H);}
  }
 }
 assert(count==156);
 for(int q=0;q<=7;q++)for(int b=0;b<=35;b++)for(int d=0;d<=70;d++)for(int g=0;g<=105;g++){
  auto &w=tab[q][b][d][g];
  if(w.hi!=-1)cout<<q<<" "<<b<<" "<<d<<" "<<g<<" "<<w.lo<<" "<<w.hi<<"\n";
 }
}
