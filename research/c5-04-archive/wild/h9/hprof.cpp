#include <algorithm>
#include <array>
#include <cstdio>
#include <set>
#include <vector>
#include <cstdint>
#include <cstdlib>
using namespace std;
struct edge{int a,b,c;};
vector<edge> es;
int deg[10], pairct[10][10],nt=8,mx=6;
using Row=vector<uint16_t>;
set<Row> keys[10][10];
void rec(int l,int n,int k){
 if(k){
  Row x;
  for(int i=1;i<n;i++)for(int j=0;j<i;j++){
   int e=pairct[j][i],a=deg[i],b=deg[j];
   if(a>b)swap(a,b);
   x.push_back(100*a+10*b+e);
  }
  sort(x.begin(),x.end());
  if(keys[n][k].insert(x).second){
   printf("%d %d",n,k);
   for(int a:x)printf(" %d",a);
   printf("\n");
  }
 }
 if(k==mx)return;
 for(int i=l;i<(int)es.size();i++){
  auto [a,b,c]=es[i];
  if(a>n || b>n+1 || c>n+2)continue;
  if(pairct[a][b]>=3||pairct[a][c]>=3||pairct[b][c]>=3)continue;
  deg[a]++;deg[b]++;deg[c]++;pairct[a][b]++;pairct[a][c]++;pairct[b][c]++;
  rec(i+1,max(n,c+1),k+1);
  deg[a]--;deg[b]--;deg[c]--;pairct[a][b]--;pairct[a][c]--;pairct[b][c]--;
 }
}
int main(int argc,char**argv){
 if(argc>1)mx=atoi(argv[1]);
 for(int a=0;a<nt;a++)for(int b=a+1;b<nt;b++)for(int c=b+1;c<nt;c++)es.push_back({a,b,c});
 rec(0,0,0);
 for(int i=3;i<=nt;i++){
  printf("0 %d",i);
  for(int k=1;k<=mx;k++)printf(" %zu",keys[i][k].size());
  puts("");
 }
}

