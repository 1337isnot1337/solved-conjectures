#include <array>
#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;
int N,F,T,a[15],p[48][15],good[6][6][6],C[6][6];
vector<pair<int,int>> tri[15]; long long total;
void gen(int n){
 if(n==N){
  for(int i=0;i<N;++i)cout<<char(48+a[i]);cout<<'\n';++total;return;
 }
 for(int x=0;x<6;x++){
  a[n]=x;bool cont=true;
  for(auto [i,j]:tri[n])if(!good[a[i]][a[j]][x]){cont=false;break;}
  if(!cont)continue;
  for(int f=0;f<F&&cont;++f)for(int h=0;h<6&&cont;++h)
   for(int j=0;j<=n&&p[f][j]<=n;++j){
    int y=C[h][a[p[f][j]]];if(y>a[j])break;
    if(y<a[j]){cont=false;break;}
   }
  if(cont)gen(n+1);
 }
}
int main(){
 cin>>N>>F>>T;
 for(int i=0;i<F;i++)for(int j=0;j<N;++j)cin>>p[i][j];
 for(int i=0;i<T;i++){int x,y,z;cin>>x>>y>>z;tri[z].emplace_back(x,y);}
 for(auto &m:good)for(auto&r:m)for(int&e:r)cin>>e;
 int t=0,q[3]={0,1,2};do{
  for(int i=0;i<6;i++)C[t][i]=q[i%3]+i/3*3;t++;
 }while(next_permutation(q,q+3));
 gen(0);cerr<<N<<" "<<total<<'\n';
}
