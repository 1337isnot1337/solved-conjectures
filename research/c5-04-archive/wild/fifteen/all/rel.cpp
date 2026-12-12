#define main census
#include "enum.cpp"
#undef main
#include <fstream>
#include <set>
#include <iostream>
using namespace std;
int main(){
 ifstream ip("pat");int a,b;while(ip>>a>>b){V v(a+b);for(int&u:v)ip>>u;idx(v,true);}
 for(int i=0;i<=ALL;i++){if(pc(i)==3) sets[0].push_back(i); if(pc(i)==6)sets[1].push_back(i);}
 ifstream ie("ext");int id,t;
 vector<V> ext[2];
 while(ie>>id>>t){
  assert((int)ext[t].size()==id);
  V v(sets[t].size());for(auto&z:v)ie>>z;
  ext[t].push_back(move(v));
 }
 for(int i=0;i<(int)ext[0].size();i++){
  auto v=nod[i];A z(v);
  if(z.b>4)continue;
  int code[N]={};
  for(int j=0;j<N;j++)for(int p:v)code[j]=2*code[j]+(p>>j&1);
  for(int k=2;k<=3;k++){
   if(k==3&&z.b==4)continue;
   set<V> done;
   for(int mask=0;mask<=ALL;mask++){
    if(pc(mask)!=k)continue;
    V r;for(int j=0;j<N;j++)if(mask>>j&1)r.push_back(code[j]);sort(r.begin(),r.end());if(!done.insert(r).second)continue;
    for(int t=k-2;t<2;t++){
     if(z.b+t>4)continue;
     map<int,int> row;
     for(int q=0;q<(int)sets[t].size();q++)if((sets[t][q]&mask)==mask)row[ext[t][i][q]]++;
     if(k==3)row[ext[0][i][lower_bound(sets[0].begin(),sets[0].end(),mask)-sets[0].begin()]]+=4;
     row[i]-=(k==3?24:t==0?3:75);
     cout<<k<<' '<<t<<' '<<i<<' '<<mask;
     for(auto [j,c]:row)if(c)cout<<' '<<j<<' '<<c;
     cout<<'\n';
    }
   }
  }
 }
}

