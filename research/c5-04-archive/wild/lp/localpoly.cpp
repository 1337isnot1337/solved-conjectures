#define main generatepatterns
#include "enum.cpp"
#undef main
#include <fstream>
#include <iostream>
int main(){
 ifstream in("pat");int a,b;while(in>>a>>b){V v(a+b);for(int&u:v)in>>u;idx(v,true);}
 vector<V> pairs;
 for(int t=1;t<64;t+=2)if(pc(t)==3)pairs.push_back({t,63^t});
 for(int i=0;i<10;i++)pairs.push_back({pairs[i][0]<<6,pairs[i][1]<<6});
 V v,key(4);map<V,map<int,int>> out;
 auto run=[&](auto& rec,int l)->void {
  for(int u=0;u<2;u++){
   if(v.size()+u>4)continue;
   key.push_back(u);if(u)v.push_back(63);
   int j=idx(v,false);assert(j>=0);
   out[key][j]++;
   if(u)v.pop_back();key.pop_back();
  }
  if(v.size()==4)return;
  for(int h=l;h<20;h++){
   int k=h/10*2;
   key[k]++;
   for(int e:pairs[h]){v.push_back(e);rec(rec,h+1);v.pop_back();}
   key[k]--;
   if(v.size()<3){
    key[k+1]++;
    v.push_back(pairs[h][0]);v.push_back(pairs[h][1]);rec(rec,h+1);
    v.pop_back();v.pop_back();key[k+1]--;
   }
  }
 };
 run(run,0);
 for(auto& [r,p]:out){
  for(int x:r)cout<<x<<" ";
  for(auto [i,c]:p)cout<<i<<" "<<c<<" ";
  cout<<"\n";
 }
}
