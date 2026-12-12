#define main census
#include "enum.cpp"
#undef main
#include <fstream>
#include <iostream>
#include <functional>
int main(){
 ifstream in("pat");int a,b;
 while(in>>a>>b){V v(a+b);for(auto&i:v)in>>i;idx(v,true);}
 vector<vector<V>> prod(5);
 prod[4].push_back({63});
 vector<int> out;
 for(int t=0;t<32768;t++)if(pc(t)==3){
  if(t<64){
   prod[0].push_back({t});
   if(t&1)prod[1].push_back({t,t^63});
  }
  if(!(t&63)){
   for(int w:out)if(!(t&w)){
    prod[2].push_back({t,w});int d=t^w^(32767^63);
    if(d>t)prod[3].push_back({w,t,d});
   }
   out.push_back(t);
  }
 }
 for(auto&z:prod)cerr<<z.size()<<' ';cerr<<endl;
 for(int h=0;h<=4;h++)for(int d=0;d<=2;d++)for(int u=0;u<=1;u++)for(int t=0;t<=1;t++)for(int m=0;m<=1;m++){
  if(h+2*d+2*u+3*t+m>4)continue;
  cout<<h<<' '<<d<<' '<<u<<' '<<t<<' '<<m;
  int p=0;int e[]={h,d,u,t,m};map<int,int> c;
  function<void(V,int)> loop=[&](V a,int j){
   while(j<5&&!e[j])j++;
   if(j==5){int k=idx(a,false);assert(k>=0);c[k]++;return;}
   e[j]--;
   for(const V&b:prod[j]){
    V w=a;for(int x:b)if(find(w.begin(),w.end(),x)==w.end())w.push_back(x);
    loop(w,j);
   }
   e[j]++;
  };
  loop({},0);
  for(auto [q,n]:c)cout<<' '<<q<<' '<<n;cout<<'\n';
 }
}
