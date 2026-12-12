#define main generatepatterns
#include "enum.cpp"
#undef main
#include <unordered_map>
#include <fstream>
#include <string>
#include <iostream>
using Int=long long;
using Poly=unordered_map<U,Int>;
U cell(int i,int j){return U(1)<<((i*4+j)*4);}
int count(U q,int i,int j){return (q>>((i*4+j)*4))&15;}
Poly basepoly(int h[5]){
 Poly p={{0,1}};
 for(int sz=1;sz<=4;sz++){
  for(int z=h[sz];z<h[sz-1];z++){
   Poly q; V v;for(int i=0;i<sz;i++)v.push_back(i);
   do{
    U m=0;int sign=1;
    for(int i=0;i<sz;i++){
     m+=cell(i,v[i]);
     for(int j=0;j<i;j++)if(v[j]>v[i])sign=-sign;
    }
    for(auto [k,c]:p)if(c)q[k+m]+=sign*c;
   }while(next_permutation(v.begin(),v.end()));
   p=move(q);
  }
 }
 return p;
}
struct Tab{
 int a,b,c,r[4][4]={};
 void read(){
  cin>>a>>b>>c;
  for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)cin>>r[i][j];
 }
};
Poly trans(const Poly& x,const Tab& t,bool col){
 Poly p=x;
 for(int i=2;i>=0;i--)for(int j=i+1;j<4;j++)if(t.r[i][j]){
  for(int l=1;l<=t.r[i][j];l++){
   Poly q;
   for(auto [k,c]:p)if(c)for(int b=0;b<4;b++){
    int s=col?count(k,b,i):count(k,i,b);if(!s)continue;
    U m=col?cell(b,j)-cell(b,i):cell(j,b)-cell(i,b);
    q[k+m]+=c*s;
   }
   if(l>1)for(auto& [k,c]:q)c/=l;
   p=move(q);
  }
 }
 return p;
}
unordered_map<U,int> known,cache[16];
int get(U key,Tab t1,Tab t2){
 int code=(t1.a==4)+2*(t1.b==4)+4*(t2.a==4)+8*(t2.b==4);
 auto& known=cache[code];
 if(auto it=known.find(key);it!=known.end())return it->second;
 int z[4]={},i=0;
 for(int a=0;a<4;a++)for(int b=0;b<4;b++){
  int l=count(key,a,b);int m=((1<<l)-1)<<i;i+=l;
  for(int j=0;j<2;j++){
   if(a>>j&1)z[j]|=m;
   if(b>>j&1)z[j+2]|=m;
  }
 }
 V u;
 for(int l=0;l<4;l++)if(z[l]){ int v=z[l]+(code>>l&1)*4096;
  if(find(u.begin(),u.end(),v^4096)!=u.end()){known[key]=-1;return -1;}
  if(pc(v)==6 && !(v&1))v^=ALL;
  if(find(u.begin(),u.end(),v)==u.end())u.push_back(v);
 }
 int ans=idx(u,false);assert(ans>=0);known[key]=ans;return ans;
}
int main(){
 ifstream in("pat");int a,b;while(in>>a>>b){V v(a+b);for(int&u:v)in>>u;idx(v,true);}
 int h[5]={},l,n=0;
 while(cin>>h[0]>>h[1]>>h[2]>>h[3]>>l){
  vector<Tab> tabs(l);for(auto &t:tabs)t.read();
  Poly base=basepoly(h);
  cerr<<"block "<<++n<<" size "<<l<<" known "<<known.size()<<endl;
  cout<<l<<'\n';
  for(int i=0;i<l;i++){
   auto x=trans(base,tabs[i],false);
   for(int j=0;j<=i;++j){
    auto p=trans(x,tabs[j],true);
    map<int,Int> val;
    for(auto [k,c]:p)if(c)val[get(k,tabs[i],tabs[j])]+=c;
    for(auto [ind,c]:val)if(c&&ind>=0)cout<<ind<<" "<<c<<" ";
    cout<<'\n';
   }
  }
 }
}
