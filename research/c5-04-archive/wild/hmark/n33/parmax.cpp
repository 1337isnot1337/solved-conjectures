#include <bits/stdc++.h>
using namespace std;
int bp(int x){return __builtin_popcount((unsigned)x);}
using Bits=__uint128_t;
using arr=vector<int>;
vector<int> stars[10]; int id[1024];
int adj(int z,int w,int v,int a,int b,int c){
 // For E homogeneous pair outside z,w,v, forbid B^z(w+E)=1 but both neighbors zero
 for(int i=0;i<10;i++)if(i!=z&&i!=w&&i!=v)for(int j=0;j<i;j++)if(j!=z&&j!=w&&j!=v){
  int R=(1<<i)|(1<<j);
  int A=bp(R&a)%2,B=bp(R&b)%2,C=bp(R&c)%2;
  int h[]={A^(a>>w&1),B^(b>>z&1),C^(c>>z&1),A^(a>>v&1),B^(b>>v&1),C^(c>>w&1)};
  for(int k=0;k<6;k++)if(!h[k]&&h[(k+1)%6]&&h[(k+5)%6])return 0;
 }
 return 1;
}
string shape(int a,int b,int c){
 vector<string> L;
 for(auto v:vector<array<int,3>>{{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}}){
  int u[]={a,b,c};string s;
  for(int j=0;j<10;j++){
   int t=j<3?v[j]:j,d=0;
   for(int k:v)d=2*d+(u[k]>>t&1);
   s+=char('0'+d);
  }
  sort(s.begin()+3,s.end());
  L.push_back(s);
 }
 return *min_element(L.begin(),L.end());
}
map<string,array<int,3>> seedmap;
int S[10],nsol[11],ma[11],mi[11];
set<string> top[11];
int dista[11][11];
void dfs(int h){
 nsol[h]++;
 for(int i=0;i<h;i++)for(int j=i+1;j<h;j++)dista[h][bp(S[i]^S[j])]++;
 if(h>=5){
  int maxh=0,minh=0;
  for(int a=0;a<1024;a++)if(bp(a)==3){
   int ok=1,must=0;
   for(int i=0;i<h;i++)if(!(a>>i&1)){
    if(bp(S[i]&a)%2)ok=0;
    else for(int j=0;j<h;j++)if((a>>j&1)&&bp(S[j]&(a|(1<<i)))%2)must=1;
   }
   assert(ok>=must);
   maxh+=ok;minh+=must;
  }
  ma[h]=max(ma[h],maxh);mi[h]=min(mi[h],minh);
  if(h>=6){string s;for(int i=0;i<h;i++)s+=to_string(S[i])+".";if(top[h].size()<4)top[h].insert(s);}
 }
 if(h==10)return;
 set<int> masks;
 for(int next=h;next<10;next++){
  int cols=0;
  for(int i=0;i<h;i++)cols=cols*2+(S[i]>>next&1);
  if(!masks.insert(cols).second)continue;
  auto swp=[&](){for(int i=0;i<h;i++)if(((S[i]>>h)^(S[i]>>next))&1)S[i]^=(1<<next)|(1<<h);};
  swp();
 for(int z:stars[h]){
  S[h]=z;
  bool ok=true;
  for(int i=0;i<h&&ok;i++)for(int j=i+1;j<h;j++)if(!adj(i,j,h,S[i],S[j],S[h])){ok=false;break;}
  if(ok)dfs(h+1);
 }
 swp();
 }
}
int main(){
 for(int j=0;j<10;j++)for(int b=0;b<1024;b++)if(bp(b)==4&&!(b>>j&1))stars[j].push_back(b);
 for(int a:stars[0])for(int b:stars[1])for(int c:stars[2])if(adj(0,1,2,a,b,c))seedmap[shape(a,b,c)]={a,b,c};
 fill(mi,mi+11,999);
 for(auto [name,t]:seedmap){
  copy(t.begin(),t.end(),S);
  // All labelings of positions 3..9 are considered, despite the initial canonicalization.
  dfs(3);
 }
 for(int h=3;h<=10;h++){
  cout<<h<<" "<<nsol[h]<<" max "<<ma[h]<<" min "<<mi[h]<<" diffs ";for(int i=0;i<=8;i+=2)cout<<dista[h][i]<<" ";cout<<endl;
  for(auto&v:top[h])cout<<v<<endl;
 }
}

