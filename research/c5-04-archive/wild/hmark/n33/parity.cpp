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
int main(){
 for(int j=0;j<10;j++)for(int b=0;b<1024;b++)if(bp(b)==4&&!(b>>j&1))stars[j].push_back(b);
 map<string,int> Q;map<array<int,3>,int> val;
 for(int a:stars[0])for(int b:stars[1])for(int c:stars[2])if(adj(0,1,2,a,b,c)){
  val[{a>>1&1,b&1,bp(a&b)}]++;
  Q[shape(a,b,c)]++;
 }
 cout<<"shapes "<<Q.size()<<endl;
 for(auto [v,n]:val){auto [i,j,l]=v;cout<<i<<j<<l<<" "<<n<<endl;}
 for(auto [s,h]:Q)cout<<s<<" "<<h<<endl;
}

