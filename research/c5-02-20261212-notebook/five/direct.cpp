#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <array>
#include <numeric>
#include <algorithm>

using namespace std;
using Tuple=array<int,5>;
using Word=uint64_t;
using Masks=array<vector<Word>,4>;
constexpr int T=6144;
constexpr int J=T/64;
array<Masks,10> b;
array<Word,J> single;
Tuple v;
long long counts[10];
void prepare(int level){
 int D=1<<level;
 for(int i=0;i<4;i++){
  vector<Word>& grid=b[level][i];
  if(!grid.empty())continue;
  grid.resize(J*D);
  for(int j=0;j<D;j++)for(int t=0;t<T;t++){
   int r=(2*D*v[i+1]*t+(2*j+1)*T)%(2*D*T);
   if(min(r,2*D*T-r)*3>T*(D+3))grid[j*J+(t>>6)]|=Word{1}<<(t%64);
  }
 }
}
bool box(array<int,4> a,int l){
 if(l==10)return false;
 prepare(l);counts[l]++;
 auto &m=b[l];
 for(int j=0;j<J;j++)if(single[j]&m[0][J*a[0]+j]&m[1][J*a[1]+j]&m[2][J*a[2]+j]&m[3][J*a[3]+j])return true;
 for(int k=0;k<16;k++){
  array<int,4> y{};
  for(int i=0;i<4;i++)y[i]=2*a[i]+((k>>i)&1);
  if(!box(y,l+1))return false;
 }
 return true;
}
bool certify(){
 for(int t=0;t<T;t++){
  int k=(t*v[0])%T;
  if(6*min(k,T-k)>T)single[t/64]|=Word{1}<<(t%64);
 }
 if(!box({},0))return false;
 return true;
}
int main(){
 int n=0,f=0;
 while(cin>>v[0]>>v[1]>>v[2]>>v[3]>>v[4]){
  n++;for(auto& row:b)for(auto& mask:row)mask.clear();single.fill(0);
  if(!certify()){for(int x:v)cout<<x<<' ';cout<<"fail\n";f++;}
 }
 cout<<n<<" tuples "<<f<<" failures cells by level";for(auto n:counts)cout<<' '<<n;cout<<'\n';
 return f!=0;
}
