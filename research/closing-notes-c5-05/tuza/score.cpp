#include <cstdio>
#include <algorithm>
#include <cassert>
#include <array>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
int a[9],f[24][9],key[13][6],len[13],N;
int val[13][8000],lo=100000000,hi;
bool ok(int x,int y,int z){
 if(x==y||y==z||x==z)return true;
 auto i=x%3,j=y%3,k=z%3;
 if(i!=j&&j!=k&&i!=k)return (x/3+y/3+z/3)%2==0;
 if(i==j)return z<3;
 if(j==k)return x<3;
 return y<3;
}
void score(){
 int s=0;
 for(auto &t:f)for(int i=0;i<13;i++){
  int q=0;for(int j=0;j<len[i];j++)q=6*q+a[t[key[i][j]]];
  s+=val[i][q];
 }
 assert(s>0);lo=min(lo,s);hi=max(hi,s);N++;
}
int main(){
 for(int i=0;i<13;i++){
  string x;cin>>x;len[i]=x.size();
  int n=1;for(int j=0;j<len[i];j++)key[i][j]=x[j]-'0',n*=6;
  for(int j=0;j<n;++j)cin>>val[i][j];assert(cin);
 }
 int p[3]={0,1,2},k=0;
 do{
  for(int b=0;b<4;b++){
   auto &t=f[k++];
   for(int i=0;i<3;i++)t[i]=p[i];
   for(int i=0;i<3;i++){
    int j=(i+1)%3;
    int slot=3+2*((3-p[i]-p[j]+1)%3);
    int u=((b>>i)^(b>>j))&1;
    t[3+2*i]=slot+u;t[4+2*i]=slot+1-u;
   }
  }
 }while(next_permutation(p,p+3));
 for(int code=0;code<10077696;code++){
  int q=code;
  for(int &x:a)x=q%6,q/=6;
  bool good=true;
  for(int i=0;i<3;i++)for(int j=0;j<2;j++)good&=ok(a[i],a[(i+1)%3],a[3+2*i+j]);
  if(!good)continue;
  for(int i=0;i<2;i++)for(int j=0;j<2;j++)good&=ok(a[3+i],a[5+j],a[7+(1^i^j)]);
  if(good)score();
 }
 cout<<N<<" raw; bounds "<<lo<<" "<<hi<<"\n";
}
