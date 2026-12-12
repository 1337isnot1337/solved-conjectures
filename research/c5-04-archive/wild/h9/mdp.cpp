#include <cstdio>
#include <vector>
#include <array>
#include <map>
#include <algorithm>
#include <cstdint>
#include <cassert>
using namespace std;
using i64=long long;
using Row=array<i64,7>;
using T=map<int,Row>;
int n;
int kkey(int a,int b,int l){return (a<<12)+(b<<6)+l;}
int arr[48];
int opt(int len,int root,int i,int j,int&key,Row&out){
 int f=2*len;int r=0,s=0,t=0;
 for(int q=root;q<f;q++){
  int x=arr[q];r+=x<2;s+=!(x&1);t+=!x;
 }
 if(root&&(arr[1]!=i||arr[f-1]!=j))return 0;
 int e=0,g=0,a=0,b=0,c=0,d=0;
 unsigned long long x[32],y[32];
 unsigned long long m1=root?2:0,m2=root?1ULL<<(f-1):0;
 for(int q=root*2;q<f;q+=2)if(arr[q]==i&&arr[q+1]==i){
  auto h=3ULL<<q;++a;
  if(!(h&m2))x[e++]=h; 
 }
 for(int q=1;q<f-root;q+=2)if(arr[q]==j&&arr[(q+1)%f]==j){
  auto h=(1ULL<<q)|(1ULL<<((q+1)%f));++b;
  if(!(h&m1))y[g++]=h;
 }
 for(int q=0;q<e;q++)for(int p=0;p<g;p++)c+=!(x[q]&y[p]);
 if(root&&len==2&&i==j&&arr[2]==i)d=1;
 out={1,a,b,e,g,c,d};key=kkey(r,s,t);return 1;
}
T one(int len,int r,int i,int j){
 T R;
 for(int p=0;p<(1<<(2*len));++p){
  for(int q=0;q<2*len;q++){
   int a=p>>(q/2)&1;
   int b=p>>(len+((q+2*len-1)%(2*len))/2)&1;
   arr[q]=3-2*a-b;
  }
  int k;Row v;
  if(!opt(len,r,i,j,k,v))continue;
  auto&h=R[k];
  for(int l=0;l<7;++l)h[l]+=v[l];
 }
 return R;
}
T mul(const T&A,const T&B){
 T R;
 for(auto&[s,u]:A)for(auto&[t,v]:B){
  auto&w=R[s+t];w[0]+=u[0]*v[0];
  for(int i=1;i<=6;++i)w[i]+=u[0]*v[i]+u[i]*v[0];
  w[5]+=u[3]*v[4]+u[4]*v[3];
 }
 return R;
}
int main(int argc,char**argv){
 vector<int>lens;
 for(int i=1;i<argc;i++){int u=atoi(argv[i]);assert(u>=2&&u<12);lens.push_back(u);n+=2*u;}
 assert(n<=48);
 i64 total=0;
 for(int i=0;i<4;i++)for(int j=0;j<4;j++){
  T P=one(lens[0],1,i,j);
  for(int x=1;x<(int)lens.size();x++)P=mul(P,one(lens[x],0,i,j));
  for(auto&[k,r]:P){
   total+=r[0];
   int a=k>>12,b=k>>6&63,l=k&63;
   if(a%3||b%3||!a||!b)continue;
   printf("%d %d %d %d %d %lld %lld %lld %lld %lld\n",a,b,l,i,j,r[0],r[1],r[2],r[5],r[6]);
  }
 }
 assert(total==(1LL<<n));
}

