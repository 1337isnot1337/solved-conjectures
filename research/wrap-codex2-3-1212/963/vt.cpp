#include <vector>
#include <cstdint>
#include <algorithm>
#include <iostream>
#include <array>
#include <cstdlib>
using namespace std;
using U=unsigned long long;
using A=__uint128_t;
int N,k,c,cut;
int best[42];U exa[42];
struct pat {U rows,piv;};vector<pat> pts;
int ar[14];
void gen(int idx,int x,U ms,A* sums){
 if(idx==k){
   int v=0,q=ar[(k+1)/2];for(int i=0;i<k;i++)v+=abs(ar[i]-q);
   if(v+c>2*q)return;
   U p=0;for(int j=0;j<k;j++){int y=ar[j];v=0;for(int i=0;i<k;i++)v+=abs(ar[i]-y);if(v+c<=2*y)p|=1ull<<y;}
   if(p)pts.push_back({ms,p});
   return;
 }
 for(int i=x;i<=N-k+idx;i++){
   A t[15]={1};bool ok=true;
   for(int j=1;j<=idx+1;j++){
     A u=sums[j-1]<<i;
     if(u&sums[j]){ok=false;break;}
     t[j]=u|sums[j];
   }
   if(ok){ar[idx]=i;gen(idx+1,i+1,ms|(1ull<<i),t);}
 }
}
vector<pat> work[42];
void solve(int j,int x,U h){
 auto& a=work[j];U r=0,g=0;
 for(auto z:a) g|=z.piv,r|=z.rows;
 if(__builtin_popcountll(g)<best[j])best[j]=__builtin_popcountll(g),exa[j]=h;
 if(j==cut||!g)return;
 r&=~0ull<<x;
 while(r){int i=63-__builtin_clzll(r);U b=1ull<<i;r^=b;
 auto &v=work[j+1];v.clear();
 for(auto z:a)if(!(z.rows&b))v.push_back(z);
 solve(j+1,i+1,h|b);
 }
}
int main(int argc, char**argv){
 N=atoi(argv[1]);k=atoi(argv[2]);c=atoi(argv[3]);cut=atoi(argv[4]);
 A s[15]={1};gen(0,0,0,s);
 fill(best,best+42,100);work[0]=move(pts);cout<<N<<" "<<k<<" "<<c<<" count "<<work[0].size()<<flush;solve(0,0,0);
 for(int i=0;i<=cut;i++)cout<<" "<<best[i]<<"("<<hex<<exa[i]<<dec<<")";cout<<endl;
}
