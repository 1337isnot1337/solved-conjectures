#include <cstdint>
#include <algorithm>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
uint64_t nx(uint64_t x) {return x&-x;}
int jt(uint64_t x){return __builtin_ctzll(x);}
int small(int n, vector<int> v,int &both) {
 auto full=(1ULL<<n)-1;
 vector<uint64_t> ms(n/2);
 for(int i=0;i<n;i+=2)ms[i/2]=(1ULL<<v[i])|(1ULL<<v[i+1]);
 int best=n;
 both=n;
 uint64_t z=0;
 for(uint64_t k=0;k<(1ULL<<(n/2));k++){
   if(k)z^=ms[jt(k)];
   uint64_t w=z;
   w^=w<<1;w^=w<<2;w^=w<<4;w^=w<<8;w^=w<<16;w^=w<<32;w&=full;
   auto bad=z&((z>>1)|((z&1)<<(n-1)));
   if((bad&w)&&(bad&~w))continue;
   bool ok=true;
   for(auto m:ms)if(!(m&z)&&(!(m&w)||!(m&~w))){ok=false;break;}
   if(!ok)continue;
   best=min(best,__builtin_popcountll(z));
   if(!bad)both=min(both,__builtin_popcountll(z));
 }
 return best;
}
int main(){
 mt19937 rng(983);
 for(int n=6;n<=30;n+=2){
  vector<int> a(n); for(int i=0;i<n;i++)a[i]=i;
  int good=0,all=0,tries=0,worst=0;
  for(;tries<3000;tries++){
    bool ok=false;
    while(!ok){
      shuffle(a.begin(),a.end(),rng);ok=true;
      for(int i=0;i<n;i+=2)if(abs(a[i]-a[i+1])==1||abs(a[i]-a[i+1])==n-1)ok=false;
    }
    int b=0;
    int r=small(n,a,b);
    if(r<n)good++;
    if(b<n)all++;
    worst=max(worst,r);
    if(r==n){
      cout<<"failure n="<<n<<" chords:";
      for(auto z:a)cout<<' '<<z;
      cout<<endl;
      break;
    }
  }
  cout<<n<<" good="<<good<<" both="<<all<<" maxchanges="<<worst<<endl;
 }
}
