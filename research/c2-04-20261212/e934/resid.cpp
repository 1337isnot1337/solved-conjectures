#include <cstdio>
#include <set>
#include <array>
#include <vector>
#include <cstdint>
using namespace std;
int times2(int x){return ((x<<1)^((x&8)?19:0));}
int l[16],pw[15],color[256];
int main(){
 int x=1;
 for(int i=0;i<15;i++)l[x]=i,pw[i]=x,x=times2(x);
 for(int k: {1,14}){
  color[0]=-1;
  for(int i=1;i<256;i++){
   int x=i>>4,y=i&15;
   color[i]=!x?15:!y?16:(l[y]-k*l[x]+15*15)%15;
  }
  for(int h:{1,17}) {
   if(h==17&&k==1)continue;
   auto mask=[&](int v){
     int a=color[v],b=color[v^h];
     return a>=0&&b>=0&&a!=b&&a!=color[h]&&b!=color[h]?(1u<<a)|(1u<<b):0;
   };
   auto rep=[&](int x){return x<(x^h);};
   int n3=0,n5=0;
   long long count=0;
   for(int a=1;a<256;a++) if(rep(a)&&mask(a)){
    for(int b=a+1;b<256;b++) if(rep(b)&&mask(b)&&!(mask(a)&mask(b))&&mask(a^b)){
     n3++;
     unsigned m=mask(a)|mask(b);
     vector<pair<int,unsigned>> ok;
     for(int c=a+1;c<256;c++)if(rep(c)){
       unsigned t=mask(c)|mask(c^a)|mask(c^b);
       if(!(t&m)&&__builtin_popcount(t)==6)ok.emplace_back(c,t);
     }
     n5+=ok.size();
     for(auto [c,t]:ok) for(auto [d,u]:ok) if(d>c&&!(u&t)){
      // 18 distinct points force the 5 chosen bits to be independent.
      count++;
      if(count<4)printf("model %d %d %d %d %d %d\n",k,h,a,b,c,d);
     }
    }
   }
   printf("k=%d h=%d n3=%d n5=%d models=%lld\n",k,h,n3,n5,count);
  }
 }
}
