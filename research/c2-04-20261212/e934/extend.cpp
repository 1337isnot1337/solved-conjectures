#include <cstdio>
#include <bitset>
#include <map>
#include <algorithm>
#include <set>
#include <array>
#include <vector>
#include <cstdint>
using namespace std;
int times2(int x){return ((x<<1)^((x&8)?19:0));}
int l[16],pw[15],color[256];

using bb=bitset<256>;
struct Sol{bb im;array<bb,8> p;int x,y,z;};
int phi[8][256];
vector<Sol> findsub(int h,int a,int c){
 int k[8]={0,h,a,h^a,c,c^h,c^a,c^h^a};
 bb bz,all[8][32];
 vector<int> v;
 for(int i=0;i<256;i++) if(!bz[i]){
    int j=v.size();v.push_back(i);
    for(int t:k){
        bz.set(i^t);for(int p=1;p<8;p++)all[p][j].set(phi[p][i^t]);
    }
 }
 vector<Sol> out;
 // coset representatives of a binary linear code are a subspace in lex minimum convention
 for(int i:v)for(int j:v)for(int u:v){
   Sol A{};
   A.x=i;A.y=j;A.z=u;
   int flag=1;
   for(int p=1;p<8;p++){
     int q=((p&1)?i:0)^((p&2)?j:0)^((p&4)?u:0);
     auto& t=all[p][lower_bound(v.begin(),v.end(),q)-v.begin()];
     if((A.im&t).any()){flag=0;break;} A.p[p]=t;A.im|=t;
   }
   if(flag)out.push_back(A);
 }
 return out;
}
bool compat(const Sol&A,const Sol&B){
  for(int p=1;p<8;p++)if((A.p[p]&(B.im^B.p[p])).any())return false;
  return true;
}
int num=0,first=0,tri=0,quad=0,fail0=0;
map<array<int,4>,vector<Sol>> cache;
void test(int h,int a,int b,int c,int d){
  for(int g:{1,2,4,8,7,11,13,14}){
   num++;
   for(int p=1;p<8;p++)for(int i=0;i<256;i++){
      int t=(g*l[p])%15;
      int x=i>>4,y=i&15;
      phi[p][i]=(x?pw[(l[x]+15-t)%15]<<4:0)|(y?pw[(l[y]+t)%15]:0);
   }
   vector<Sol>* v[4];
   bool bad=false;
   for(int j=0;j<4;j++){
      int A=j&1?b:a,C=j&2?d:c;
      auto key=array<int,4>{g,h,min(A,C),max(A,C)};
      if(!cache.count(key))cache[key]=findsub(h,A,C);
      v[j]=&cache[key];if(v[j]->empty()){bad=true;break;}
   }
   if(bad){fail0++;continue;}
   for(const auto&A:*v[0])for(const auto&B:*v[1])if(compat(A,B)){
     first++;
     for(const auto&C:*v[2])if(compat(A,C)&&compat(B,C)){
       tri++;
       for(const auto&D:*v[3])if(compat(A,D)&&compat(B,D)&&compat(C,D)){
         quad++;
         if(quad<=5)printf("H=%d %d %d %d %d g %d extensions %d/%d/%d %d/%d/%d %d/%d/%d %d/%d/%d\n",h,a,b,c,d,g,A.x,A.y,A.z,B.x,B.y,B.z,C.x,C.y,C.z,D.x,D.y,D.z);
       }
     }
   }
  }
}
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
      count++;test(h,a,b,c,d);
      if(count<4)printf("model %d %d %d %d %d %d\n",k,h,a,b,c,d);
     }
    }
   }
   printf("k=%d h=%d n3=%d n5=%d models=%lld\n",k,h,n3,n5,count);
  }
 }
printf("models=%d fail0=%d pairs=%d tri=%d quad=%d cache=%zu\n",num,fail0,first,tri,quad,cache.size());}
