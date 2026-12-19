#include <algorithm>
#include <cstdint>
#include <random>
#include <iostream>
#include <vector>
#include <array>
using namespace std;
using U=uint64_t;
int first(U x){return __builtin_ctzll(x);}
int sizeU(U x){return __builtin_popcountll(x);}
struct G {
 int n;U adj[48]={}; vector<pair<int,int>> ed;vector<U> cy; U used[48]={};
 void add(int i,int j){
  ed.push_back({i,j});adj[i]|=1ULL<<j;adj[j]|=1ULL<<i;
 }
 U build(){
  int f[48];
  for(int i=0;i<n;i++)f[i]=i;
  U all=0;
  for(size_t t=0;t<ed.size();t++){
   auto [i,j]=ed[t];
   U d=used[i]^used[j]^(1ULL<<t);
   if(f[i]==f[j]){cy.push_back(d);all|=d;}
   else{
    int x=f[i],y=f[j];
    for(int k=0;k<n;k++) if(f[k]==x){f[k]=y;used[k]^=d;}
   }
  }
  return all;
 }
 bool valid(U mask){for(U t=mask;t;t&=t-1)if(sizeU(mask&adj[first(t)])!=2)return false;return true;}
 bool dom(U mask){for(U t=mask;t;t&=t-1)if(!(adj[first(t)]&~mask))return false;return true;}
 bool pseudo(U mask){
   while(mask){
    U q=mask&-mask;int d=0;
    while(q){
     U bit=q&-q;q^=bit;mask^=bit;
     U e=adj[first(bit)]&mask;
     d+=sizeU(e)-1;q|=e;
    }
    if(d>0)return false;
   }
   return true;
 }
 void show(){for(auto [i,j]:ed)cout<<i<<'-'<<j<<' ';cout<<endl;}
 array<int,3> search(){
  U x=0,whole=(1ULL<<n)-1;
  int d=-100,p=-100,b=-100;
  for(U k=1;k<(1ULL<<cy.size());k++){
   x^=cy[first(k)];
   int r=sizeU(x);if(r<n/2)continue;
   U sel=0;
   for(U j=x;j;j&=j-1){auto [i1,i2]=ed[first(j)];sel|=(1ULL<<i1)|(1ULL<<i2);}
   if(!valid(sel))continue;
   b=max(b,r);
   if(dom(whole^sel)){d=max(d,r);p=max(p,r);break;}
   if(pseudo(whole^sel))p=max(p,r);
  }
  return {d,p,b};
 }
};
int main(){
 mt19937 gen(150);
 for(int n=6;n<=30;n+=2){
  int bad=0,got=0,bd=0,bp=0,br=0,bd0=0;
  int tries=min(5000,(1<<23)/(1<<(n/2)));
  while(got<tries){
   G g;g.n=n;vector<int> a;
   for(int j=0;j<3*n;j++)a.push_back(j/3);
   shuffle(a.begin(),a.end(),gen);
   bool ok=true;
   for(int i=0;i<n*3;i+=2){
    int x=a[i],y=a[i+1];
    if(x==y||(g.adj[x]>>y&1)){ok=false;break;}
    g.add(x,y);
   }
   if(!ok)continue;
   U m=g.build();if(g.cy.size()!=size_t(n/2+1))continue;
   bool has=sizeU(m)<3*n/2;br+=has;
   auto [dd,pp,bb]=g.search();
   if(bb<0){cout<<"FAIL ";g.show();return 0;}
   if(pp<0){if(bp++==0){cout<<"pseudo "<<n<<" "<<bb<<" "<<has<<": ";g.show();}}
   if(dd<0){bd++;if(!has&&bd0++==0){cout<<"dom "<<n<<" "<<bb<<": ";g.show();}}
   got++;
  }
  cout<<n<<" "<<got<<" bridges="<<br<<" domfail="<<bd<<" nobridge="<<bd0<<" pseudofail="<<bp<<endl;
 }
}
