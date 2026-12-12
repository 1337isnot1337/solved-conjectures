#include <bits/stdc++.h>
using namespace std;
using u64=uint64_t;
constexpr int POP(int a){return __builtin_popcount(a);}
int pid(int i,int j){if(i>j)swap(i,j);return j*(j-1)/2+i;}
int em[21],pid6[15][15],pr6[45][2],incident[7];
int col[21], assigned[15], ccount[15], used[15];
int ep[7][7][7];
int permEdge[120][15],porder[120][6];
u64 permMask[120][45];
int mask6[7][21]; // transform row under deletion
struct Record {
 uint16_t idx;
 uint8_t colors;
 uint8_t label[15]; // color labels of pairs
 uint8_t perm;
};
struct Canon {uint16_t idx; uint8_t perm;};
struct Base {array<uint8_t,15> cols;int count;int stabilizer=0;};
unordered_map<u64,Canon> lookup;
vector<Base> bases;
u64 mapcode(u64 x,int a){
 u64 r=0;
 for(;x;x&=x-1)r|=permMask[a][__builtin_ctzll(x)];
 return r;
}
void init(){
 int k=0;
 for(int j=1;j<7;++j)for(int i=0;i<j;++i)em[pid(i,j)]=(1<<i)|(1<<j);
 for(int y=1;y<15;++y)for(int x=0;x<y;++x)if(!(em[x]&em[y])){
  pid6[x][y]=pid6[y][x]=k;pr6[k][0]=x;pr6[k][1]=y;k++;
 }
 int ord[]={0,1,2,3,4,5};int a=0;
 do{
  auto& pe=permEdge[a];
  for(int j=0;j<6;++j){
   porder[a][j]=ord[j];
   for(int i=0;i<j;++i)pe[pid(i,j)]=pid(ord[i],ord[j]);
  }
  for(int z=0;z<45;++z)permMask[a][z]=1ULL<<pid6[pe[pr6[z][0]]][pe[pr6[z][1]]];
  a++;
 }while(next_permutation(ord+1,ord+6));
 for(int d=0;d<7;++d){
  for(int j=1;j<7;++j)for(int i=0;i<j;++i){
   mask6[d][pid(i,j)]= i==d||j==d?-1:pid(i-(i>d),j-(j>d));
  }
 }
}
void basegen(int e,int n,u64 keys){
 if(e==15){
  if(lookup.count(keys))return;
  Base b;b.count=n;
  for(int j=0;j<15;++j)b.cols[j]=col[j];
  for(int a=0;a<120;++a){
   auto y=mapcode(keys,a);
   lookup[y]={(uint16_t)bases.size(),(uint8_t)a};
   b.stabilizer+=(y==keys);
  }
  bases.push_back(b);
  return;
 }
 for(int i=0;i<=n;++i){
  if(assigned[i]&em[e])continue;
  u64 code=keys;col[e]=i;
  for(int j=0;j<e;++j)if(col[j]==i)code|=1ULL<<pid6[j][e];
  assigned[i]|=em[e];basegen(e+1,n+(i==n),code);assigned[i]^=em[e];
 }
}
int powers[]={1,5,25,125,625,3125,15625,78125,0,390625};
int dk[5][5]={{9,9,9,7,6},{9,9,5,4,9},{9,5,9,3,2},{7,4,3,1,0},{6,9,2,0,9}};
int dp[21][21][10];
bool winning[390625],narrow[390625];
const int scores[]={
#include "../ext/cases/k16/rainbow-six/winning_profiles.inc"
};
void initscore(){
 for(int x:scores)winning[x]=true;
 int flip[]={3,1,2,0,7,6,5,4};
 for(const char*s:{"00021030","10010121","10011120","20000211","20001210"}){
  int a=0,b=0;
  for(int i=0;i<8;++i){a+=(s[i]-'0')*powers[i];b+=(s[flip[i]]-'0')*powers[i];}
  narrow[a]=narrow[b]=true;
 }
 int t=0;
 for(int a=0;a<128;++a)if(POP(a)==3 && (a&2)&&!(a&1)){
  int l[21];
  for(int e=0;e<21;++e){
   int z=em[e];
   l[e]=z&1?(a&z?0:1):(a&z)==z?2:(a&z)?3:4;
  }
  for(int i=0;i<21;i++)for(int j=0;j<21;++j)dp[i][j][t]=dk[l[i]][l[j]];
  t++;
 }
}
struct Doubles {int x,y;};
int mxh[128],mj[128];
int assess(Doubles* rep,int n){
 int a=0,ms=100,np=0;
 for(int k=0;k<10;k++){
  int key=0,h=0,j=0;
  for(int u=0;u<n;++u){
   int z=dp[rep[u].x][rep[u].y][k];
   if(z==9){key=390625;break;}
   key+=powers[z];h+=z>=4;j+=z==1||z==2;
  }
  if(key>=390625)continue;
  int score=h+3*j;
  if(score<4||winning[key]||(h==2&&j==1)||(h==0&&j==2))return -1;
  if(narrow[key]&& ++np==2)return -1;
  ms=min(ms,score);
 }
 return ms;
}
uint64_t nums[128],direct,xtot,xlegal;
struct Link{
 uint16_t idx,cmd;
 uint8_t perm,k;
 void print()const {cerr<<idx<<" "<<cmd<<" "<<(int)perm<<" "<<(int)k<<endl;}
};
int bidx,bt;
u64 pkey[7];
int prevEdge[15][3];
int labels[15];
int ndup,ntp;
Doubles pairs0[21];
long long hfreq[20][20],xfreq[20][20];
void add(int e,int c){
 col[e]=c;
 int &t=ccount[c];used[c]|=em[e];
 if(t>=1){
  if(t==2)ntp++;
  for(int i=0;i<t;i++){
   int z=prevEdge[c][i];
   pairs0[ndup++]={z,e};
   unsigned m=127^(em[e]|em[z]);
   for(;m;m&=m-1){
    int d=__builtin_ctz(m);
    pkey[d]^=1ULL<<pid6[mask6[d][e]][mask6[d][z]];
   }
  }
 }
 prevEdge[c][t++]=e;
}
void remove_edge(int e,int c){
 int t=--ccount[c];used[c]^=em[e];
 if(t>=1){
  ntp-=t==2;ndup-=t;
  for(int i=0;i<t;++i){
   int z=prevEdge[c][i];unsigned m=127^(em[e]|em[z]);
   for(;m;m&=m-1){
    int d=__builtin_ctz(m);
    pkey[d]^=1ULL<<pid6[mask6[d][e]][mask6[d][z]];
   }
  }
 }
}
void assignstar(int k,int n);
void process(int n);
void assignstar(int k,int n){
 if(k==6){process(n);return;}
 for(int i=0;i<=n&&i<15;++i){
  if(used[i]&em[15+k])continue;
  add(15+k,i);assignstar(k+1,n+(i==n));remove_edge(15+k,i);
 }
}
void build(int lim){
 init();initscore();lookup.reserve(340000);basegen(0,0,0);
 cerr<<"rooted "<<bases.size()<<" labeled "<<lookup.size()<<endl;
 for(int i=0;i<(int)bases.size();++i){
  auto &b=bases[i];
  if(b.count<lim) continue;
  ndup=ntp=0;
  bidx=i;bt=b.count;
  for(int j=0;j<15;j++)add(j,b.cols[j]);
  assignstar(0,b.count);
  for(int j=14;j>=0;j--)remove_edge(j,b.cols[j]);
 }
}
