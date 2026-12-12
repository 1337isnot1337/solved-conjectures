#include <array>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <cstdio>
#include <cassert>
#include <cstring>
using namespace std;
using U=unsigned long long;
using Term=pair<int,U>;
using Poly=vector<Term>;
using Map=unordered_map<int,Poly>;
int n,root,L,t;
double f[51];
int pack(int i,int j,int k){return i+(j<<6)+(k<<12);}
int piece(int i,int k){return (i>>(6*k))&63;}
int unit(int s){return pack(s&1,s>>1,s==3);}
int flip(int k,int N,int b){
 int a=piece(k,0),c=piece(k,1),e=piece(k,2);
 if(b&1){a=N-a;e=c-e;}
 if(b&2){c=N-c;e=a-e;}
 return pack(a,c,e);
}
Poly mul(const Poly& A,const Poly& B){
 unordered_map<int,U> z;
 for(auto [i,p]:A)for(auto [j,q]:B)z[i+j]+=p*q;
 return Poly(z.begin(),z.end());
}
Map blocks;
const Poly& block(int sz,int x,int y,int st,bool r){
 int code=x+(y<<9)+(st<<18)+(r<<20);
 auto it=blocks.find(code);
 if(it!=blocks.end())return it->second;
 unordered_map<int,U> G;
 for(int bits=0;bits<(1<<sz);bits++){
  int u=0;
  for(int j=int(r);j<sz;j++){
   int pair=(bits>>(j&~1)&1)+2*(bits>>(j%2?j:(j+sz-1)%sz)&1);
   if(x>>j&1){if(pair!=0){u=-1;break;}}
   else if(y>>j&1){if(pair!=st){u=-1;break;}}
   else u+=unit(pair);
  }
  if(u>=0)G[u]++;
 }
 auto &w=blocks[code];w.assign(G.begin(),G.end());return w;
}
struct Entry {int k;double x;};
struct Weight {int i; double x;};
Weight data1[3][1<<18];
vector<Poly> tail;
using Tensor=array<double,121>;
using Table=array<Tensor,4>;
unordered_map<int,Table> memo;
void init(){
 t=(n-9)/3;assert(t==10);
 f[0]=1;
 for(int i=1;i<=n;i++)f[i]=f[i-1]*i;
 tail.push_back({{0,1}});
 for(int i=1;i<=(n+1-root)/L;i++)tail.push_back(mul(tail.back(),block(L,0,0,0,false)));
 for(int s=0;s<=2;s++){
  int N=n-3*s;
  for(int u=3;u<=N-6;u+=3)for(int v=3;v<=N-6;v+=3)for(int w=max(0,u+v-N);w<=min(u,v);w++){
   int x[]={w,u-w,v-w,N-u-v+w};
   double base=f[t-s]*f[x[0]]*f[x[1]]*f[x[2]]*f[x[3]]/f[N],factor=0;
   for(int l=w%3;l<=3;l+=3){
    int a=(w-l)/3,b=u/3-1-a,c=v/3-1-a,d=t-s-a-b-c;
    if(w<l||min({a,b,c,d})<0)continue;
    double P=(l==0||l==2?20-(l==2?2:0):l==1?45:1)/84.;
    // |A cap B| counts C(3,l) C(6,3-l) = 20,45,18,1
    factor+=base*P*4*(l-1)/(f[a]*f[b]*f[c]*f[d]);
   }
   data1[s][pack(u,v,w)]={11*(u/3-1)+(v/3-1),factor};
  }
 }
}
const Table& get(int s,int m,int k){
 int code=(s<<24)|(m<<18)|k;
 auto [it,ins]=memo.try_emplace(code,Table{});
 auto &t0=it->second;
 if(ins){
  int N=n-3*s;
  for(auto [e,q]:tail[m])for(int j=0;j<(s?4:1);j++){
   auto [i,x]=data1[s][flip(e+k,N,j)];
   if(x!=0)t0[j][i]+=x*q;
  }
 }
 return t0;
}
long long count0=0;
void process(U x,U y,Tensor &dst){
 int s=(x!=0)+(y!=0);
 int rem=(n+1-root)/L;
 for(int g=0;g<(s==2?4:1);g++){
  int m=rem;
  U a=x,b=y;
  Poly p=block(root,a&((1<<root)-1),b&((1<<root)-1),g,true);
  a>>=root;b>>=root;
  while((a||b)&&!p.empty()){
   int mask=(1<<L)-1;
   const auto& d=block(L,a&mask,b&mask,g,false);
   p=mul(p,d);
   a>>=L;b>>=L;m--;
  }
  count0+=p.size();
  Table Q{};
  for(auto [k,weight]:p){
   auto& q=get(s,m,k);
   for(int i=0;i<(s?4:1);i++)for(int r=0;r<121;r++)Q[i][r]+=q[i][r]*weight;
  }
  for(int i=0;i<(s?4:1);i++){
   int du=(i&1)+(s==2?(i^g)&1:0),dv=(i>>1)+(s==2?(i^g)>>1:0);
   for(int r=0;r<121;r++)if(Q[i][r])dst[11*du+dv+r]+=Q[i][r];
  }
 }
}
int main(){
 if(scanf("%d%d%d",&n,&root,&L)!=3)return 3;
 init();
 int cnt=0;
 U x,y;
 while(scanf("%llu%llu",&x,&y)==2){
  Tensor Z{};
  process(x,y,Z);
  fwrite(Z.data(),sizeof(double),121,stdout);
  if(++cnt%1000==0)fprintf(stderr,"read %d memo %zu count %lld\n",cnt,memo.size(),count0);
 }
 fprintf(stderr,"ok %d memo %zu count %lld\n",cnt,memo.size(),count0);
}

