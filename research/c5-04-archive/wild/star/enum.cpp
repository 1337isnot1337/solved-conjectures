#include <cstdio>
#include <vector>
#include <array>
#include <algorithm>
#include <map>
#include <cstdint>
#include <cstdlib>
#include <cassert>
using namespace std;
const int N=12,ALL=(1<<N)-1;
int pc(int a){return __builtin_popcount((unsigned)a);}
using V=vector<int>; using U=uint64_t;
// Canonical form invariant under permutations of points, triple and split names, and split complementation.
struct A{
 int a,b,n;
 V x;
 A(V s): x(s){n=x.size();b=0;for(int u:x)b+=(u>ALL);a=n-b;}
 U raw(){
  int h[32]={};for(int i=0;i<N;++i){int v=0;for(int j=0;j<n;++j)v|=((x[j]>>i)&1)<<j;h[v]++;}
  U r=0;
  for(int i=0;i<1<<n;i++)for(int j=0;j<h[i];j++)r=(r<<n)|i;
  return r;
 }
 U canon(){
  if(!n)return 0;
  sort(x.begin(),x.end(),[](int l,int r){return pc(l)==pc(r)?l<r:pc(l)<pc(r);});
  U best=~U(0);
  do{do{
   for(int c=0;c<1;c++){
    for(int j=0;j<b;++j)if(c>>j&1)x[a+j]^=ALL;
    best=min(best,raw());
    for(int j=0;j<b;++j)if(c>>j&1)x[a+j]^=ALL;
   }
  }while(next_permutation(x.begin()+a,x.end()));}while(next_permutation(x.begin(),x.begin()+a));
  return best;
 }
};
using K=pair<pair<int,int>,U>;
map<K,int> ids;
vector<V> nod;
int idx(V x,bool add){
 A y(x); U code=y.canon();K k={{y.a,y.b},code};auto it=ids.find(k);if(it!=ids.end())return it->second;
 if(!add)return -1;
 int id=nod.size();nod.push_back(x);ids[k]=id;return id;
}
V sets[2];
int main(int argc,char**argv){
 int maxn=argc>1?atoi(argv[1]):4;
 int maxb=argc>2?atoi(argv[2]):4;
 for(int i=0;i<=ALL;i++){if(pc(i)==3) sets[0].push_back(i); if(pc(i)==3)sets[1].push_back(i+4096);}
 idx({},true);
 FILE *ext=fopen("ext","w"),*sub=fopen("sub","w"),*pat=fopen("pat","w");
 for(int i=0;i<(int)nod.size();i++){
  V u=nod[i];A el(u);
  fprintf(pat,"%d %d",el.a,el.b);for(int v:u)fprintf(pat," %d",v);fprintf(pat,"\n");
  for(int k=0;k<(1<<el.n);++k){
   V y;
   for(int j=0;j<el.n;++j)if(k>>j&1)y.push_back(u[j]);
   fprintf(sub,"%d ",idx(y,false));
  }
  fprintf(sub,"\n");
  if(el.n>=maxn)continue;
  for(int t=0;t<2;++t){
   if(el.b+t>maxb)continue;
   fprintf(ext,"%d %d",i,t);
   for(int v:sets[t]){
    if(find(u.begin(),u.end(),v)!=u.end()){fprintf(ext," %d",i);continue;}
    if(find(u.begin(),u.end(),v^4096)!=u.end()){fprintf(ext," -1");continue;}V w=u;w.push_back(v);
    fprintf(ext," %d",idx(w,true));
   }
   fprintf(ext,"\n");
  }
 }
 fprintf(stderr,"%zu patterns\n",nod.size());
 FILE *prob=fopen("prob","w");
 V pp={7,56,448,3584};
 for(int a=0;a<=4;++a)for(int b=0;a+b<=4;++b){
 V w;
 for(int j=0;j<a+b;++j)w.push_back(pp[j]+(j>=a?4096:0));
 fprintf(prob,"%d %d %d\n",a,b,idx(w,false));
 }
 return 0;
}
