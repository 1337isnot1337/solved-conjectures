#include "gen.h"
#include <unordered_map>
#include <string>
using namespace std;
struct Pos {array<Bits,8> a;};
int n;
OGraph G;
unordered_map<unsigned long long,bool> mem;
bool solve(Pos p, bool A) {
  uint64_t key=0; int pressure=0;
  Bits active=0;
  for(int i=0;i<n;++i) {
    key=(key<<8)|p.a[i];
    if(p.a[i]) active|=bit(i);
  }
  if(!key) return true;
  for(int i=0;i<n;++i) if(p.a[i]) {
    if(count(p.a[i])<=count(G.adj[i]&active)) ++pressure;
  }
  if(!pressure)return true;
  auto it=mem.find(key);if(it!=mem.end())return it->second;
  for(int i=0;i<n;++i) for(Bits c=p.a[i];c;c&=c-1) {
    Bits b=c&-c; Pos q=p; q.a[i]=0;
    bool lose=false;
    for(Bits j=G.adj[i]&active;j;j&=j-1) {
      if(!(q.a[index_of(j)]&=~b)) {lose=true;break;}
    }
    if((!lose&&solve(q,!A))==A) return mem[key]=A;
  }
  return mem[key]=!A;
}
uint64_t tested,wins,trivial;
int mode;
void run(Pos p) {
 ++tested;
 mem.clear();
 if(!solve(p,false))return;
 ++wins;
 mem.clear();
 Pos q=p;
 for(int i=0;i<n;++i)q.a[i]|=128;
 if(solve(q,false))return;
 cout<<"reversal "<<n<<":";
 for(int i=0;i<n;++i)cout<<" "<<p.a[i]<<"/"<<G.adj[i];
 cout<<endl; exit(1);
}
void common(Pos p,int i,int top) {
 if(i==n)return run(p);
 for(int c=1;c<=min(6,top+1);++c) {
   p.a[i]=1|bit(c);
   common(p,i+1,max(c,top));
 }
}
void any2(Pos p,int i,int top) {
 if(i==n) return run(p);
 for(int a=0;a<=min(5,top+1);++a)
 for(int b=a+1;b<=min(6,max(a,top)+1);++b) {
    p.a[i]=bit(a)|bit(b);
    bool bad=false;
    if(mode==1)for(Bits j=G.adj[i]&(bit(i)-1);j;j&=j-1)
      if(!(p.a[i]&p.a[index_of(j)])){bad=true;break;}
    if(!bad)any2(p,i+1,max(top,b));
 }
}
int main(int argc,char **argv){
 mode=atoi(argv[1]);auto V=vector<OGraph>(1);
 for(n=1;n<=atoi(argv[2]);++n) {
    V=extend(V);tested=wins=0;
    for(auto &g:V) {
      G=g;
      if(mode==0)common({},0,0);
      else any2({},0,-1);
    }
    cout<<n<<" graphs "<<V.size()<<" tests "<<tested<<" oldwins "<<wins<<" cpu "<<clock()/1000000.<<endl;
 }
}
