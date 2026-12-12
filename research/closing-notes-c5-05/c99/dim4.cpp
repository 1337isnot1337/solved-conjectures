#include <algorithm>
#include <array>
#include <cstdio>
#include <set>
#include <map>
#include <cassert>
using namespace std;
using V=array<int,16>;
V g{},n{};
int z,seen=0,valid=0;
map<V,int> stats;
set<V> forms;
void add(){
  seen++; n[0]=z;
  for (int a=1;a<=15;++a){
    int s=z-4;
    for(int f=1;f<=15;f++) if(__builtin_parity(f&a))s+=g[f];
    if(s<0||(s>0&&s<4))return;
    n[a]=s;
  }
  valid++;
  V m=n;sort(m.begin()+1,m.end());
  stats[m]++;forms.insert(n);
}
void rec(int f,int rem){
  if(f==16){if(!rem)add();return;}
  int top=1<<(31-__builtin_clz(f));
  int b=(top==f?(f==1?3:g[f/2]):g[top]);
  for(g[f]=min(rem,b);g[f]>=0&&rem-g[f]<=(15-f)*b;g[f]--) rec(f+1,rem-g[f]);
}
int main(){
  for(z=0;z<=9;z=(z==0?4:z+1)){
    seen=valid=0;stats.clear();forms.clear();rec(1,18-2*z);
    fprintf(stderr,"z=%d tested %d pass %d profiles %zu\n",z,seen,valid,stats.size());
    for(auto x:forms){for(auto j:x)printf("%d ",j);puts("");}
    for(auto [x,c]:stats){fprintf(stderr,"%d : ",c); for(auto j:x)fprintf(stderr,"%d ",j);fprintf(stderr,"\n");}
  }
}
