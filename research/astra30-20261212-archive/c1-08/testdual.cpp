#include <bits/stdc++.h>
using namespace std;
unsigned a[16],b[16],d[16];
int n,m,f,g;
using Mat = array<unsigned,16>;
bool dfs(unsigned free,unsigned cols, Mat mat){
 if(!free)return true;
 for(int mask=free;mask;mask&=mask-1){
    int k=__builtin_ctz(mask);Mat next(mat); bool bad=false;
    for(unsigned u=b[k]&cols;u;u&=u-1)next[__builtin_ctz(u)]|=d[k];
    for(int v=0;v<m&&!bad;v++)for(int i=0;i<m;i++)
      if(next[i]>>v&1){next[i]|=next[v];if(next[i]>>i&1){bad=true;break;}}
    if(!bad&&dfs(free^(1<<k),cols|a[k],next))return true;
 }
 return false;
}
int main(){
 mt19937 gen(1451);
 for(int z=8;z<=18;z++)for(m=4;m<=z/2;m++){
  n=z-m; cerr<<n<<" "<<m<<endl;
  f=(1<<n)-1; g=(1<<m)-1;
  for(int tr=0;tr<40000;tr++){
   int ac=0,dc=0;
   for(int i=0;i<n;i++){
    do{
     a[i]=b[i]=d[i]=0;
     for(int j=0;j<m;j++){
      int coin=gen()%10;
      (coin<3?a:coin<7?b:d)[i]|=1<<j;
     }
    }while(!a[i]||!b[i]||!d[i]);
    ac|=a[i];dc|=d[i];
   }
   if(ac!=g||dc!=g)continue;
   if(!dfs(f,0,Mat{})){
    for(int i=0;i<n;i++){
      for(int j=0;j<m;j++)cout<<((a[i]>>j&1)?'A':(b[i]>>j&1)?'B':'D');
      cout<<endl;
    }
    return 0;
   }
  }
 }
}
