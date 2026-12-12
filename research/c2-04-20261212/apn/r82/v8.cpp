#include<cstdio>
#include<cstring>
#include<cstdlib>
#include<cassert>
#include<algorithm>
#include<tuple>
#include<map>
int f[256],b[256][8],mu[256],dims[9];
int rank(int mask){
 int p[8]={},r=0;
 for(int i=0;i<8;i++){
  int v=0;for(int j=0;j<8;j++)v|=__builtin_parity(mask&b[1<<i][j])<<j;
  while(v){int u=__builtin_ctz(v);if(!p[u]){p[u]=v;r++;break;}v^=p[u];}
 }
 return r;
}
int main(){
 char line[3100]; int id=0;
 std::map<std::tuple<int,int,int,int,int>,int> hist;
 while(fgets(line,sizeof line,stdin)){
  char* s=line;int n=0;
  while(*s){if(*s>='0'&&*s<='9'){assert(n<256);f[n++]=strtol(s,&s,10);assert(f[n-1]<256);}else s++;}
  if(n!=256)continue;
  id++;
  for(int x=1;x<256;x++)for(int j=0;j<8;j++){
   b[x][j]=f[x]^f[1<<j]^f[0]^f[x^(1<<j)];
   if(x&(x-1))assert(b[x][j]==(b[x&(x-1)][j]^b[x&-x][j]));
  }
  std::fill(mu,mu+256,0);std::fill(dims,dims+9,0);
  for(int x=1;x<256;x++)for(int y=x+1;y<256;y++)if((x^y)>y)mu[f[0]^f[x]^f[y]^f[x^y]]++;
  assert(mu[0]==0);
  int v=0;
  for(int j=0;j<8;j++)v|=((mu[1<<j]/2)&1)<<j;
  for(int i=1;i<256;i++){assert(mu[i]%4==1+2*__builtin_parity(v&i));dims[8-rank(i)]++;}
  int m=*std::min_element(mu+1,mu+256);
  hist[{rank(v),m,dims[2],dims[4],dims[6]}]++;
  if(id<=5)printf("%d v=%d rank=%d mu=%d\n",id,v,rank(v),m);
 }
 printf("%d examples\n",id);
 for(auto &[p,c]:hist){auto [r,m,x,y,z]=p;printf("r_v=%d min=%d k(2,4,6)=(%d,%d,%d) %d\n",r,m,x,y,z,c);}
}
