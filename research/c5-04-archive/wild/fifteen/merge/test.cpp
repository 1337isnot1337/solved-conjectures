#include<bits/stdc++.h>
using namespace std;
using u64=uint64_t;
constexpr int n=1345;
int widths[6][6],c1[16],c2[16],g[16];
unordered_map<u64,int> idx;
int N=0,edges[15][16],A[32768],Q[32768],hit[n],perm[120][n],rep[544][n];
int stat[544][n];
void gen(int mask,int z){
 if(z==5){
  for(int v=mask;v;v&=v-1)g[__builtin_ctz(v)]=z;
  int w[15];int code=0;
  for(int u=0;u<15;u++){
   u64 x=0;
   for(int i=0;i<16;i+=2)x+=1ULL<<widths[g[edges[u][i]]][g[edges[u][i+1]]];
   w[u]=idx.at(x);assert(!(hit[w[u]]&code));code|=hit[w[u]];
  }
  int a=A[code],q=Q[code];
  for(int u=0;u<15;u++)stat[a][rep[a][perm[q][w[u]]]]++;
  N++;return;
 }
 int i=__builtin_ctz(mask);
 g[i]=z;mask^=1<<i;
 for(int r=mask;r;r&=r-1){
  int j=__builtin_ctz(r);
  g[j]=z;
  for(int t=r&(r-1);t;t&=t-1){
   int k=__builtin_ctz(t);g[k]=z;
   gen(mask^(1<<j)^(1<<k),z+1);
  }
 }
}
int main(){
 int p=0;
 for(int i=0;i<6;i++)for(int j=i;j<6;j++){widths[i][j]=widths[j][i]=p;p+=2;}
 int m;cin>>m;assert(m==n);
 for(int i=0;i<m;i++){u64 a;cin>>a;idx[a]=i;}

 FILE* f=fopen("arr","rb");
 for(auto [w,k]:vector<pair<int*,size_t>>{{A,32768},{Q,32768},{hit,n},{&perm[0][0],120*n},{&rep[0][0],544*n}})assert(fread(w,sizeof(int),k,f)==k);
 fclose(f);
 ifstream in("../../ext/cases/k16/P1F16catalogue");
 for(int i=0;i<15;i++){
  string s;in>>s;assert(s.size()==16);
  for(int j=0;j<16;j++)edges[i][j]=s[j]-'a';
 }
 gen(65534,1);
 assert(N==1401400);
 FILE* out=fopen("stat","wb");
 fwrite(stat,sizeof(int),544*n,out);fclose(out);
}
