#include<bits/stdc++.h>
using namespace std;
using u64=uint64_t;
constexpr int n=1345;
int widths[6][6],c1[16],c2[16],g[16];
unordered_map<u64,int> idx;
int ct[n][n],num=0;
void gen(int mask,int z){
 if(z==5){
  for(int v=mask;v;v&=v-1)g[__builtin_ctz(v)]=z;
  u64 a=0,b=0;
  for(int i=0;i<16;i+=2){
   a+=1ULL<<widths[g[i]][g[i+1]];
   b+=1ULL<<widths[g[c1[i/2]]][g[c2[i/2]]];
  }
  ct[idx.at(a)][idx.at(b)]++;
  num++;return;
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
 int h;cin>>h;
 FILE *fp=fopen("pairs.bin","wb");
 for(int t=0;t<h;t++){
  int k;cin>>k;int d=0;
  for(int j=0;j<k;j++){
   int l;cin>>l;
   for(int i=0;i<l;i+=2){c1[(d+i)/2]=d+i+1;c2[(d+i)/2]=d+(i+2)%l;}
   d+=l;
  }
  memset(ct,0,sizeof(ct));num=0;
  gen(65534,1);
  assert(num==1401400);
  fwrite(ct,sizeof(int),n*n,fp);
  cerr<<t<<" "<<num<<"\n";
 }
 fclose(fp);
}
