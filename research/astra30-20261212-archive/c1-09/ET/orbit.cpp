#include <algorithm>
#include <array>
#include <vector>
#include <cstdio>
#include <cstdint>
using namespace std;
using C=unsigned char;
using Word=array<C,10>;
using Palette=array<C,6>;
using V=array<C,5>;
struct Action{Word e; Palette p;};
bool ok[6][6][6]; vector<Action> act[6]; vector<Word> orb[6];
int edge(int i,int j) {if(i>j)swap(i,j);return j*(j-1)/2+i;}
int main(){
 for(auto s:{12,13,14,23,25,45,124,125,135,234}) {
  int c[3]={s/100,s/10%10,s%10};
  do{ok[c[0]][c[1]][c[2]]=1;}while(next_permutation(c,c+3));
 }
 for(int i=0;i<6;i++)for(int j=0;j<6;j++)ok[i][i][j]=ok[i][j][i]=ok[j][i][i]=1;
 orb[1].push_back({});
 for(int n=2;n<=5;n++){
  V v{0,1,2,3,4};
  int k=edge(n,0),q=k+1-n;
  do {
   V f{0,1,2};
   do {
    Action a{};
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)a.e[edge(i,j)]=edge(v[i],v[j]);
    for(int i=0;i<6;i++)a.p[i]=f[i%3]+(i>=3)*3;
    act[n].push_back(a);
   }while(next_permutation(f.begin(),f.begin()+3));
  }while(next_permutation(v.begin(),v.begin()+n));
  int u=1,j=1;
  for(int i=0;i<k;i++)u*=6;
  for(int i=q;i<k;i++)j*=6;
  vector<bool> seen(u);
  for(auto z:orb[n-1])for(int x=0;x<j;x++){
   bool good=true;int b=x;
   for(int i=0;i<n-1 && good;i++){
    int c=z[q+i]=b%6;b/=6;
    for(int h=0;h<i;h++)if(!ok[c][z[q+h]][z[edge(i,h)]])good=false;
   }
   if(!good)continue;
   int l=0;
   for(int i=0;i<k;i++)l=l*6+z[i];
   if(seen[l])continue;
   orb[n].push_back(z);
   for(auto &a:act[n]){l=0;for(int i=0;i<k;i++)l=l*6+a.p[z[a.e[i]]];seen[l]=true;}
  }
  fprintf(stderr,"%d %zu %ld\n",n,orb[n].size(),count(seen.begin(),seen.end(),true));
 }
 auto f=fopen("O5.dat","wb");
 for(auto z:orb[5])fwrite(z.data(),1,10,f);
 fclose(f);
}
