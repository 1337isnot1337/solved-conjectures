#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Label=array<int,16>;
vector<Label> syms;
vector<int> squares[16];
unsigned char seen[43046721];
int pop,orbits;
void generate(Label &a,int i,int m,int h){
 if(i==16){
    ++pop;
    if(seen[h]) return;
    ++orbits;
    for(const auto &p:syms){
        int c[3]={-1,-1,-1},t=0,x=0;
        for(int j=0;j<16;j++){
           int y=a[p[j]];
           if(c[y]<0)c[y]=t++;
           x=x*3+c[y];
        }
        seen[x]=1;
    }
    for(int x:a)cout<<x;
    cout<<'\n';return;
 }
 for(int j=0;j<=min(m,2);j++){
    a[i]=j;
    bool ok=true;
    for(int s:squares[i]){
       int l=i^(s&-s),r=i^s^(s&-s),u=i^s;
       if(j!=a[l]&&j!=a[r]&&a[u]!=a[l]&&a[u]!=a[r]){ok=false;break;}
    }
    if(ok)generate(a,i+1,max(m,j+1),3*h+j);
 }
}
int main(){
 array<int,4> q{1,2,4,8};
 do{
   for(int i=0;i<16;i++){
     Label p{};
     for(int j=0;j<16;j++){
        p[j]=i;
        for(int k=0;k<4;k++)if(j&(1<<k))p[j]^=q[k];
     }
     syms.push_back(p);
   }
 }while(next_permutation(q.begin(),q.end()));
 for(int i=0;i<16;i++)for(int s=0;s<16;s++)if((i&s)==s&&__builtin_popcount(s)==2)squares[i].push_back(s);
 Label a{};
 generate(a,0,0,0);
 cerr<<pop<<" legal up to color, "<<orbits<<" orbits\n";
}
