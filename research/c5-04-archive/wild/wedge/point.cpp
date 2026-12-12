#include <iostream>
#include <string>
using namespace std;
int main(){
 string s;
 while(cin>>s){
   int m[16][16]={};
   int r[16]={};
   for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){
    int v;cin>>v;m[i][j]=m[j][i]=v;if(!i)r[1+__builtin_ctz(1<<(v-1))]=j;
   }
   int c[15][15][15]={};
   for(int u=1;u<(1<<16);u+=2) if(__builtin_popcount(u)==7){
    int d[16]={};
    for(int v=u-1;v;v&=v-1)
     for(int w=v&(v-1);w;w&=w-1)
       d[m[__builtin_ctz(v)][__builtin_ctz(w)]]++;
    int t=0,p=0,x=0;
    bool valid=true;
    for(int i=1;i<=15;i++){
      if(d[i]==3){valid=false;break;}
      if(u>>r[i]&1){t+=d[i]==2;p+=d[i];}
      else if(!d[i])x++;
    }
    if(valid)c[p][x][t]++;
   }
   cout<<s<<" ";
   for(int i=0;i<=5;i++){
     cout<<i<<"[";
     for(int x=0;x<4;x++)cout<<c[i][x][0]<<" ";
     cout<<"] ";
   }cout<<"\n";
 }
}

