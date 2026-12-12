#include<bits/stdc++.h>
using namespace std;
int H[1<<16];
int main(){
 string name;
 while(cin>>name){
 int c[16][16]={};int mate[16][16]={};int R[16];
 for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){int k;cin>>k;c[i][j]=c[j][i]=k;mate[k][i]=j;mate[k][j]=i;if(!i)R[k]=j;}
 memset(H,0,sizeof(H));
 for(int k=1;k<16;k++){
   int u=R[k];for(int v=1;v<16;v++)if(mate[k][v]>v)H[(1<<u)|(1<<v)|(1<<mate[k][v])]++;
 }
 int deg=0,opp=0,tri=0;
 int h[12]={};
 for(int k=1;k<16;k++){
   vector<int> E;
   for(int i=1;i<16;i++)if(mate[k][i]>i)E.push_back((1<<i)+(1<<mate[k][i]));
   for(int a:E){
    int m=a&-a,n=a^m,m0=0,n0=0;
    for(int b:E)if(b!=a){
     m0+=H[m|b];n0+=H[n|b];
     opp-=H[m|b]*H[n|b];
    }
    deg+=m0*m0+n0*n0;opp+=m0*n0;
    h[m0]++;h[n0]++;
   }
   for(int a:E)for(int b:E)if(a<b)for(int d:E)if(b<d){
     int v=a|b|d;
     for(int u=v;u;u=(u-1)&v)if((u&a)&&(u&b)&&(u&d)&&u<(u^v))tri+=H[u]*H[u^v];
   }
 }
 cout<<name<<" "<<deg<<" "<<opp<<" "<<tri<<" "<<opp+tri<<"   ";for(int a:h)cout<<a<<" ";cout<<endl;
 }
}
