#include <bits/stdc++.h>
using namespace std;
int n,a[26],deg[26],found;
int h(int s){int t=s;while(s){int i=__builtin_ctz(s);s&=s-1;t|=a[i];}return t;}
void put(int i,int j){a[i]^=1<<j;a[j]^=1<<i;deg[i]=__builtin_popcount(a[i]);deg[j]=__builtin_popcount(a[j]);}
void search(int w){
 int i=6;while(i<n&&deg[i]==3)i++;
 if(i==n){
 for(int j=0;j<n;j++)if(h(h(h(1<<j)))!=(1<<n)-1)return;
 found++;
 if(found==1){
 cout<<"n="<<n<<" ";for(int k=0;k<n;k++){cout<<"{";for(int b=0;b<n;b++)if(a[k]>>b&1)cout<<b<<",";cout<<"},";}cout<<endl;
 }return;
 }
 int ban=h(h(h(1<<i)));if(i<10)ban|=15<<10;
 for(int j=i+1;j<n && j<=w;j++)if(deg[j]<3 && !(ban>>j&1)){
 put(i,j);search(max(w,j+1));put(i,j);
 }
}
int main(){put(0,1);for(int i=2;i<6;i++){put(i/2-1,i);put(i,i*2+2);put(i,i*2+3);}
for(n=16;n<=20;n+=2){found=0;search(14);cerr<<"Found "<<n<<" "<<found<<endl;}
}
