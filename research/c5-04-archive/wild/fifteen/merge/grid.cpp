#include <bits/stdc++.h>
using namespace std;
const int N=32768,A=N-1;
int H[N],F[N],s[N],u[N],p[N],fc[N],hc[N],z[N],S[16][16];
vector<int>T,X;
struct Stat{
 double k=0,f=0,g=0; void add(double x,double w=1){f+=w*x;g+=w*x*x;k+=w;}
 void pr(){cout<<f<<'/'<<k<<'='<<f/k<<'+'<<sqrt(max(0.,g/k-(f/k)*(f/k)))<<" ";}
};
#define LOOP3(t,a) for (int t:T)if((t&(a))==t)
#define FOR3(t,a) for (int t=T[0],j=0;j<int(T.size());j++,t=T[j])if((t&(a))==t)
bool work(){
 string name;if(!(cin>>name))return false;
 vector<vector<int>> colors(16);
 for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){int c;cin>>c;colors[c].push_back(1<<j>>1|(1<<i>>1));S[i][j]=S[j][i]=c;}
 fill(H,H+N,0);fill(F,F+N,0);
 for(int c=1;c<=15;c++){
  vector<int>&v=colors[c];
  for(int i=1;i<=7;i++){H[v[0]|v[i]]++;
   for(int j=1;j<i;j++)for(int k=1;k<j;k++)F[v[i]+v[j]+v[k]]++;
  }
 }
 long long stat[8]={},hist[3][100]={};int Tbest[4]={999,999,999,999};double avg[4]={};
 for(int t:T)if(!H[t]){
   int w=A^t,best[4]={-100,-100,-100,-100},p=0,row[4]={};
   vector<int>sub;
   for(int s:X)if(!(s&t)&&F[s])sub.push_back(s);
   for(int x:X)if(!(x&t)&&(x&(w&-w))&&!F[x]&&!F[w^x]){
    p++;
    int y=w^x;
    int a=10,b=10,c=0,d=0;
    LOOP3(z,x){a-=H[z]+F[z|t];c+=!H[z]&&!H[x^z]&&!F[z|t]&&!F[(x^z)|t];}
    LOOP3(z,y){b-=H[z]+F[z|t];d+=!H[z]&&!H[y^z]&&!F[z|t]&&!F[(y^z)|t];}
    c/=2;d/=2;
    int mixed=0,uniq=0,one=0,valid=0;
    for(int s:sub)if(__builtin_popcount(x&s)==3){
     int j=s&x,k=s&y;
     bool r=!H[j]&&!H[x^j]&&!F[j|t]&&!F[(x^j)|t];
     bool f=!H[k]&&!H[y^k]&&!F[k|t]&&!F[(y^k)|t];
     mixed+=F[s];uniq++;one+=F[s]*(r+f);valid+=F[s]*(r&&f);
    }
    int score[4]={max(a,0)*max(b,0)-mixed,c*d-uniq,c*d-(one+1)/2,c*d-valid};
    for(int i=0;i<4;i++){best[i]=max(best[i],score[i]);row[i]+=score[i]>0;}
   }
   for(int i=0;i<4;i++){
    stat[i]+=row[i];stat[i+4]+=best[i]>0;
    Tbest[i]=min(Tbest[i],best[i]);avg[i]+=best[i];
   }
 }
 cout<<name<<" ";for(auto z:stat)cout<<z<<" ";cout<<"min ";for(auto z:Tbest)cout<<z<<" ";cout<<"avg ";for(auto z:avg)cout<<z/stat[7]<<" ";cout<<endl;
 return true;
}
int main(){
 for(int i=1;i<N;i++){
  if(__builtin_popcount(i)==3)T.push_back(i);
  if(__builtin_popcount(i)==6)X.push_back(i);
 }
 while(work()){}
}
