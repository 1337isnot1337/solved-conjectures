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
 int win=0,cheap=0;
 map<array<int,3>,array<double,12>> dist;
 int ec[N]={};
 for(int x:X){
   if(F[x])continue;
   int y=A^x;
   int r3=0, h=0, hpair=0,j2=0,k3=0;
   vector<int> inside,out;
   for(auto&v:colors)if(!v.empty()){
    int nr=0;
    for(int i=1;i<=7;++i)nr+=!(v[i]&y);
    if(nr==2)j2++;
    if(nr+(int)((v[0]&x)>0)==3)k3++;
   }
   LOOP3(t,x){h+=H[t];hpair+=H[t]*H[t^x];inside.push_back(t);}
   int R=0,r0=0,r1=0,r2=0,mi=50,passes=0,tot=0,nw=0;
   LOOP3(t,y){
    int a=0;
    for(int q:inside)a+=F[q|t];
    ec[t]=a;R+=a;
    if(!H[t]&&!F[y^t]){
     r0++;r1+=a;r2+=a*a;out.push_back(t);
    }else ec[t]=-1;
   }
   for(int t:out)if(t&(y&-y)){
    int z=y^t;
    for(int s:out)if((s&(z&-z))&&!(s&t)&&ec[s^z]>=0){
     int a=h+ec[t]+ec[s]+ec[s^z];passes++;tot+=a;mi=min(mi,a);
     if(a<10)nw++;
    }
   }
   if(nw)win++;
   cheap+=nw;
   auto& ix=dist[{h,k3,j2}];int k=0;
   for(double v:{1.,double(mi),double(nw==0),double(nw),double(r0),double(r1),double(r2),double(R),double(passes),double(tot),double(hpair)/2})ix[k++]+=v;
 }
 cout<<name<<" wins "<<win<<" cheap "<<cheap<<endl;
 ofstream file("s_"+name);
 for(auto&[a,row]:dist){
  for(int u:a)file<<u<<" ";
  for(double v:row)file<<v<<" ";
  file<<"\n";
 }
 return true;
}
int main(){
 for(int i=1;i<N;i++){
  if(__builtin_popcount(i)==3)T.push_back(i);
  if(__builtin_popcount(i)==6)X.push_back(i);
 }
 while(work()){}
}
