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
 double stats[2][10]={};
 map<int,array<double,10>> hist;
 vector<int> V;
 for(int a:T)for(int b:T)if(a<b&&!(a&b)){
   int w=A^a^b,B=0,M=0,c=0,r=0,G=0;
   int d[15]={},p[15]={},x[15]={};
   int nd=0;
   vector<int> bt;
   LOOP3(t,w){
    int f=H[t]+F[t|a]+F[t|b]+F[w^t];
    B+=f>0;M+=f;c+=f*(f-1)/2;
    for(int u=t;u;u&=u-1){int i=__builtin_ctz(u);d[i]+=f;p[i]+=f>0;x[i]+=f>1;}
    if(f){
     for(int u:bt)nd+=!(u&t);
     bt.push_back(t);
    }
   }
   int D=-M*M,P=-B*B,cov=-M*B,v=0;
   for(int i=0;i<15;i++){D+=d[i]*d[i];P+=p[i]*p[i];cov+=d[i]*p[i];v=max(v,d[i]);}
   r=30*B-840-2*nd;
   int ok=!H[a]&&!H[b]&&!F[a|b];
   int k=0;
   for(double q:{1.,double(M),double(B),double(c),double(D),double(P),double(cov),double(v),double(r),double(B<40)}){
    stats[0][k]+=q;
    if(ok){stats[1][k]+=q;hist[M][k]+=q;}
    k++;
   }
 }
 ofstream o("b_"+name);
 for(auto&[m,row]:hist){o<<m<<" ";for(auto g:row)o<<g<<" ";o<<endl;}
 cout<<name;for(auto&r:stats){cout<<" | "<<r[0]<<" ";for(int i=1;i<10;i++)cout<<fixed<<setprecision(3)<<r[i]/r[0]<<" ";}cout<<endl;
 return true;
}
int main(){
 for(int i=1;i<N;i++){
  if(__builtin_popcount(i)==3)T.push_back(i);
  if(__builtin_popcount(i)==6)X.push_back(i);
 }
 while(work()){}
}
