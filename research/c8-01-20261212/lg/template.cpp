#include <cstdio>
#include <algorithm>
#include <cmath>
#include <vector>
#include <cstring>
#include <string>
#include <random>
#include <iostream>
#include <iomanip>
#include <fstream>
using namespace std;
const int N=17,E=116;
mt19937_64 rng(0x46271);
double rnd(){return (rng()>>11)*0x1p-53;}
struct T {
 int n,m,l[E],r[E];
 double w[E];
 void add(int a,int b){l[m]=a;r[m]=b;w[m++]=1;}
 bool connectedNonBipartite(){
   int d[N]={1};
   bool odd=false;
   for(int a=0;a<n;a++)for(int i=0;i<m;i++){
     if(d[l[i]]&&d[l[i]]==d[r[i]])odd=true;
     if(!d[l[i]]&&d[r[i]])d[l[i]]=3-d[r[i]];
     if(!d[r[i]]&&d[l[i]])d[r[i]]=3-d[l[i]];
   }
   return odd && *min_element(d,d+n);
 }
 double eval(int k, double smooth=0){
   double deg[N]={},X[2][N][N] = {},mass=0;
   for (int i=0;i<m;++i){
     int x=l[i],y=r[i]; double a=w[i];
     deg[x]+=a;deg[y]+=a;mass+=a+a;X[0][x][y]+=a;X[0][y][x]+=a;
   }
   for (int i=0;i<n;i++) for(int j=0;j<n;j++)X[0][i][j]/=(deg[i]*deg[j]);
   for (int s=1;s<k;++s){
     auto A=X[(s-1)&1],B=X[s&1];
     for(int i=0;i<n;++i) fill(B[i],B[i]+n,0.);
     for(int i=0;i<m;++i){
       int x=l[i],y=r[i];double a=w[i]/deg[x],b=w[i]/deg[y];
       for(int j=0;j<n;++j){B[x][j]+=a*A[y][j];B[y][j]+=b*A[x][j];}
     }
   }
   auto M=X[(k-1)&1]; double best=1e9,cost=0;
   for(int i=0;i<m;i++)for(int j=i;j<m;j++){
     double a=max(max(M[l[i]][l[j]],M[l[i]][r[j]]),max(M[r[i]][l[j]],M[r[i]][r[j]]))*mass;
     if(smooth>0&&a<smooth)cost+=(smooth-a)*(smooth-a);
     if(a<best)best=a;
   }
   return smooth>0?best-0.35*sqrt(cost):best;
 }
 void show(){
   cout<<"    "<<n;
   for(int i=0;i<m;i++)cout<<" "<<l[i]<<"-"<<r[i]<<":"<<w[i];
   cout<<endl;
 }
};
int main(int ac, char**av){
 int k=atoi(av[1]),rep=atoi(av[2]),steps=atoi(av[3]),ind=0;T g{};
 double best=-1; int count=0, near=0;
 auto run=[&](){
   if(g.n<2||!g.connectedNonBipartite())return;
   count++;
   double val=g.eval(k);
   T b=g;
   for(int q=0;q<rep;q++){
     T h=g;
     if(q>0)for(int j=0;j<h.m;j++)h.w[j]=exp(4*rnd()-2);
     double f=h.eval(k,2.02);
     for(int t=0;t<steps;t++){
       T n=h;double step=2.4*pow(.005,t*1./steps);int which=rng()%n.m;
       if(rnd()<.5)n.w[which]*=1+(2*rnd()-1)*min(.8,step);
       else {for(int j=0;j<n.m;j++)n.w[j]*=1+(2*rnd()-1)*min(.8,step);}
       double y=n.eval(k,2.02);
       if(y>f || y> f-0.012*step*rnd()*rnd()){
         h=n;f=y; double z=h.eval(k);if(z>val)val=z,b=h;
       }
     }
   }
   if(val>1.99999)near++;
   if(val>best+1e-10||val>2.0000001){
     if(val>best)best=val;
     cout<<ind<<" "<<setprecision(10)<<val<<endl;b.show();
   }
 };
 string a;int i,j;
 while(cin>>a){
   if(a=="GRAPH"){run();cin>>ind;g=T{};}
   else if(a=="NODES")cin>>g.n;
   else {cin>>j;g.add(stoi(a),j);}
 }
 run();cout<<"total "<<count<<" near "<<near<<endl;
}
