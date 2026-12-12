#include <algorithm>
#include <array>
#include <cstring>
#include <numeric>
#include <random>
#include <vector>
#include <cmath>
#include <cstdio>
using namespace std;
constexpr int N=150, B=N/3+1;
double P[4][B][B][B];int n;
mt19937_64 rnd(4316597581123ull);
double unif(){return generate_canonical<double,53>(rnd);}
void pre(){
 for(int a=0;a<B;a++){
   double p[B]={1};int m=0;
   auto add=[&](double x){++m;for(int i=m;i>=0;i--)p[i]=(1-x)*p[i]+(i?p[i-1]*x:0);};
   for(int i=0;i<a;i++)add(1./3);
   for(int b=0;b+a<B;b++){
     if(b)add(2./3);
     double s[B+1]={};
     for(int j=m;j>=0;j--)s[j]=s[j+1]+p[j];
     for(int f=0;f+b+a<B;f++)for(int c=0;c<=2;c++)P[c][a][b][f]=s[min(m+1,1+(a+2*b+f+c)/2)];
   }
 }
}
struct Tournament{
 bool g[N][N]={};
 int d[N];
 void random(int k,int slope){
  double skew=.025*k, len=max(3.,.6*k);
  for(int i=0;i<n;i++)for(int j=0;j<i;j++){
    double prob=slope==0?.5:slope==1?(.5*exp(-(i-j)/len)):slope==2?skew:slope==3?(.5*(i-j<=k)):slope==4?(.5*(i/(k+1)==j/(k+1))):slope==5?.40*exp(-(i-j)/(3.+.32*j)):slope==6?min(.5,skew/(i-j)*5):.5/(1.+pow((i-j)/len,2));
    g[i][j]=(unif()>=prob);g[j][i]=!g[i][j];
  }
  deg();
 }
 void deg(){for(int i=0;i<n;i++)d[i]=accumulate(g[i],g[i]+n,0);}
 void print()const{
  for(int i=0;i<n;i++)printf("%d ",d[i]);puts("");
  for(int i=0;i<n;i++){for(int j=0;j<i;j++)putchar('0'+g[i][j]);printf(" ");}puts("");
 }
};
double hg[N+1][N][N];
void setup(){
 for(int s=1;s<=N;s++){
    int u=s/3;
    hg[s][0][0]=1.;
    for(int d=0;d<s&&d+1<N;d++)for(int x=0;x<=d;x++){
      double p=hg[s][d][x];
      if(p<=0)continue;
      double r=double(u-x)/(s-d);
      hg[s][d+1][x]+=p*(1-r);hg[s][d+1][x+1]+=p*r;
    }
 }
}
