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
struct Partition{
 int p[N],k[N],w[N][B];int num[N][4];
 double u[N],val;
 void init(Tournament &t,bool random){
  iota(p,p+n,0);
  if(random)shuffle(p,p+n,rnd);else stable_sort(p,p+n,[&](int x,int y){return t.d[x]<t.d[y];});
  for(int i=0;i<n;i++)k[p[i]]=i/3;
  memset(w,0,sizeof w);memset(num,0,sizeof num);
  val=0;
  for(int v=0;v<n;v++){
    for(int j=0;j<n;j++)w[v][k[j]]+=t.g[v][j];
    for(int h=0;h<n/3;h++)if(h!=k[v])num[v][w[v][h]]++;
    int *z=num[v];val+=(u[v]=P[w[v][k[v]]][z[1]][z[2]][z[3]]);
  }
 }
 double move(int i,int j,Tournament&t,bool apply=false){
   int x=p[i],y=p[j],a=i/3,b=j/3;
   if(a==b)return 0;
   double dv=0;
   for(int v=0;v<n;v++){
     int l=t.g[v][y]-t.g[v][x];int h=k[v];
     if(!l&&v!=x&&v!=y)continue;
     int aa=w[v][a],bb=w[v][b];int f=(v==x?b:v==y?a:h);
     int z[4];memcpy(z,num[v],sizeof z);
     z[aa]-=(a!=h);z[bb]-=(b!=h);z[aa+l]+=(a!=f);z[bb-l]+=(b!=f);
     int c=f==a?aa+l:f==b?bb-l:w[v][h];
     double nu=P[c][z[1]][z[2]][z[3]];dv+=nu-u[v];
     if(apply){
       u[v]=nu;memcpy(num[v],z,sizeof z);
       w[v][a]=aa+l;w[v][b]=bb-l;
     }
   }
   if(apply){val+=dv;swap(k[x],k[y]);swap(p[i],p[j]);}
   return dv;
 }
 double best(Tournament&t,int rounds){
  double best=1e9;
  for(int r=0;r<rounds;r++){
   init(t,r>0);
   for(int run=0;run<12;run++){
    bool update=false;
    for(int i=0;i<n;i++){
      double v=-1e-11;int pick=-1;
      for(int j=0;j<n;j++){double m=move(i,j,t);if(m<v){v=m;pick=j;}}
      if(pick>=0){move(i,pick,t,true);update=true;}
    }if(!update)break;
   }
   best=min(val,best);
   if(val<1e-9)return 0;
  }
  return best;
 }
};
int main(){
 pre();Tournament t,b; Partition p;
 for(n=9;n<=105;n+=6){
   double worst=-1;int a=0,c=0;
   for(int r=0;r<=7;r++)for(int k=1;k<=18;k+=2){
    t.random(k,r);
    double v=p.best(t,1);
    if(v>worst){double u=p.best(t,3);if(u>worst){b=t;worst=u;a=r;c=k;}}
   }
   printf("n %d: %.8f kind=%d k=%d\n",n,worst,a,c);b.print();fflush(stdout);
 }
}
