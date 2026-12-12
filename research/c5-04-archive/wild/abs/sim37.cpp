#include <array>
#include <bit>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <algorithm>
#include <numeric>
#include <cassert>
using namespace std;
constexpr int n=37,t=12,V=14,all=(1<<t)-1,X=1<<12,Z=1<<13;
using L=array<int,n>;
int M[n][38];
void init(int style){
 for(int c=0;c<n;c++)for(int i=0;i<=n;i++){
   if(style==0) M[c][i]=i==c?n:i==n?c:(2*c+n-i)%n;
   else {
    int a=i%19,d=i/19;
    if(c<19) M[c][i]=a==c?a+19*(1-d):(2*c+19-a)%19+19*d;
    else M[c][i]=(a+(1-2*d)*(c-18)+19)%19+19*(1-d);
   }
 }
 for(int i=0;i<=n;i++){
  array<int,38> used={};used[i]++;
  for(int c=0;c<n;c++){assert(M[c][M[c][i]]==i);assert(!used[M[c][i]]++);}
 }
}
struct Record {int h=0,win=0,delta=0,act=0,neg=0,pos=0,both=0,B=0,res=0;};
Record measure(const L &p){
 int bl[38];for(int i=0;i<n;i++)bl[p[i]]=i/3;bl[n]=13;
 int edge[n][V]={};
 Record v;
 int ee[n],d[n],far[n],cand=all,excluded=0;
 for(int c=0;c<n;c++){
  int *r=edge[c];
  for(int i=0;i<=n;i++)r[bl[i]]|=1<<bl[M[c][i]];
  int rem=(1<<V)-1,k=0,source=0;
  while(rem){
   int front=rem&-rem,part=front;
   while(front){
    int i=countr_zero(unsigned(front)); front&=front-1;
    front|=r[i]&~part; part|=r[i];
   }
   rem&=~part;
   if((part&Z) && !(part&X) && popcount(unsigned(part&all))==1){v.h=1;return v;}
   if(part&X)source=part&all;
   k++;
  }
  int a=popcount(unsigned(source));
  bool special=M[c][n]==p[n-1];
  d[c]=special?2*(k-2):k-1;
  ee[c]=!special&&k==2&&a<=3;
  if(ee[c]){d[c]=0;excluded|=source;}
  if(k>2)cand=0;
  else if(k==2)cand&=all^source;
  v.delta+=d[c];
  far[c]=!special&&k==2?all^source:0;
 }
 v.win=!!cand;
 if(!v.win&&v.delta<2)v.B=v.res=2-v.delta;
 for(int c=0;c<n;c++)if(popcount(unsigned(far[c]))==2){
  int S=far[c];bool active=true;
  for(int j=0;j<n&&active;j++){
    int part=S|X,q=part;
    while(q){
     int i=countr_zero(unsigned(q));q&=q-1;
     q|=edge[j][i]&~part;part|=edge[j][i];
    }
    if(part!=all+X+Z)active=false;
  }
  if(!active)continue;
  v.act++;v.neg+=!(S&excluded);v.pos+=((S&excluded)==S);
  if(v.delta==1&&!v.win)v.res=0;
 }
 assert(v.act<=v.delta);
 assert(6*v.win>=6-3*v.delta-3*v.res-3*v.pos+v.neg);
 return v;
}
int main(int argc,char**argv){
 int N=atoi(argv[1]);mt19937 g(57108);
 for(int mode=0;mode<=1;mode++){
  init(mode);L p;iota(p.begin(),p.end(),0);
  long long z=0,win=0,d=0,b=0,a=0,p1=0,n0=0,y=0;
  for(int test=0;test<N;test++){
   shuffle(p.begin(),p.end(),g);auto r=measure(p);
   if(r.h)continue;
   z++;win+=r.win;d+=r.delta;b+=r.B;a+=r.act;p1+=r.pos;n0+=r.neg;y+=r.res;
  }
  printf("mode %d N %d Z %lld win %lld D %lld B %lld residual %lld active %lld both %lld neither %lld gain %.6f\n",mode,N,z,win,d,b,y,a,p1,n0,double(3*b-3*y-3*p1+n0)/(3*N));fflush(stdout);
 }
}
