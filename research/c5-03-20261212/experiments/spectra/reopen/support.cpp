#include <algorithm>
#include <vector>
#include <cmath>
#include <cstdio>
#include <cstdlib>
using namespace std;
const double cs[]={1.,.99,.98,.96,.94,.92,.9,.85,.80,.75,.70,.65,.60,1.05,1.1,1.15,1.2};
const int m=sizeof(cs)/sizeof(double);
int depth;
double q,r,p[50];
struct choice {double x,w;int mask,n,code;};
vector<choice> rules[m];
vector<double> grow(const vector<double> &v,double d) {
 vector<double> t(v.size()*2);
 int i=0,j=0,a=v.size();
 while(i<a||j<a){int k=i+j;
 if(j==a||(i<a&&v[i]-d<v[j]+d)){t[k]=v[i]-d;i++;}else{t[k]=v[j]+d;j++;}}
 return t;
}
void collect(int n,int s,const vector<double>& v,const vector<double>& w,int valid){
 if(n){
 int a=0;
 for(int k=0;k<m;++k){
  if(!(valid>>k&1))continue;
  double c=cs[k],bound=c*(1/p[n]-1);
  int z=lower_bound(v.begin(),v.end(),c/p[n]-1e-11)-v.begin();
  double gap=0;
  int start=v.size()/2;
  for(int i=max(start,1);i<=min(z,(int)v.size()-1);++i)gap=max(gap,(v[i]-v[i-1])*.5);
  if(max(gap,c/p[n]-v.back())<=r+1e-10)a|=1<<k;else continue;
  if(v.back()+1e-10<bound||gap>c+1e-10)continue;
  for(int j=w.size()/2;j<(int)w.size();++j)rules[k].push_back({w[j],p[n],s,n,j});
 }
 valid=a;
 }
 if(!valid||n==depth)return;
 vector<double> nv=v;for(auto&x:nv)x*=q;
 collect(n+1,s*2,grow(nv,1.),w,valid);
 collect(n+1,s*2+1,nv,grow(w,p[n+1]),valid);
}
double cover(const vector<choice>&v,double A,int show=0) {
 double end=0;int cnt=0;
 for(auto z:v){
  if(z.x-z.w*A>end+1e-9)break;
  if(z.x+z.w*A>end+1e-9){
   end=z.x+z.w*A;cnt++;
   if(show&&cnt<60)printf(" %.5f*%d/%d",z.x,z.n,z.mask);
  }
 }
 if(show)printf(" c%d\n",cnt);
 return end;
}
int main(int argc,char**argv){
 depth=atoi(argv[1]); int verbose=atoi(argv[2]);
 for(int i=3;i<argc;i++){
  q=atof(argv[i]);r=1/(q-1);p[0]=1;for(int j=1;j<=depth;j++)p[j]=p[j-1]/q;
  for(auto &v:rules)v.clear();collect(0,0,{0},{0},(1<<m)-1);
  printf("q %.8f ",q);
  for(int k=0;k<m;k++){
   auto&v=rules[k];double A=r;
   for(int iter=0;iter<120;iter++){
    sort(v.begin(),v.end(),[&](auto a,auto b){return a.x-a.w*A<b.x-b.w*A;});
    double y=cover(v,A);
    if(y<1e-5){A=0;break;}
    if(y>=A-1e-8)break;
    if(y>A*.99)y=A*.998;
    A=y;
   }
   printf(" %.2f:%.4f",cs[k],A);
   if(verbose&&A>.01){printf(" n%zu",v.size());cover(v,A,1);}
  }
  puts("");fflush(stdout);
 }
}
