#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using Vec=array<int,5>;
using M=array<Vec,5>;
using Key=array<int,15>;
int dot(const Vec& a,const Vec& b){int s=0;for(int i=0;i<5;i++)s+=a[i]*b[i];return s;}
int norm2(const Vec& a){return dot(a,a);}
int gcdvec(const Vec& a){int g=0;for(int x:a)g=gcd(g,x);return g;}
vector<vector<Vec>> V;
void gen(Vec v,int i,int r){
 if(!i){if(gcdvec(v)==1)V[norm2(v)].push_back(v);return;}
 for(int x=0;x*x<=r;x++){v[i-1]=x;gen(v,i-1,r-x*x);if(x && norm2(v)>x*x){v[i-1]=-x;gen(v,i-1,r-x*x);}}
}
void generate(Vec v,int i,int rem,bool nz){
 if(i==5){if(gcdvec(v)==1)V[norm2(v)].push_back(v);return;}
 for(int x=0;x*x<=rem;x++){
  v[i]=x;generate(v,i+1,rem-x*x,nz||x);
  if(x&&nz){v[i]=-x;generate(v,i+1,rem-x*x,true);}
 }
}
M gram2(const Vec& a,const Vec& b){
 int q=norm2(a),r=norm2(b),m=dot(a,b),d=q*r-m*m;
 M P;
 for(int i=0;i<5;i++)for(int j=0;j<5;j++)P[i][j]=d*(i==j)-a[i]*(r*a[j]-m*b[j])-b[i]*(q*b[j]-m*a[j]);
 return P;
}
Vec mul(const M&P,const Vec& v){
 Vec u;for(int i=0;i<5;i++)u[i]=dot(P[i],v);return u;
}
bool admissible(const M&P){
 for(int i=0;i<5;i++){
  if(!P[i][i])return false;
  for(int j=0;j<i;j++)if(P[i][i]+P[j][j]==2*abs(P[i][j]))return false;
 }
 return true;
}
Key canonical(const M&P){
 Vec perm{0,1,2,3,4};
 auto cmp=[&](int i,int j){return P[i][i]<P[j][j];};
 sort(perm.begin(),perm.end(),[&](int i,int j){return cmp(i,j)||(!cmp(j,i)&&i<j);});
 Key best;best.fill(1000000000);
 do{
  Vec sgn{};Key t;int k=0;
  // Rebuild signs along a spanning forest rooted in permutation order.
  for(int v:perm)if(!sgn[v]){
   sgn[v]=1;Vec todo{v};int end=1;
   for(int l=0;l<end;l++){
    int i=todo[l];
    for(int j:perm)if(P[i][j]&&!sgn[j]){
     sgn[j]=sgn[i]*(P[i][j]>0?1:-1);todo[end++]=j;
    }
   }
  }
  for(int i=0;i<5;i++)for(int j=0;j<=i;j++)t[k++]=P[perm[i]][perm[j]]*sgn[perm[i]]*sgn[perm[j]];
  best=min(t,best);
 }while(next_permutation(perm.begin(),perm.end(),[&](int i,int j){return cmp(i,j)||(!cmp(j,i)&&i<j);})&&is_sorted(perm.begin(),perm.end(),cmp));
 return best;
}
int g2(const Vec&a,const Vec&b){
 int g=0;for(int i=0;i<5;i++)for(int j=0;j<i;j++)g=gcd(g,a[i]*b[j]-a[j]*b[i]);return g;
}
int g3(const Vec&a,const Vec&b,const Vec&c){
 int g=0;for(int i=0;i<5;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){
  int z=a[i]*(b[j]*c[k]-b[k]*c[j])+a[j]*(b[k]*c[i]-b[i]*c[k])+a[k]*(b[i]*c[j]-b[j]*c[i]);
  g=gcd(g,z);if(g==1)return 1;
 }return g;
}
// Residual radius R, in units of twice the sup distance.
double r1(const Vec& a){
 int q=norm2(a);double x=-1,y=0,r=1;
 for(int t:a){
  double e=sqrt(1.-1.*t*t/q);
  r=min(r,(2./3)/e);x+=2.*abs(t)/3;y+=abs(t)*e;
 }
 return min(r,x/y);
}
double rgs(const Vec&a,const Vec&b,const M& P){
 int q=norm2(a),d=q*norm2(b)-dot(a,b)*dot(a,b);
 double R=1;
 for(int i=0;i<5;i++){
  double x=2./3-abs(a[i])/double(q)-abs(q*b[i]-dot(a,b)*a[i])/double(d);
  R=min(R,x/sqrt(P[i][i]/double(d)));
 }
 return R;
}
struct Edge{
 int u,v;
 double s,t;
};
double r2(const Vec&a,const Vec&b,const M&P,int T){
 int q=norm2(a),d=q*norm2(b)-dot(a,b)*dot(a,b);
 double R=1;
 Edge E[5];int k=0;
 for(int i=0;i<5;i++){
  R=min(R,(2./3)/sqrt(P[i][i]/double(d)));
  if(a[i]==0&&b[i]==0)continue;
  Edge e{b[i],-a[i],0,0};
  for(int j=0;j<5;j++){
   int w=abs(e.u*a[j]+e.v*b[j]);e.s+=2.*w/3;e.t+=w*sqrt(P[j][j]/double(d));
  }
  e.s-=(abs(e.u)+abs(e.v))/double(T);
  E[k++]=e;
 }
 for(int i=0;i<T/2;i++)for(int j=0;j<T;j++){
  double best=-1;
  for(int n=0;n<3;n++)for(int m=0;m<3;m++){
   double x=(2.*i+1)/T-1+2*(n==1?1:n==2?-1:0);
   double y=(2.*j+1)/T-1+2*(m==1?1:m==2?-1:0);
   double cur=R;
   for(int l=0;l<k;l++){
    Edge e=E[l];cur=min(cur,(e.s-abs(e.u*x+e.v*y))/e.t);
   }
   best=max(best,cur);
   if(best>=R)break;
  }
  R=best;
 }
 return R;
}
void print(const Vec& a){for(int j:a)printf("%d ",j);}
struct Prefix{Vec a,b;int d;double r;};
map<Key,Prefix> two;
void roots(){
 for(int q1=3;q1<=14;q1++){
  for(auto a:V[q1])if(a[0]>=0&&is_sorted(a.begin(),a.end())){
   int count=0;double u2=37./9/pow(r1(a),2);
   if(.75*q1>u2+1e-6)continue;
   for(int s=q1;s<=u2+.25*q1+1e-6;s++)for(auto b:V[s]){
    int t=dot(a,b),d=q1*s-t*t;
    if(2*abs(t)>q1||d>q1*u2+.000001||g2(a,b)!=1)continue;
    M p=gram2(a,b);if(!admissible(p))continue;
    Key key=canonical(p);
    double R=rgs(a,b,p);
    if(3.*d*R*R>.000001+4.*q1*7/3 && R>0)continue;
    if(two.count(key)){two[key].r=max(two[key].r,R);continue;}
    two[key]=Prefix{a,b,d,R};count++;
   }
   print(a);printf(" q%d u2 %.2f count %d total %zu CPU %.2f\n",q1,u2,count,two.size(),clock()/1e6);
  }
 }
}
int main(int argc,char**argv){
 V.resize(136);generate({},0,135,false);roots();
 int survivors=0;long long visits=0;
 map<int,int> bounds;
 FILE*F=fopen("prefix2","w");
 for(auto&[key,rec]:two){
  auto [a,b,d,R]=rec;
  int q1=norm2(a);double q2=1.*d/q1;
  M p=gram2(a,b);
  for(int T:{4,8,16,32,64}){
   if(R>0&&7./3/R/R<.75*q2-1e-6)break;
   if(T>16&&R>.4)break;
   R=max(R,r2(a,b,p,T));
  }
  if(R<.149){print(a);print(b);printf("failed %g\n",R);continue;}
  double u3=7./3/R/R;
  if(.75*q2>u3+1e-6)continue;
  survivors++;bounds[int(u3)]++;
  for(int s=1;s<=u3+.25*(q1+q2)+1e-6;s++)visits+=V[s].size();
  for(int i:a)fprintf(F,"%d ",i);for(int i:b)fprintf(F,"%d ",i);fprintf(F,"%.10f %d\n",R,d);
 }
 fclose(F);printf("survivors %d visits %lld CPU %.2f\n",survivors,visits,clock()/1e6);
 for(auto [x,n]:bounds)printf("%d %d\n",x,n);
}
