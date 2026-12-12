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

struct Triple{Vec a,b,c;M P;int t;double R;};
map<Key,Triple> three;
void rank3(const Vec&a,const Vec&b,int d,double r){
 int q=norm2(a),m=dot(a,b);double q2=double(d)/q,u=7./3/r/r;
 M P=gram2(a,b);
 for(int s=q;s<=u+.25*(q+q2)+1e-5;s++)for(auto c:V[s]){
  int x=dot(a,c),y=q*dot(b,c)-m*x;
  if(2*abs(x)>q||2*abs(y)>d||q*s-x*x<d)continue;
  Vec z=mul(P,c);
  int t=dot(z,c);
  if(!t||t>d*u+.0001)continue;
  bool short1=false;
  for(int l:{-1,1}){
   int w=x+l*m;
   int n=lround(double(w)/q);
   int h=s+norm2(b)+2*l*dot(b,c)-2*n*w+n*n*q;
   if(h<q)short1=true;
  }
  if(short1||g3(a,b,c)>1)continue;
  M B;double R=0;
  for(int i=0;i<5;i++)for(int j=0;j<5;j++)B[i][j]=(P[i][j]*t-z[i]*z[j])/d;
  if(!admissible(B))continue;
  double q3=1.*t/d;
  double protect=(r*r-1/q3);
  R=max(0.,sqrt(max(0.,protect)));
  double R0=1;
  for(int i=0;i<5;i++){
   double avail=2./3-abs(a[i])/double(q)-abs(q*b[i]-m*a[i])/double(d)-abs(z[i])/double(t);
   R0=min(R0,avail/sqrt(1.*B[i][i]/t));
  }
  R=max(R,R0);
  if(R*R*max(.75*q3,2041./t)>1.000001)continue;
  Key key=canonical(B);
  if(three.count(key))three[key].R=max(R,three[key].R);
  else three[key]=Triple{a,b,c,B,t,R};
 }
}
using V3=array<int,3>;
using F3=array<double,3>;
struct Z3{
 int K=0;
 V3 N[10];double avail[10],cond[10],rhs[10],len[10];double cap=1;
 Z3(const Triple& r){
  auto [a,b,c,P,t,R]=r;
  V3 col[5];
  for(int i=0;i<5;i++){
   col[i]={a[i],b[i],c[i]};
   cap=min(cap,(2./3)/sqrt(P[i][i]/double(t)));
   for(int j=0;j<i;j++){
    auto x=col[i],y=col[j];
    V3 u{x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0]};
    int g=gcd(u[0],gcd(u[1],u[2]));if(!g)continue;
    for(int h:u)if(h){if(h<0)g=-g;break;}
    for(int&h:u)h/=g;
    if(find(N,N+K,u)==N+K)N[K++]=u;
   }
  }
  for(int i=0;i<K;i++){
   V3 n=N[i];len[i]=abs(n[0])+abs(n[1])+abs(n[2]);
   avail[i]=cond[i]=0.;
   for(int j=0;j<5;j++){
    auto x=col[j];int w=abs(x[0]*n[0]+x[1]*n[1]+x[2]*n[2]);
    avail[i]+=2.*w/3;cond[i]+=w*sqrt(P[j][j]/double(t));
   }
  }
 }
 bool cover(F3 y,double rad,int depth)const{
  bool center=false;
  for(int mask=0;mask<8;mask++){
   double x=y[0]-(mask&1?copysign(2.,y[0]):0),z=y[1]-(mask&2?copysign(2.,y[1]):0),w=y[2]-(mask&4?copysign(2.,y[2]):0);
   bool point=true,whole=true;
   for(int j=0;j<K;j++){
    V3 n=N[j];double slack=rhs[j]-abs(x*n[0]+z*n[1]+w*n[2]);
    if(slack<rad*len[j])whole=false;
    if(slack<0){point=false;break;}
   }
   if(whole)return true;
   if(point)center=true;
  }
  if(depth==0||!center)return false;
  double h=rad*.5;
  for(int m=0;m<8;m++)if(!cover({y[0]+(m&1?h:-h),y[1]+(m&2?h:-h),y[2]+(m&4?h:-h)},h,depth-1))return false;
  return true;
 }
 bool test(double R,int depth){
  if(R>=cap)return false;
  for(int i=0;i<K;i++){
   rhs[i]=avail[i]-R*cond[i]-1e-9;
   if(rhs[i]<1.)return false;
  }
  for(int m=0;m<4;m++)if(!cover({.5,m&1?.5:-.5,m&2?.5:-.5},.5,depth-1))return false;
  return true;
 }
};
int main(){
 V.resize(64);generate({},0,63,false);
 FILE* f=fopen("prefix2","r");int rows=0;
 while(true){
  Vec a,b;int d;double r;
  if(fscanf(f,"%d",&a[0])!=1)break;
  for(int i=1;i<5;i++)assert(fscanf(f,"%d",&a[i])==1);
  for(int& x:b)assert(fscanf(f,"%d",&x)==1);
  assert(fscanf(f,"%lf%d",&r,&d)==2);
  rank3(a,b,d,r);
  if(++rows%50==0)printf("row %d triples %zu CPU %.3f\n",rows,three.size(),clock()/1e6);
 }
 fclose(f);
 printf("total %zu CPU %.3f\n",three.size(),clock()/1e6);fflush(stdout);
 map<int,int> remain;long long cand=0;int srv=0,fail=0,seen=0;
 FILE*g=fopen("prefix3","w");
 for(auto&[key,r]:three){
  auto [a,b,c,P,t,R]=r;int d=norm2(a)*norm2(b)-dot(a,b)*dot(a,b);
  double mx=1/sqrt(max(.75*t/d,2041./t));
  Z3 z(r);
  if(z.test(mx,5))continue;
  R=max(R,0.);
  for(double w=mx;w>R&&w>.046;w*=.8){
   if(z.test(w,6)){R=w;break;}
  }
  if(R<=.046){
   if(++fail<8){printf("fail ");print(a);print(b);print(c);printf("T %d R %g\n",t,R);}
   continue;
  }
  srv++;double B2=t/R/R;
  cand+=1.57*B2/sqrt(t);remain[(int)(sqrt(B2)/20)]++;
  for(Vec v:{a,b,c})for(int h:v)fprintf(g,"%d ",h);
  fprintf(g,"%.10f %d %.2f\n",R,t,B2);
  if(++seen%1000==0){printf("progress %d %lld CPU %.3f\n",seen,cand,clock()/1e6);fflush(stdout);}
 }
 fclose(g);
 printf("survivors %d est %lld failed %d CPU %.3f\n",srv,cand,fail,clock()/1e6);
 for(auto[x,n]:remain)printf("%d %d\n",x,n);
}
