#include <algorithm>
#include <cmath>
#include <cstdio>
#include <vector>
#include <random>
#include <cstdlib>
using namespace std;
struct Grid {
 vector<double> pos;
 double r,h,e,dx,dy,c;
 int N,R,q,W;
 vector<double> diag,mat,x,y,p,l;
 int top;
 vector<int> f,g;
 vector<double> a,b;
 Grid(double r,int R,int q,double e):r(r),e(e),R(R),q(q){
  for(int i=-R-10;i<=R+10;i++){
    pos.push_back(i+.5);
    for(int j=-q-1;j<=q;j++){
     double z=(1+r)*.5;
     pos.push_back(z+j*r+i);pos.push_back(z+j+i*r);
    }
  }
  sort(pos.begin(),pos.end());
  auto f0=lower_bound(pos.begin(),pos.end(),-R);
  auto f1=upper_bound(pos.begin(),pos.end(),R);
  vector<double> pp;
  for(auto i=f0;i!=f1;i++)if(pp.empty()||*i-pp.back()>1e-8)pp.push_back(*i);
  pos.swap(pp);
  N=pos.size();W=2;
  for(int i=0,j=0;i<N;i++){
   while(pos[i]-pos[j]>r+1.0000001)++j;
   W=max(W,i-j+1);
  }
  W+=2; q=0;this->q=0;
  p.resize(N);x.resize(N);y.resize(N);l.resize(N);diag.resize(N);mat.resize(N*(W+1));
  dx=2*(1+2*(e*e-1)/r);
  dy=2*(e*e+(1-e)*(1-e));
  c=4*e*(1+2*(e-1)/r)/sqrt(r);
  for(int i=0;i<N;i++){
   double *u=&mat[i*(W+1)];
   for(int j=max(0,i-W);j<=i;j++){
    double d=pos[i]-pos[j];
    double z=dx*max(0.,1-d)+dy*max(0.,r-d);
    double *v=&mat[j*(W+1)];
    for(int k=max(0,i-W);k<j;k++)z-=u[i-k]*v[j-k];
    if(j==i){
     if(z<=0){printf("error %d %g\n",i,z);exit(1);}
     diag[i]=1/sqrt(z);
    }else u[i-j]=z*diag[j];
   }
  }
  top=int(ceil((R+(r+1)*.5)/r))+1;
  auto write=[&](double t,vector<int>&s,vector<double>&vals){
    int k=lower_bound(pos.begin(),pos.end(),t-(r+1)*.5-1e-9)-pos.begin();
    s.push_back(k);
    for(int j=0;j<W+q+1;j++){
     int i=k+j;double d=i<0||i>=N?0:abs(pos[i]-t);
     vals.push_back(i<0||i>=N?0:max(0.,min(1.,(r+1)*.5-d)));
    }
  };
  for(int d=-top;d<=top;d++){write(d,f,a);write(r*d,g,b);}
 }
 void prod(const vector<double>&x,vector<double>&y){
  fill(y.begin(),y.end(),0.);
  int w=W+q+1;
  for(int d=0;d<=2*top;d++){
   double X=0,Y=0;int i=f[d],j=g[d];
   for(int k=max(0,-i);k<min(w,N-i);k++)X+=x[i+k]*a[d*w+k];
   for(int k=max(0,-j);k<min(w,N-j);k++)Y+=x[j+k]*b[d*w+k];
   X*=c;Y*=c;
   for(int k=max(0,-i);k<min(w,N-i);k++)y[i+k]+=Y*a[d*w+k];
   for(int k=max(0,-j);k<min(w,N-j);k++)y[j+k]+=X*b[d*w+k];
  }
 }
 void low(vector<double>&x){
  for(int i=0;i<N;i++){double *u=&mat[i*(W+1)];double v=x[i];for(int k=1;k<=min(W,i);k++)v-=u[k]*x[i-k];x[i]=v*diag[i];}
 }
 void hi(vector<double>&x){
  for(int i=N-1;i>=0;i--){double *u=&mat[i*(W+1)];double v=x[i]*diag[i];x[i]=v;for(int k=1;k<=min(W,i);k++)x[i-k]-=u[k]*v;}
 }
 double dot(const vector<double>&x,const vector<double>&y){
  double s=0;for(int i=0;i<N;i++)s+=x[i]*y[i];return s;
 }
 double best(int it){
  for(int i=0;i<N;i++)x[i]=1/sqrt(1.+abs(pos[i]));
  double aold=0,bold=0;
  // Lanczos and estimate largest eigenvalue by Sturm bisection.
  vector<double> di,off; vector<vector<double>> basis;
  double z=sqrt(dot(x,x));for(double&v:x)v/=z;
  for(int k=0;k<it;k++){
   basis.push_back(x);l=x;hi(l);prod(l,y);low(y);
   double u=dot(x,y);
   for(int i=0;i<N;i++)y[i]-=u*x[i]+bold*p[i];
   di.push_back(u);double m=sqrt(dot(y,y));
   off.push_back(bold*bold);bold=m;
   if(m<1e-14)break;
   p.swap(x);x.swap(y);
   for(double&v:x)v/=m;
  }
  double lo=0,up=10;
  for(int t=0;t<55;t++){
   double mid=(lo+up)*.5;double last=1;
   for(int i=0;i<(int)di.size();i++){last=mid-di[i]-off[i]/last;if(last<=0)break;}
   if(last>0)up=mid;else lo=mid;
  }
  // shifted inverse iteration on the Ritz matrix
  int n=di.size();vector<double> piv(n),v(n);
  for(int j=0;j<n;j++){
   piv[j]=up+1.e-8-di[j]-(j?off[j]/piv[j-1]:0);
   v[j]=j?sqrt(off[j])*v[j-1]/piv[j-1]:1;
  }
  for(int j=n-1;j>=0;j--)v[j]=(v[j]+(j+1<n?sqrt(off[j+1])*v[j+1]:0))/piv[j];
  x.assign(N,0);
  for(int j=0;j<n;j++)for(int i=0;i<N;i++)x[i]+=basis[j][i]*v[j];
  hi(x);double mx=0;
  for(int i=0;i<N;i++)mx=max(mx,abs(x[i]));for(double&z:x)z/=mx;
  return lo;
 }
};

int main(int argc,char**argv){
 double r,e;int R,q;
 while(scanf("%lf%d%d%lf",&r,&R,&q,&e)==4){
  Grid Z(r,R,q,e);
  double val=Z.best(60);
  fprintf(stderr,"%.6f %d %d %.3f %.8f %d\n",r,R,q,e,val,Z.N);fflush(stderr);
  if(val<.9998)continue;
  printf("GRID %.8f %d %d %.8f %.10f\n",r,R,q,e,val);
  for(int i=0;i<Z.N;i++){
   if(abs(Z.x[i])<1e-8)continue;
   double p=Z.pos[i];
   int aa=0,bb=0;
   auto tryone=[&](int a,int b){if(abs(2*p-a-b*r)<1.e-7&&(aa==0&&bb==0||abs(b)<abs(bb)))aa=a,bb=b;};
   tryone(round(2*p),0);
   for(int j=-q-1;j<=q;j++){
    int k=2*j+1;tryone(round(2*p-k*r),k);tryone(k,round((2*p-k)/r));
   }
   if(aa==0&&bb==0){fprintf(stderr,"bad center %g\n",p);return 2;}
   printf("%d %d %.10g\n",aa,bb,Z.x[i]);
  }
  fflush(stdout);
 }
}
