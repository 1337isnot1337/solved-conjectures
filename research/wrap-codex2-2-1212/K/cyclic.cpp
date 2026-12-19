#include <algorithm>
#include <cmath>
#include <vector>
#include <random>
#include <cstring>
#include <cstdio>
#include <cstdlib>
// Orthogonal projection to the active cone by damped least squares.
// Points are the two rotation orbits and a single constant vector at the origin.
using namespace std;
constexpr int L=96;
mt19937_64 rng(5416713134ull);
struct cyclic{
 int n,m,p,sym;
 double J[L][L],A[L][L],v[L],err[L],z[L],dx[L],x[L],y[L],sol[L],best=1e100;
 void init(int N){
  n=N;m=n*2;p=2+2*(n/2)+n;best=1e100;
 }
 void printsol(){
  printf("%d %.14g",n,best);for(int i=0;i<m;i++)printf(" %.14g",sol[i]);printf("\n");fflush(stdout);
 }
 double residual(double*x,bool jac){
  int row=0;
  double val=0;
  auto add=[&](int a,int b,int h){
    double f=-1;
    if(jac)memset(J[row],0,sizeof(double)*m);
    for(int i=0;i<n;i++){
      int k=a+i,j=b+((h+i)%n);
      double d=x[k]-(b<0?0:x[j]);
      f+=abs(d);
      if(jac){
        int s=(d>0)-(d<0);
        J[row][k]+=s;if(b>=0)J[row][j]-=s;
      }
    }
    if(jac)err[row]=f;
    val+=f*f; row++;
  };
  for(int i=0;i<m;i+=n){
    add(i,-1,0);for(int h=1;h<=n/2;h++)add(i,i,h);
  }
  for(int h=0;h<n;h++)add(0,n,h);
  return val;
 }
 double solve(double reg){
  for(int i=0;i<m;i++){
    double s=0;
    for(int h=0;h<p;h++)s-=J[h][i]*err[h];
    v[i]=s;
    for(int j=0;j<=i;j++){
      double k=i==j?reg:0;
      for(int h=0;h<p;h++)k+=J[h][i]*J[h][j];
      for(int h=0;h<j;h++)k-=A[i][h]*A[j][h];
      A[i][j]=(i==j?sqrt(max(k,1e-18)):k/A[j][j]);
    }
    for(int j=0;j<i;j++)s-=A[i][j]*z[j];
    z[i]=s/A[i][i];
  }
  double delta=0;
  for(int i=m-1;i>=0;i--){
    double s=z[i];for(int j=i+1;j<m;j++)s-=A[j][i]*dx[j];
    delta+=v[i]*(dx[i]=s/A[i][i]);
  }
  return delta;
 }
 void consider(double val){
   if(val<best){
     best=val;memcpy(sol,x,sizeof(double)*m);
     if(val<1e-20){printsol();exit(0);}
   }
 }
 void optimize(int times){
   double last=100,reg=.05;
   for(int i=0;i<times;i++){
    double val=residual(x,true);consider(val);
    double delta=solve(reg);
    if(delta<1e-22)return;
    double step=1;
    bool ok=false;
    for(int trial=0;trial<9;trial++){
      for(int j=0;j<m;j++)y[j]=x[j]+step*dx[j];
      double fy=residual(y,false);
      if(fy<val){
        ok=true;memcpy(x,y,sizeof(double)*m);consider(fy);
        if(step==1)reg=max(1e-10,reg*.12);else if(step<.2)reg*=4;
        break;
      }
      step*=.5;
    }
    if(!ok)reg*=10;
    if(reg>1e5||abs(last-val)<1e-15*val&&reg>1000)return;
    last=val;
   }
 }
 void run(int T){
   normal_distribution<double> d(0.,1.);
   for(int i=0;i<T;i++){
    if(i%5==0&&i){
      double amp=1./pow(10.,1.+(rng()%20)/10.)/sqrt(n);
      for(int j=0;j<m;j++)x[j]=sol[j]+amp*d(rng);
    }else{
      for(int j=0;j<m;j++)x[j]=(.7+0.9*d(rng))/n;
      if(i%3==0){for(int j=0;j<m;j++)x[j]=abs(x[j]);}
      if(i%7==0){
        for(int j=0;j<m;j++)x[j]=d(rng)*.05/n;
        x[0]+=0.5;x[n]-=.5;
      }
    }
    optimize(50);
   }
   printsol();
 }
};
int main(){cyclic c;for(int n:{7,9,11,13,15,17,19,21,23,25,27,29,31,33,35,37,39,41}){c.init(n);c.run(8000/n);}}
