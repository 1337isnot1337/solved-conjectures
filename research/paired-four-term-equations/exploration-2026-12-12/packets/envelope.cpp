#include <cstdio>
#include <cmath>
#include <algorithm>
#include <vector>
using namespace std;
int main(int argc,char**argv){
 int M=atoi(argv[1]);
 for(double rr=atof(argv[2]);rr<=atof(argv[3])+1e-8;rr+=atof(argv[4])){
  int n=round(rr*M);double r=n*1./M;
  for(double t:{.2,.4,.6}){
   vector<double> d(n),x(n,1.),y(n);
   for(int i=0;i<n;i++) d[i]=1/(2*t+2*r-(i>=M?r*r*d[i-M]:0));
   for(int it=0;it<=50;it++){
    fill(y.begin(),y.end(),0.);
    for(int i=0;i<n;i++){
     int j=i*M/n;
     int h=min(M,(j+1)*n-i*M);
     y[i]+=x[j]*h;y[j]+=x[i]*h;
     if(h<M){y[i]+=x[j+1]*(M-h);y[j+1]+=x[i]*(M-h);}
    }
    for(int i=0;i<n/2;i++)y[i]=y[n-i-1]=(y[i]+y[n-i-1])*.5;
    for(int i=M;i<n;i++)y[i]+=r*d[i-M]*y[i-M];
    for(int i=n-1;i>=0;i--)y[i]=(y[i]+(i+M<n?r*y[i+M]:0))*d[i];
    double q=*max_element(y.begin(),y.end());
    for(int i=0;i<n;i++)x[i]=y[i]/q;
    if(it==50){
     printf("%.4f %.2f %.9f %.9f",r,t,4*q/M/sqrt(r),4*sqrt(r)*.9*(1-.2/r)/(t*(r-.38)+.82*r));
     if(argc>5){for(int i=0;i<n/2;i+=max(1,n/50))printf(" %.3f",x[i]);}
     puts("");fflush(stdout);
    }
   }
  }
 }
}
