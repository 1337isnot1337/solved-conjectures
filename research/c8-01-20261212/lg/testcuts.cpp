#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <algorithm>
long long leaves=0,nextra=0;
int maxleft=0;
using namespace std;
int main(int argc, char **argv){
int mx=atoi(argv[1]);int kMax=0, dmax=0;int seen[20]={0},dims[10]={0};
for(int d=280;d<=mx;d++){
 double s=sqrt(d), coef=2*s;
 for(int z=ceil(.236*d);z<=.5*d+10;z++){
  double M=(z-sqrt(z*z-4.*(d-1)))/2;
  // M larger than d/z if z<d
  double x=z*1.*z/d-2;
  int rr=min(int(d/2),int((sqrt(z*z+4.*z*d)-z)/2+1e-9));
  if(x>(rr-z+9)/2.+coef)continue;
  // g integer
  for(int g=0;g<=9;g++){
   int r0=max(z-g,int(((g+2.-z)*(d+z-2.)+2.*d*(d+2-z))/(3*d+2.-z)));
   r0=max(r0,(d+3-z)/2);
   if(rr<r0||x>(rr-z+g)/2.+coef)continue;
   double w0=(g*(d+z)+r0+z)*1./(2*d-r0+z);
   double w1=(g*(d+z)+rr+z)*1./(2*d-rr+z);
   if(w0>M+1e-8)continue;
   int b2max=min((rr-z+g)/2,int((d-1-w0*(z-M))/(1+w0)+1e-8));
   int b2min=max(0,int((d-1-w1*(z-1))/(1+w1)-1e-8));
   if(b2max<b2min)continue;
   auto good=[&](double x,int A,int B){
     if(x<=B+coef)return true;
     return x<=A+d*1./(z-2)+2*d/(x-B+sqrt((x-B)*(x-B)-4*d))+1e-8;
   };
   if(!good(x,(rr-z+g)/2,b2max))continue;
   if((1.-(rr-z+g+2)*.5/d)*(1.-(b2min+1.)/d)*(d+z-2.)/(d-rr)+1./(d-2)<=2.-1e-8)continue;
   nextra+=rr-r0+1;
   for(int r=r0;r<=rr;r++){
    if((r-z+g)%2)continue;
    int A=(r-z+g)/2,c=d-r,b=r+z-2,T=z-2;
    if(A<0||b<=c||A>d-1-b)continue;
    double w=(g*(d+z)+r+z)*1./(2*d-r+z);
    if(w>M+1e-8)continue;
    int maxB=min(A,int(floor((d-1-w*(z-M))/(1+w)+1e-8)));
    int minB=max(0,int(ceil((d-1-w*(z-(d-1.-A)/(z+A-1)))/(1+w)-1e-8)));
    if(maxB<minB || !good(x,A,maxB))continue;
    if((1.-(A+1.)/d)*(1.-(minB+1.)/d)*(d+z-2.)/(d-r)+1./(d-2)<=2.-1e-8)continue;
    for(int B=minB;B<=maxB;B++){
      if(!good(x,A,B))continue;
      double v=z+B-(d-1.-B)/w;
      if(v< (d-1.-B)/(z+B-1)-1e-7||v>M+1e-7)continue;
      if((1.-(A+1.)/d)*(1.-(B+1.)/d)*(d+z-2.)/(d-r)+1./(d-2)<=2.-1e-8)continue;
      double slack=d*log((1.-(A+1.)/d)*(1.-(B+1.)/d)*(d+z-2.)/(d-r)/(2.-1./(d-2)));
      int maxC=min(B,int(floor((d-1-v*(z-M))/(1+v)+1e-7)));
      int minC=max(0,int(ceil((d-1-v*(z-(d-1.-B)/(z+B-1)))/(1+v)-1e-7)));
      if(fabs(v-d*1./z)>1e-7 &&(maxC<minC||minC+1>slack+1e-8))continue;
      dmax=d;leaves++;seen[g]++;maxleft=max(maxleft,int(slack));
      dims[min(d/250,9)]++;
      if(leaves<5||d>1800)printf("%d z%d r%d g%d a%d b%d t%.2lf v%.4lf c %d..%d\n",d,z,r,g,A,B,slack,v,minC,maxC);
    }
   }
  }
 }
}
printf("dmax %d leaves %lld tested %lld maxleft %d\n",dmax,leaves,nextra,maxleft);
for(int i=0;i<10;i++)printf("%d : %d %d\n",i,seen[i],dims[i]);
}
