#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
using namespace std;
int p,mask,n,back;
template<typename T>
T anchor(T q){
 T t=1/q, z=1, a=0;
 for(int k=0;k<p;++k){ z*=t; a+=z; if((mask>>k)&1)z=-z;}
 return a/(1-z);
}
template<typename T>
T path(T q){
 T v=anchor(q), y=q*v+1, b=v;
 for(int i=0;i<n;++i){if(i==back)b=y;y=abs(q*y-1);}
 return y-b;
}
bool valid(double q){
 double start=anchor(q),y=start;
 if(start< -1e-10|| start>1/(q+1)+1.e-10)return false;
 for(int k=0;k<p;++k){
  double z=q*y-1;
  if(((mask>>k)&1)? z>1e-9:z<-1e-9) return false;
  y=fabs(z);
  if(y<start-1.e-9)return false;
 }
 return true;
}
long double seen[1000];
int filter(long double q,int stop, long double err){
 long double c=(1/(q-1)-1)/q;
 seen[0]=anchor(q);int sz=1;
 for(int i=0;i<sz;++i){
  long double x=seen[i],y=q*x;
  for(int k=0;k<(x<c-err?2:1);++k){
   long double a=k==0?abs(y-1):y+1;
   int j=0;for(;j<sz;++j)if(abs(a-seen[j])<err)break;
   if(j==sz)seen[sz++]=a;
   if(sz>stop)return 0;
  }
 }
 return sz;
}
void scan(int steps){
 double a=sqrt(2.)+1e-10,b=(sqrt(5.)+1)/2.-1e-10;
 double prev=a,z=path(a);
 for(int i=1;i<=steps;++i){
  double u=a+(b-a)*i/steps;
  double f=path(u);
  if((f<0)!=(z<0) && valid((u+prev)/2)){
    long double l=prev,r=u;
    for(int j=0;j<55;++j){
     long double m=(l+r)/2;
     if((path(m)<0)==(z<0))l=m;else r=m;
    }
    long double q=(l+r)/2;
    if(valid(q)){
      int found=filter(q,50,2.e-9);
      if(found)printf("%.17Lf %.11Lf %d %d %d %d %d\n",q,anchor(q),p,mask,n,back,found);
    }
  }
  z=f;prev=u;
 }
}
int main(int argc,char** argv){
 int maxp=atoi(argv[1]);n=atoi(argv[2]);back=atoi(argv[3]);
 for(p=1;p<=maxp;p++) for(mask=1;mask<(1<<p);mask+=2){
  int v=0;
  for(int j=0; j<512 && !v; ++j)v=valid(1.414214+j*0.203819/511);
  if(v)scan(ceil(6*pow(1.61804,n)));
 }
}
