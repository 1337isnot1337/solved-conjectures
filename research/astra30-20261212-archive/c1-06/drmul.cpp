#include <iostream>
#include <algorithm>
#include <numeric>
using namespace std;
using L=long long;
using I=__int128;
int main(int argc,char**argv){
 L test=0;
 L limit=stoi(argv[1]);
 for(L d=3;d<limit;d++){
  for(L u=2;u<=d/2;u++)for(L h=1;h<=d-u && h<=d/3+1;h++){
    if(d*(h-1)%2 || d*(d-h)%u)continue;
    L k=d*(d-h)/u;
    for(L c=(d+1)/2;c<d;c++){
      L step=c/gcd(c,k);
      L low=max(c, ( (506*d*d-(1+d+k)*u*225)*c+225*k*u-1)/(225*k*u));
      for(L b=(low+step-1)/step*step;b<=d-u;b+=step){
         L g=k*b/c,n=1+d+k+g;
         if(n*d%2 || n*k%2 || n*g%2 || n*d*(h-1)%6)continue;
         test++;
         L t=b+c-d,A=1-h+u+t,B=(1-h+u)*t+u-d-b*u,C=(u-d)*t-b*u;
         auto P=[&](L x){return ((x+A)*x+B)*x+C;};
         if(P(-1)>=0||P(d)<=0||t<=1) continue;
         L count=0, sum=1,trace=d,remtrace=-A;bool ok=true;
         for(int j=0;j<3;j++){
           L l=j==0?-d:j==1?-t:-1,hg=j==0?-t:j==1?-1:d,sgn=j==1?-1:1;
           while(l<hg){L x=l+(hg-l)/2;if(P(x)*sgn<0)l=x+1;else hg=x;}
           if(j==0 && (-l)*c<(d-c)*(d-c))ok=false;
           if(!ok || P(l))continue;
           L x=l,R=A+x,S=B+x*R,num=n*(d+S)-(d*d+R*d+S),den=x*x+R*x+S;
           if(num%den || num/den<1){ok=false;break;}
           L m=num/den;
           count++;sum+=m;trace+=m*x;remtrace-=x;
         }
         if(ok && ((count==3 && sum==n && trace==0) || (count==1 && sum<n && (n-sum)%2==0 && trace+remtrace*((n-sum)/2)==0) || (count==0 && (n-1)%3==0 && (n-1)*A==3*d))){
             cout<<"possible "<<n<<" "<<d<<" "<<h<<" "<<u<<" "<<b<<" "<<c<<" "<<double(n*u)/(d*d)<<endl;
         }
      }
    }
  }
 }
 cout<<"Total "<<test<<endl;
}
