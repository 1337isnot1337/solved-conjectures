#include <iostream>
#include <algorithm>
using namespace std;
using L=long long;
using I=__int128;
int main(){
 L test=0;
 for(L d=3;d<2500;d++){
  L limit=0;
  while(limit<d) {
    L z=(limit+1)*(limit+1)-d;
    if(z>0 && z*z>6*d*d*d)break;
    limit++;
  }
  for(L c=(d+1)/2;c<d && c<=(limit+d)/2;c++){
   if((d-c)*(d-c)>=(limit+1)*c) continue;
   for(L b=c;b<d && b+c<=d+limit;b++){
    for(L h=1;h<=4 && h<d;h++){
     if(d%h) continue;
     L k=d*(d-h);
     if(k*b%c)continue;
     L g=k*b/c,n=1+d+k+g;
     if(n<2*(d*d-d+1))continue;
     test++;
     L count=0, sum=1,trace=d, remtrace=(h-1)+(d-1-b)+(d-c)-d;
     bool ok=true;
     for(L x=-d;x<d;x++){
      L r=(x-h+1)*x-d;
      L u=(x-d+1+b)*r-(d-h)*x;
      if((x-d+c)*u!=b*c*r)continue;
      I den=I(d)*k*g*c*c;
      I norm=den+I(x)*x*(den/d)+I(r)*r*(den/k)+I(u)*u*d*k;
      if(n*den%norm){ok=false;break;}
      L m=n*den/norm;
      count++;sum+=m;trace+=m*x;remtrace-=x;
     }
     if(ok && ((count==3 && sum==n && trace==0) ||
               (count==1 && sum<n && (n-sum)%2==0 && trace+remtrace*((n-sum)/2)==0))){
        cout<<"2nd "<<n<<" "<<d<<" "<<h<<" "<<b<<" "<<c<<endl;
     }
    }
   }
  }
 }
 cout<<"Total "<<test<<endl;
}

