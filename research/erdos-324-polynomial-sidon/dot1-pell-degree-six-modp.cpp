#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
int p,a,b,m,ell,inv[200]; array<int,5> c;
inline int f(long n){ n%=p; return n<0?n+p:n; }
using A=array<int,7>;
A rev(A s){for(int i=0;i<3;i++)swap(s[i],s[6-i]);return s;}
int C(const A&s,const A&x,int j){
 long U=inv[s[0]],V=U*U%p,Z=U*V%p;
 long i=x[1],k=x[2],l=x[3],n=s[1];
 long r=c[0]*s[j]+c[1]*x[j];
 if(j==1)return f(r);
 if(j==2)return f(r+c[2]*i*i*U);
 if(j==3)return f(r+c[2]*(2*i*k*U-i*i*n*V)+c[3]*i*i*i*V);
 return f(r+c[2]*((2*i*l+k*k)*U-2*i*k*n*V+i*i*(n*n*Z-s[2]*V))
 +c[3]*(3*i*i*k*V-2*i*i*i*n*Z)+c[4]*i*i*i*i*Z);
}
bool verify(const A&s,const A&x,const A&l,int w){
 A t{};for(int i=0;i<7;i++)t[i]=f(m*s[i]+x[i]);
 int aa=f(a*a*a),bb=f(b*b*b);
 for(int d=5;d<=13;d++){
  int z=d==9?4*(a-b)*w*w*w:0;
  for(int i=max(0,d-12);i<=min(6,d);i++)for(int j=max(0,d-i-6);j<=min(6,d-i);j++){
   int k=d-i-j;z+=a*s[i]*s[j]*s[k]-b*t[i]*t[j]*t[k]+(aa*s[i]-bb*t[i])*l[j]*l[k];
  }
  if(f(z))return false;
 }
 // Independent check covering every coefficient, including prescribed jets.
 for(int d=0;d<=18;d++){
  int z=d==9?4*(a-b)*w*w*w:0;
  for(int i=max(0,d-12);i<=min(6,d);i++)for(int j=max(0,d-i-6);j<=min(6,d-i);j++){
   int k=d-i-j;z+=a*s[i]*s[j]*s[k]-b*t[i]*t[j]*t[k]+(aa*s[i]-bb*t[i])*l[j]*l[k];
  }
  if(f(z))abort();
 }
 return true;
}
int main(int argc,char**argv){
 if(argc<6)return 2;
 p=atoi(argv[1]);a=atoi(argv[2])%p;b=atoi(argv[3])%p;m=atoi(argv[4])%p;ell=atoi(argv[5])%p;
 for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1)inv[i]=j;
 int B=f(b*b*b),D=f(a*a*a-B*m); assert(D && ell);
 array<int,5> q{};int R[5]={f(b*m*m*m-a),f(3*b*m*m),f(3*b*m),b,0};
 for(int j=0;j<=4;j++)q[j]=f(inv[D]*(R[j]+(j?B*q[j-1]:0)));
 assert(f(ell*ell)==q[0]);c[0]=ell;
 int d=f(2*ell);for(int j=1;j<=4;j++){int v=q[j];for(int i=1;i<j;i++)v-=c[i]*c[j-i];c[j]=f(v*inv[d]);}
 vector<int> ws, cube(p);
 for(int w=1;w<p;w++)if(!cube[f(w*w*w)]++)ws.push_back(w);
 long long n=0,njet=0,nsol=0; bool simple=argc<7 || atoi(argv[6]);
 A s{},x{};s[0]=1;
 for(s[6]=1;s[6]<p;s[6]++)for(s[1]=0;s[1]<p;s[1]++)for(s[5]=0;s[5]<p;s[5]++)
 for(x[1]=simple;x[1]<p;x[1]++)for(x[5]=simple;x[5]<p;x[5]++)
 for(x[2]=0;x[2]<p;x[2]++)for(x[4]=0;x[4]<p;x[4]++)for(x[3]=0;x[3]<p;x[3]++){
  n++;s[2]=s[3]=s[4]=0; A xr=rev(x);
  s[3]=f(-(C(s,x,3)+C(rev(s),xr,3))*inv[2*ell%p]);
  // Matching the degree-4 left jet to the degree-2 right jet is linear
  // in s4 with coefficient 2 ell; try s2, determine s4, test the reverse equation.
  for(s[2]=0;s[2]<p;s[2]++){
   s[4]=0;s[4]=f(-(C(s,x,4)+C(rev(s),xr,2))*inv[2*ell%p]); A sr=rev(s);
   if(f(C(s,x,2)+C(sr,xr,4)))continue;
   njet++;
   A l{ell,C(s,x,1),C(s,x,2),C(s,x,3),f(-C(sr,xr,2)),f(-C(sr,xr,1)),f(-ell*s[6])};
   for(int w:ws)if(verify(s,x,l,w)){
    nsol++;
    if(nsol<=9){
     for(auto v:s)cout<<v<<' ';cout<<" | ";for(auto v:x)cout<<v<<' ';cout<<" | ";
     for(auto v:l)cout<<v<<' ';cout<<" | "<<w<<endl;
    }
   }
  }
 }
 cout<<"tuples "<<n<<" jets "<<njet<<" solutions "<<nsol<<endl;
}
