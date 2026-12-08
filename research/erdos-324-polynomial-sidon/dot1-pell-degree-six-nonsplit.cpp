// Exhaustive nonsplit marked normalization test for a/b=2 over F7.
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
int add[49][49],mul[49][49],bar[49],neg[49],inv[49];
using A=array<int,7>;
int a=2,b=1,aa=1,bb=1,cw=4;
int P(int a,int b){ return (a%7+7)%7+7*((b%7+7)%7); }
int sum(int a,int b){return add[a][b];}
int sub(int a,int b){return add[a][neg[b]];}
int prod(int a,int b){return mul[a][b];}
template <typename... T> int prod(int a,int b,T... t){return prod(prod(a,b),t...);}
int sq(int a){return prod(a,a);}
int cb(int a){return prod(a,a,a);}
void init(){
 for(int i=0;i<49;i++){
  bar[i]=P(i%7,-(i/7)); neg[i]=P(-(i%7),-(i/7));
  for(int j=0;j<49;j++){
   add[i][j]=P(i%7+j%7,i/7+j/7);
   mul[i][j]=P((i%7)*(j%7)+3*(i/7)*(j/7),(i%7)*(j/7)+(i/7)*(j%7));
   if(mul[i][j]==1)inv[i]=j;
  }
 }
}
int coef(const A&s,const A&x,const A&l,int m,int d){
 A t{};for(int i=0;i<7;i++)t[i]=sum(prod(m,s[i]),x[i]);
 int z=d==9?cw:0;
 for(int i=max(0,d-12);i<=min(6,d);i++)for(int j=max(0,d-i-6);j<=min(6,d-i);j++){
  int k=d-i-j;
  z=sum(z,prod(a,s[i],s[j],s[k]));
  z=sub(z,prod(b,t[i],t[j],t[k]));
  z=sum(z,prod(sub(prod(aa,s[i]),prod(bb,t[i])),l[j],l[k]));
 }
 return z;
}
int main(int argc,char**argv){
 init(); assert(argc==2||argc==4); if(argc==4){a=atoi(argv[2]);b=atoi(argv[3]);} aa=cb(a);bb=cb(b);cw=prod(4,sub(a,b));
 int m=atoi(argv[1]),D=sub(aa,prod(bb,m)),ell=0;
 assert(D);int q0=prod(sub(prod(b,cb(m)),a),inv[D]);
 for(int i=7;i<49;i+=7)if(sq(i)==q0){ell=i;break;}assert(ell);
 array<int,5> q{},c{};const int R[5]={sub(cb(m),2),prod(3,b,sq(m)),prod(3,b,m),b,0};
 for(int j=0;j<=4;j++)q[j]=prod(inv[D],sum(R[j],j?prod(bb,q[j-1]):0));
 c[0]=ell;int iv=inv[prod(2,ell)];
 for(int j=1;j<=4;j++){
  int z=q[j];for(int i=1;i<j;i++)z=sub(z,prod(c[i],c[j-i]));
  c[j]=prod(z,iv);assert(bar[c[j]]==neg[c[j]]);
 }
 long long n=0,jet=0,low=0,id=0; bool seenNorm[7]={};
 for(int s0=1;s0<49;s0++){
  int norm=prod(s0,bar[s0]); if(seenNorm[norm])continue;seenNorm[norm]=true;
  int U=inv[s0],V=sq(U),Z=cb(U);
  for(int x1=0;x1<49;x1++){
   int x11=sq(x1),x111=cb(x1),x1111=sq(x11);
   int b2=prod(c[2],x11,U), k=neg[prod(c[2],x11,V)];
   vector<int> sols[49];
   for(int s2=0;s2<49;s2++)sols[sum(prod(2,ell,bar[s2]),prod(k,s2))].push_back(s2);
   for(int s1=0;s1<49;s1++)for(int x2=0;x2<49;x2++)for(int x3=0;x3<7;x3++){
    n++;
    int x4=bar[x2], l1=sum(prod(ell,s1),prod(c[1],x1));
    int j3=sum(prod(c[1],x3),sum(prod(c[2],sub(prod(2,x1,x2,U),prod(x11,s1,V))),prod(c[3],x111,V)));
    int s3=prod(sub(bar[j3],j3),iv);assert(s3<7);
    int l3=sum(prod(ell,s3),j3);assert(l3<7);
    int j4=sum(
     prod(c[2],sum(sub(prod(sum(prod(2,x1,x3),sq(x2)),U),prod(2,x1,x2,s1,V)),prod(x11,sq(s1),Z))),
     sum(prod(c[3],sub(prod(3,x11,x2,V),prod(2,x111,s1,Z))),prod(c[4],x1111,Z))
    );
    int rhs=sub(bar[b2],sum(prod(2,c[1],x4),j4));
    for(int s2:sols[rhs]){
     jet++;
     int l2=sum(sum(prod(ell,s2),prod(c[1],x2)),b2);
     A s{s0,s1,s2,s3,bar[s2],bar[s1],bar[s0]}, x{0,x1,x2,x3,x4,bar[x1],0};
     int l0=prod(ell,s0);
     A l{l0,l1,l2,l3,bar[l2],bar[l1],bar[l0]};
     if(coef(s,x,l,m,5))continue;low++;
     if(coef(s,x,l,m,6)||coef(s,x,l,m,7)||coef(s,x,l,m,8)||coef(s,x,l,m,9))continue;
     for(int d=0;d<=18;d++)assert(!coef(s,x,l,m,d));id++;
     if(id<=4){
      for(int v:s)cout<<v<<' ';cout<<"| ";for(int v:x)cout<<v<<' ';cout<<"| ";for(int v:l)cout<<v<<' ';cout<<endl;
     }
    }
   }
  }
 }
 cout<<"slope "<<m<<" sqrt "<<ell<<" outer "<<n<<" jets "<<jet<<" after coeff5 "<<low<<" identities "<<id<<endl;
}
