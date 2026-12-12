#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <bit>
#include <wmmintrin.h>
using namespace std;
using U=uint32_t;
using L=uint64_t;
template<int n> struct Field {
  static constexpr U Q=1u<<n, mask=Q-1, h=n/5;
  U small;
  U frob[2][1<<(n/2)];
  inline U mul(U x,U y) const {
   const L v=_mm_cvtsi128_si64(_mm_clmulepi64_si128(_mm_cvtsi64_si128(x),_mm_cvtsi64_si128(y),0));
   U a=v&mask,b=v>>n;
   const L w=_mm_cvtsi128_si64(_mm_clmulepi64_si128(_mm_cvtsi64_si128(b),_mm_cvtsi64_si128(small),0));
   const L z=_mm_cvtsi128_si64(_mm_clmulepi64_si128(_mm_cvtsi64_si128(w>>n),_mm_cvtsi64_si128(small),0));
   return a^(w&mask)^z;
  }
  U pow(U x,U e) const {U t=1;while(e){if(e&1)t=mul(t,x); x=mul(x,x);e>>=1;}return t;}
  inline U sq(U x) const { return mul(x,x); }
  static U mod(U u,U v){while(v&&bit_width(u)>=bit_width(v))u^=v<<(bit_width(u)-bit_width(v));return u;}
  bool irred() const {
   U x=2;
   for(int i=1;i<=n;++i){
    x=sq(x);
    if(i<=n/2){
     U a=Q+small,b=x^2;
     while(b){U t=mod(a,b);if(t>=b && bit_width(t)==bit_width(b))t^=b;a=b;b=t;}
     if(a!=1)return false;
    }
   }
   return x==2;
  }
  inline U phi(U x)const {return frob[0][x&((1<<(n/2))-1)]^frob[1][x>>(n/2)];}
  inline U norm(U x)const {U y=phi(x),z=phi(y),t=phi(z),u=phi(t);return mul(x,mul(mul(y,z),mul(t,u)));}
  inline bool cube(U x)const {
   U w=x^sq(x),v=mul(norm(x),sq(x)^1)^mul(norm(x^1),sq(x))^sq(w);
   U s=norm(mul(w,v));assert(s!=0);return pow(s,((1u<<h)-1)/3)==1;
  }
  static inline U rot(U x){return ((x<<1)&mask)|(x>>(n-1));}
  void run(){
   for(small=3;small<(1u<<(n/2));small+=2)if(irred())break;
   assert(small<(1u<<(n/2)));
   for(int j=0;j<2;++j)for(U i=0;i<1u<<(n/2);++i)frob[j][i]=pow(i<<(j*n/2),1<<h);
   U mtx[n]={},alpha=0;
   for(U seed=1;seed<mask;seed++){
    alpha=(seed*0x9e3779b9u)&mask;
    U t=alpha,sum=0,basis[n]={};int rank=0;
    for(int i=0;i<n;i++,t=sq(t)){sum^=t;mtx[i]=t;U a=t;while(a){int j=bit_width(a)-1;if(!basis[j]){basis[j]=a;rank++;break;}a^=basis[j];}}
    if(rank==n){assert(sum==1);break;}alpha=mask;
   }
   assert(alpha<mask);
   cerr<<"n="<<n<<" small="<<small<<" normal="<<alpha<<endl;
   U images[2][1u<<(n/2)];
   for(int j=0;j<2;j++){
    images[j][0]=0;
    for(U i=1;i<1u<<(n/2);++i)images[j][i]=images[j][i&(i-1)]^mtx[countr_zero(i)+j*n/2];
   }
   auto tofield=[&](U x){return images[0][x&((1u<<(n/2))-1)]^images[1][x>>(n/2)];};
   L sums=0,all=0,rep=0;
   for(U x=1;x<=mask/2;++x){
     U y=x,k=0;
     do {y=rot(y);k++;if(y>mask/2)y^=mask;}while(y>x);
     if(y<x)continue;
     U a=tofield(x);
     bool is=cube(a);
     if(n<=20||rep%10007==0){
      constexpr U d=mask/((1u<<h)-1)-2;
      assert(sq(a)==tofield(rot(x)));assert(is==(pow(pow(a,d)^pow(a^1,d)^1,mask/3)==1));
     }
     sums+=k*is; all+=k;rep++;
   }
   L expect=(Q-2-2*((n/2)%2?-1:1)*(1<<(n/2)))/6;
   assert(all==mask/2);
   cout<<"n="<<n<<" computed="<<sums<<" expected="<<expect<<" coverage="<<all<<" representatives="<<rep<<endl;
  }
};
int main(){Field<10>().run();Field<20>().run();Field<30>().run();}
