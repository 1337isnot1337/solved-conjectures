#include <algorithm>
#include <bit>
#include <cassert>
#include <iostream>
#include <vector>
#include <cstdint>
#include <string>
#include <array>
#include <cstdlib>
using namespace std;
using u=unsigned;
constexpr int n=22,k=5,C=k;
constexpr u all=(1u<<n)-1, colors=(1u<<k)-1;
u g[n],I,NI;
struct state{u ban[k+1];u cls[k+1];};
long long cnt,tt[4], leaf[4],children[4];int which=-1;u ignoreU=0;
int idx[40],nv;
u cols[n],LX[n],anti[n],X[n],forceL[n],tcolor[n];
u dom[k];
int A,B,D,kind,id;
state st;
u solution;
int order[n];
bool independent(u z){
 for(u y=z;y;y&=y-1)if(g[countr_zero(y)]&z)return false;
 return true;
}
u adj(u z){ u o=0;for(u y=z;y;y&=y-1)o|=g[countr_zero(y)];return o; }
bool apply(int level,u U,u forbidden){
 if(level==nv) {
   ++leaf[kind];
   u NU=adj(U);
   for(u y=all&~I;y;y&=y-1){
     int v=countr_zero(y);
     if(B!=C && (D!=C || (NI>>v&1)) && !(NU>>v&1)){
       X[v]=C;continue;
     }
     u avail=LX[v];
     for(u t=g[v]&st.cls[A];t;t&=t-1)avail&=~(1u<<tcolor[countr_zero(t)]);
     if(!avail)return false;
     X[v]=countr_zero(avail);
   }
   solution=U;return true;
 }
 ++children[kind];
 int z=idx[level],v=z%n;
 u avail=anti[z% n];
 if(z>=n)avail=forceL[v];
 for(;avail;avail&=avail-1){
   int c=countr_zero(avail);
   u must=g[v]&st.cls[c];
   if(must&forbidden)continue;
   if(z<n)tcolor[v]=c;
   if(z>=n && !(must&~U))return apply(level+1,U,forbidden);
   if(apply(level+1,U|must,forbidden|adj(must&~U)))return true;
 }
 return false;
}
void test(int a,int b,int d,int type){
 if(which>=0 && type!=which)return;
 ++tt[type];
 A=a;B=b;D=d;kind=type;
 u U=I&st.cls[D];u forbidden=st.cls[A]|adj(U)|(D==C?I:0);
 u side=colors&~(1u<<b),far=side&~(1u<<d);
 u can[6]={};
 for(int t=0;t<k;t++)can[t]=~st.ban[t]&((t==b)?0u:(t==d)?NI:all);
 for(u y=all&~I;y;y&=y-1){
   int v=countr_zero(y);
   LX[v]=cols[v]&((NI>>v&1)?side:far);
   if(!LX[v])return;
 }
 nv=0;
 for(u y=I;y;y&=y-1){
   int v=countr_zero(y);
   if(cols[v]&far)continue;
   forceL[v]=far;
   idx[nv++]=n+v;
 }
 for(u y=st.cls[A];y;y&=y-1){
   int v=countr_zero(y);
   u opts=colors&~(1u<<A);
   for(u w=g[v]&~I;w;w&=w-1){
     int i=countr_zero(w);
     if(!has_single_bit(LX[i]))continue;
     if(B!=C && (D!=C || (NI>>i&1)) && !(g[i]&U))continue;
     opts&=~LX[i];
   }
   if(!opts)return;
   anti[v]=opts;idx[nv++]=v;
 }
 if(!apply(0,U,forbidden))return;
 u f[n],L[n],R[n];
 for(int v=0;v<n;v++){
   unsigned t=0;while(!(st.cls[t]>>v&1))t++;
   f[v]=solution>>v&1?C:t;R[v]=t==A?tcolor[v]:t;
 }
 for(int v=0;v<n;v++){
   u mask=(NI>>v&1)?side:far;
   for(u t=g[v];t;t&=t-1){
     int x=countr_zero(t);
     mask&=~(1u<<f[x]);
     assert(f[v]!=f[x] && R[v]!=f[x]);
     if(!(I>>v&1))assert(X[v]!=f[x] && X[v]!=R[x]);
   }
   assert(mask);
   L[v]=countr_zero(mask);
   if(I>>v&1)assert(f[v]!=D);
   assert(R[v]!=A && R[v]!=C);
   if(!(I>>v&1))assert(X[v]!=B && (X[v]!=D || NI>>v&1));
 }
 cout<<"colorable "<<id<<' '<<I<<" case "<<type<<" ABCD "<<A<<B<<C<<D<<" counts "<<cnt<<" U "<<solution<<"\n";
 for(auto t:f)cout<<t;cout<<C<<A; for(auto t:L)cout<<t;for(int v=0;v<n;v++)if(!(I>>v&1))cout<<X[v];
 cout<<B; for(auto t:R)cout<<t;cout<<D<<endl;
 exit(0);
}
void eliminate(const state &s){
 ++cnt;st=s;
 u candidates=0;
 for(int c=0;c<k;c++){
   u z=s.cls[c];for(int j=0;j<k;j++)if(c!=j)z&=s.ban[j];
   dom[c]=z;
   if(!(z&~(I|NI)))candidates|=1u<<c;
 }
 if(!candidates)return;
 for(int v=0;v<n;v++){
   u mask=0;for(int c=0;c<k;c++)if(!(s.ban[c]>>v&1))mask|=1u<<c;
   cols[v]=mask;
 }
 for(u z=candidates;z;z&=z-1){
   int c=countr_zero(z);
   for(int t=0;t<k;t++)if(t!=c){
    if(!(dom[c]&~I)){
      test(C,c,t,0);
      test(t,c,C,1);
    }
    test(t,C,c,2);
   }
 }
}
void rec(u rem,state s,int used){
 if(rem==0){eliminate(s);return;}
 int rank=999,v=0;u opt=0;
 for(u z=rem;z;z&=z-1){
  int a=countr_zero(z);u o=0;
  for(int c=0;c<k;c++)if(!(s.ban[c]>>a&1))o|=1u<<c;
  if(!o)return;
  int r=32*popcount(o)-popcount(g[a]&rem);
  if(r<rank){rank=r;v=a;opt=o;}
 }
 if(used<k)opt&=(2u<<used)-1;
 while(opt){
   int c=countr_zero(opt);opt&=opt-1;
   state t=s;t.ban[c]|=g[v];t.cls[c]|=1u<<v;
   rec(rem^(1u<<v),t,max(used,c+1));
 }
}
int main(int argc,char**argv){
 id=atoi(argv[1]);I=atoi(argv[2]);if(argc>3)which=atoi(argv[3]);
 string line;for(int i=1;i<=id;i++)cin>>line;
 int m=0;
 for(int j=0,t=0;j<n;j++)for(int i=0;i<j;i++,t++)if((line[t/6+1]-63)>>(5-t%6)&1){g[i]|=1u<<j;g[j]|=1u<<i;m++;}
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(!(g[i]>>j&1)&&!(g[i]&g[j]))return 2;
 NI=adj(I);assert(!(NI&I)&& I);
 rec(all,{},0);
 cerr<<"no coloring "<<id<<" I "<<I<<" m "<<m<<" g "<<cnt<<"\n";
 for(int k=0;k<3;k++)cerr<<k<<' '<<tt[k]<<" tests, "<<children[k]<<" rec, "<<leaf[k]<<" leaves\n";
}
