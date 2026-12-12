#define WILD_NUMBER_GROUPED_REGIONS
#include "forest_bounds.hpp"
int main(){
 auto tab=readTables(37,7);
 auto cs=census(37);
 Int a,b,dl,dh,xl,xh;
 while(cin>>a>>b>>dl>>dh>>xl>>xh){
   Range m={a,b},d={dl,dh},x={xl,xh};
   auto I=[](Int h){return 79*h-9990;};
   Range fail={max({Int(0),xl-10*dh,ceilDiv(I(a),10),ceilDiv(I(a)-9*dh,2)}),min(xh-10*dl,I(b))};
   x.lo=max({x.lo,10*dl+ceilDiv(I(a),10),10*dl+ceilDiv(I(a)-9*dl,2)});
   x.hi=min(x.hi,10*dh+I(b));
   if(x.hi<x.lo)continue;
   Model model(37,m,d,x,fail,48,tab,cs,7);
   for(Int i=(a+b)/2;i<=(a+b)/2;i++){
    for(Int step:{500,100}){
     Int minval=unit, vx=0;
     for(Int j=max(x.lo,ceilDiv(I(i),2));j<=x.hi;j+=step) {
      Range xx={j,min(x.hi,j+step-1)};
      Range dx={dl,min(dh,min((xx.hi-ceilDiv(I(i),10))/10,(2*xx.hi-I(i))/11))};
      auto bnd=model.shortAvoidance(i,dx,xx,true).lo;
      if(bnd<minval){minval=bnd;vx=j;}
     }
     cout<<a<<"-"<<b<<" i "<<i<<" "<<x.lo<<"-"<<x.hi<<" "<<step<<" min "<<minval*1e-12<<" at "<<vx<<endl;
    }
   }
 }
}

