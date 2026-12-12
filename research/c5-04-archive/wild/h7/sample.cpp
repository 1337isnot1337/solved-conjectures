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
   cout<<"m "<<a<<" "<<b<<" d "<<dl<<" "<<dh<<" x "<<x.lo<<" "<<x.hi<<" ";
   for(Int i=a;i<=b;i+=max(Int(1),(b-a)/2)){
     Range dx={dl,min(dh,min((xh-ceilDiv(I(i),10))/10,(2*xh-I(i))/11))};
     Range xx={max({x.lo,10*dl+ceilDiv(I(i),10),10*dl+ceilDiv(I(i)-9*dl,2)}),min(x.hi,10*dh+I(i))};
     if(dx.hi>=dx.lo&&xx.hi>=xx.lo)
       cout<<i<<"="<<model.shortAvoidance(i,dx,xx,true).lo*1e-12<<" ";
   }
   cout<<endl;
 }
}

