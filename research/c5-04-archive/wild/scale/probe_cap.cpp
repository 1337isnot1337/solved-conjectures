#define WILD_NUMBER_SOCKET_PAIR_LIBRARY
#include "hub_pair_bounds.cpp"
int main(int argc,char** argv) {
 int n=stoi(argv[1]), m=stoi(argv[2]), d=stoi(argv[3]), x=stoi(argv[4]);
 Range M={m,m},D={d,d},X={x,x},F={x-10*d,x-10*d};
 auto tables=readTables(n);
 auto cs=census(n);
 Model model(n,M,D,X,F,96,tables,cs);
 Range b=model.shortAvoidance(m,D,X,true);
 cout<<0<<" "<<m<<" "<<b.lo<<" "<<b.hi<<endl;

 for (int q=24;q<=39;q+=3) {
   auto reg=model.reg[q];
   Int v=(reg.v.lo+reg.v.hi)/2;auto range=model.subdivisionRange(q,v);
   auto base=model.rootAvoid[q][v];
   auto ch=model.disjointSum(q-6,2,1);
   auto rest=model.disjointSum(q-9,0,0).p;
   for(Int a:{range.lo,range.hi}) {
    Range b={a,a};
    Int w=model.normalized({0,model.maxW(q,v,b)},q,3).hi;
    auto first=model.weightedSum(ch,q,v,b,1);
    Int upper=min(base.hi,base.hi-first.lo+prod({0,ceilDiv(w,2)},rest).hi);
    auto ee=model.disjointSixIncidence(q,v,b);
    auto rr=model.afterRaw(q,6,b);
    cout<<q<<" "<<v<<" "<<a<<" p "<<base.hi*1e-12<<" ch "<<ch.p.lo*1e-12<<" "<<ch.p.hi*1e-12<<" first "<<first.lo*1e-12<<" w "<<w*1e-12<<" rem "<<rest.hi*1e-12<<" upper "<<upper*1e-12<<" e2 "<<ee.hi/a<<" raw "<<rr.hi<<endl;
   }
 }
}
