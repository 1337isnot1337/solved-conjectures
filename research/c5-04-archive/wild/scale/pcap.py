from pathlib import Path
s=Path('local.cpp').read_text().split(' for(int q=3;')[0]+"""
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
"""
Path('probe_cap.cpp').write_text(s)

