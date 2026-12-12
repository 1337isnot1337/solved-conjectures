#include "forest_bounds.hpp"
int numerator,denom=100;
Range shrink(Range r,int k=1){
 while(k-->0) r={floorDiv(Wide(r.lo)*numerator,denom),ceilDiv(Wide(r.hi)*numerator,denom)};
 return r;
}
struct Thin:Model{
 using Model::Model;
 Envelope ds(int q,int dp,int i){
  if(dp==i)return disjointSum(q,dp,i);
  auto key=make_tuple(q,-dp,i);
  auto old=saved.find(key);
  if(old!=saved.end())return old->second;
  vector<Point> pts;
  auto child=ds(q-6,dp,i+1);
  each(q,[&](int v,Range b,Range h){
    auto a=shrink(weightedSum(child,q,v,b,1+i));
    pts.push_back({v,b,{h.lo-a.hi,h.hi-a.lo}});
  });
  return saved.emplace(key,envelope(pts)).first->second;
 }
 template <typename Op>void each(int q,Op visit){
  for(Int v=reg[q].v.lo;v<=reg[q].v.hi;v++){
   if(v<0||v>=Int(rootAvoid[q].size()))continue;
   auto h=rootAvoid[q][v];
   if(h.lo>h.hi)continue;
   auto [u,vv]=subdivisionRange(q,v);
   if(u>vv)continue;
   int steps=min(Int(bins),vv-u+1);
   for(int i=0;i<steps;i++)visit(v,Range{u+i*(vv-u+1)/steps,u+(i+1)*(vv-u+1)/steps-1},h);
  }
 }
 Range bounds(int q,int v,Range b,Range h,bool full){
  if(q<6+reserved)return h;
  auto first=shrink(weightedSum(ds(q-6,1,1),q,v,b,1));
  Range out={max(Int(0),h.lo-first.hi),h.hi};
  if(q<9+reserved)return {out.lo,h.hi-first.lo};
  auto w=normalized(full?rootWedges(v,b,dup,loss):Range{0,maxW(q,v,b)},q,3);
  Range wt={floorDiv(w.lo,3),ceilDiv(w.hi,2)};
  wt=shrink(wt,2);
  auto e2=prod(wt,ds(q-9,0,0).p);
  auto second=q<12+reserved?first:shrink(weightedSum(ds(q-6,2,1),q,v,b,1));
  out.hi=min(h.hi,h.hi-second.lo+e2.hi);
  if(q<18+reserved)return out;
  auto third=shrink(weightedSum(ds(q-6,3,1),q,v,b,1));
  auto e3=prod(wt,ds(q-9,1,0).p);
  auto walk=ceilDiv(Wide(w.hi)*deg(q-6)*((q-reserved)/3-3)*2,3*choose3(q-9));
  auto e4=prod(shrink({0,walk},3),ds(q-12,0,0).p);
  out.lo=max(out.lo,h.lo-third.hi+e3.lo-e4.hi);
  return out;
 }
 void local(int q){
  map<int,Range> results;
  each(q,[&](int v,Range b,Range h){
   auto r=bounds(q,v,b,h,false);
   auto &u=results.try_emplace(v,Range{unit,0}).first->second;
   u.lo=min(u.lo,r.lo);u.hi=max(u.hi,r.hi);
  });
  for(auto [v,r]:results)cout<<q<<' '<<v<<' '<<r.lo<<' '<<r.hi<<'\n';
 }
};
int main(int argc,char** argv){
 int n=stoi(argv[1]);
 Range m={stoi(argv[2]),stoi(argv[3])}, d={stoi(argv[4]),stoi(argv[5])}, x={stoi(argv[6]),stoi(argv[7])};
 numerator=stoi(argv[8]);
 int k=n/2; Int w=choose2(n);
 auto H=[=](int r)->Int{return r*(n-6+3*(k-2))-w*(k-3);};
 Range f={max({Int(0),x.lo-10*d.hi,ceilDiv(H(m.lo),10),ceilDiv(H(m.lo)-9*d.hi,2)}),min(x.hi-10*d.lo,H(m.hi))};
 Census cs=census(n);
 Thin full(n,m,d,x,f,24,readTables(n,1),cs,1);
 Thin side(n,m,d,x,f,12,readTables(n,0),cs,0);
 for(int r=m.lo;r<=m.hi;r++){
  auto mass=full.bounds(n,r,{10*full.L-x.hi,10*full.L-x.lo},full.rootAvoid[n][r],true);
  cout<<0<<" "<<r<<" "<<mass.lo<<" "<<mass.hi<<"\n";
 }
 for(int j=1;j<=n/3;j++)side.local(3*j);
}

