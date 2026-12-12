#include <array>
#include <vector>
#include <algorithm>
#include <numeric>
#include <iostream>
#include <iomanip>
using namespace std;
using ll=long long;
struct Item {ll h,n,s,t;};
int main(int argc,char **argv){
 ll M=stoll(argv[1]), q=stoll(argv[2]), a=stoll(argv[3]), log=stoll(argv[4]);
 vector<Item> h,e; h.push_back({a,1,0,0}); ll times=0,joins=0,maxsize=1;
 for(ll j=1;j<=M;++j){
  bool hit=false; e.clear();
  auto add=[&](ll v,ll n,ll s,ll t){
   e.push_back({v,n,s,t});
  };
  for(auto [u,n,s,t]:h){
   bool one=2*u>=q*j,zero=2*u<=q*(j+2);
   if(one&&zero){
    if(log)cout<<"B "<<j<<" "<<2*u-q*j<<" "<<n<<" "<<h.size()<<" "<<s<<" "<<t<<"\n";
    ++times;hit=true;
   }
   if(one)add(2*u-q*j,n,s+(one&&zero),t+(one&&zero));
   if(zero)add(2*u,n,s+(one&&zero),t+(one&&zero));
  }
  sort(e.begin(),e.end(),[](auto &a,auto &b){return a.h<b.h;});
  h.clear();
  for(auto a:e){
   if(!h.empty()&&h.back().h==a.h){
    auto &w=h.back(); w.n+=a.n;w.s=min(w.s,a.s);w.t=max(w.t,a.t);
    if(log)cout<<"J "<<j<<" "<<a.h<<" "<<w.n<<" "<<e.size()-1<<" "<<w.s<<" "<<w.t<<"\n";
    ++joins;
   }else h.push_back(a);
  }
  maxsize=max<ll>(maxsize,h.size());
 }
 ll ct=0,ma=0,mi=M;
 for(auto i:h)ct+=i.n,ma=max(ma,i.t),mi=min(mi,i.s);
 cout<<q<<" "<<a<<" "<<times<<" "<<joins<<" "<<maxsize<<" "<<h.size()<<" "<<ct<<" "<<mi<<" "<<ma<<"\n";
}
