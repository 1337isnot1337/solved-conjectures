#include "flag.hpp"
map<tuple<int,int,int,int>,long long> dist;
void process(int n){
 if(ntp)return;
 int h=0;
 for(int k=0;k<ndup;++k)h+=((em[pairs0[k].x]|em[pairs0[k].y])&1)!=0;
 int s=assess(pairs0,ndup);
 dist[{bt,15-n,h,s}]++;
}
int main(){
 build(13);
 for(auto [id,num]:dist){
  auto [b,x,h,s]=id;cout<<b<<" "<<x<<" "<<h<<" "<<s<<" "<<num<<"\n";
 }
}
