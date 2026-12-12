#include "flag.hpp"

long long totals[17][4];
void process(int n){
 int s=ntp?99:assess(pairs0,ndup);
 totals[bt][0]++;
 if(s<0)return;
 totals[bt][1]++;
 int best=0;
 for(int d=1;d<=6;d++){
  auto b=lookup.at(pkey[d]).idx;
  best=max(best,bases[b].count);
 }
 if(best==bt)totals[bt][2]++;
}
int main(int argc,char**argv){
 build(argc>1?atoi(argv[1]):5);
 for(int i=5;i<=15;i++){
  cerr<<i;
  for(auto v:totals[i])cerr<<" "<<v;
  cerr<<endl;
 }
}
