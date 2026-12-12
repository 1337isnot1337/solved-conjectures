#define main original_main
#include "../ext/cases/k15/rooted-search/rainbow-roots.cpp"
#undef main
#include <random>
#include <iostream>
int main(){
 rootCount=1;initialize();generate(0,0);orbits();
 std::cout<<stars.size()<<" "<<reps.size()<<std::endl;
 std::mt19937 gen(57);
 std::map<int,int> D;
 for(int i=0;i<1000000;i++){
  auto &s=stars[gen()%stars.size()];
  auto &t=stars[gen()%stars.size()];
  int z=joinOptions(s,t,true);
  D[__builtin_popcount(z)]++;
 }
 for(auto [v,f]:D)std::cout<<v<<" "<<f<<std::endl;
}
