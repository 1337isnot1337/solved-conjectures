#define main generatepatterns
#include "enum.cpp"
#undef main
#include <fstream>
#include <iostream>
int main(){
 ifstream in("pat");int a,b;while(in>>a>>b){V v(a+b);for(int&u:v)in>>u;idx(v,true);}
 int T=7,U=56;
 for(int k=0;k<4;k++){
  int Vv=(((1<<k)-1)<<3)+(((1<<(3-k))-1)<<6);
  V h={T,U,T|U,Vv,T|Vv};
  for(int m=0;m<32;m++){
   V vv;for(int i=0;i<5;i++)if(m>>i&1 && find(vv.begin(),vv.end(),h[i])==vv.end())vv.push_back(h[i]);
   cout<<(vv.size()<=4?idx(vv,false):-1)<<" ";
  }
  cout<<"\n";
 }
}
