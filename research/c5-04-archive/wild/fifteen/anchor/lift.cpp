#define main oldmain
#include "../enum.cpp"
#undef main
#include <fstream>
#include <iostream>
int main(){
 ifstream in("../pat");int a,b;
 while(in>>a>>b){V v(a+b);for(auto &i:v)in>>i;idx(v,true);}
 ifstream from("pat");int k=0;
 while(from>>a>>b){V v(a+b); for(auto &i:v){from>>i; if(i>=4096)i|=28672;} 
 int j=idx(v,false);
 v.push_back(28672);int h=v.size()<=4?idx(v,false):-1;
 cout<<k++<<' '<<j<<' '<<h<<'\n';
 }
}
