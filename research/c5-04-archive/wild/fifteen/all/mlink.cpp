#define main generatepatterns
#include "../enum.cpp"
#undef main
#include<fstream>
#include<iostream>
using namespace std;
int main(){
 ifstream in("pat");int a,b;while(in>>a>>b){V v(a+b);for(int&u:v)in>>u;idx(v,true);}
 for(int l:{0,1,2,3}){
  int a=7,b=56,c=7<<6,d=(7<<(9-l)),w=32767^63;
  V obj={a,b,a|b,c,a|c,b|c,w^c,d,a|d,b|d,w^d};
  for(int m=0;m<2048;m++){
   if(pc(m)>4)continue;V q;
   for(int i=0;i<11;i++)if(m>>i&1&&find(q.begin(),q.end(),obj[i])==q.end())q.push_back(obj[i]);
   int val=idx(q,false);
   assert(val>=0);cout<<l<<" "<<m<<" "<<val<<"\n";
  }
 }
}
