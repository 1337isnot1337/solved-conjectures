#define main generatepatterns
#include "enum.cpp"
#undef main
#include <fstream>
#include <iostream>
#include <set>
using namespace std;
// positions x: 0..3 one half 4..7 other; position 8 main; 9+4i+2j+f crossing.
int main(){
 ifstream in("pat");int a,b;while(in>>a>>b){V v(a+b);for(int&u:v)in>>u;idx(v,true);}
 V obj={7,56,11,52,7<<6,56<<6,11<<6,52<<6,63};
 for(int i=0;i<2;i++)for(int j=0;j<2;j++)for(int f=0;f<2;f++)obj.push_back(obj[2*i]|obj[4+2*j+f]);
 vector<V> perms;
 for(int x=0;x<32;x++){
  V p(17);p[8]=8;
  int r=x&1,c=x>>1&1,u=x>>2&1,v=x>>3&1,t=x>>4;
  for(int i=0;i<2;i++)for(int j=0;j<2;j++){
   p[2*i+j]=4*t+2*(i^r)+(j^u);p[4+2*i+j]=4*(1-t)+2*(i^c)+(j^v);
   int a=i^r,b=j^c;if(t)swap(a,b);
   for(int f=0;f<2;f++)p[9+4*i+2*j+f]=9+4*a+2*b+(f^u^v);
  }
  perms.push_back(p);
 }
 const int N=131072;
 vector<int> rep(N),ind(N,-1),seen(N);
 for(int m=0;m<N;m++){
  rep[m]=m;
  if(pc(m)<=4){
   V v;for(int i=0;i<17;i++)if(m>>i&1)v.push_back(obj[i]);
   ind[m]=idx(v,false);assert(ind[m]>=0);
  }
 }
 for(auto&p:perms){
  vector<int> im(N);
  for(int m=1;m<N;m++){
   int b=__builtin_ctz(m);im[m]=im[m&(m-1)]|(1<<p[b]);rep[m]=min(rep[m],im[m]);assert(ind[im[m]]==ind[m]);
  }
 }
 auto success=[](int m){
  if(m>>8&1)return 0;
  int s=0;
  for(int i=0;i<2;i++)for(int j=0;j<2;j++)
   if(!(m&((3<<(2*i))|(3<<(4+2*j))|(3<<(9+4*i+2*j)))))s++;
  return s;
 };
 ofstream out("gridpat");
 for(int m=0;m<N;m++)if(m==rep[m]&&ind[m]>=0){
  int cnt=0;for(int v=0;v<N;v++)cnt+=rep[v]==m;
  out<<m<<" "<<ind[m]<<" "<<cnt<<"\n";
 }
 out.close();ofstream out2("gridcols");int nc=0;
 for(int m=0;m<N;m++)if(m==rep[m]){
  map<int,int> row;int s=success(m);
  for(int u=m;;u=(u-1)&m){
   if(pc(u)<=4)row[rep[u]]++;
   if(u==0)break;
  }
  out2<<m<<" "<<s;
  for(auto [u,c]:row)out2<<" "<<u<<" "<<c;
  out2<<"\n";nc++;
 }
 cout<<"grid orbits "<<nc<<endl;
}
