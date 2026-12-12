#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
using namespace std;
int main(int argc,char** argv){
 int q=atoi(argv[1]),c=atoi(argv[2]),L=atoi(argv[3]);
 vector<long> A(1ul<<L);
 for(unsigned long n=1,S=0;n<(1ul<<L);n+=2){
  unsigned long u=n*q,v=u;for(int j=0;j<6;++j)v*=2-u*v;
  A[((S*q-c)*v)&(A.size()-1)]++;
  int d=__builtin_ctzl(n+1);
  S+=(2ul<<d)-2;
 }
 for(int i=L;i>=1;i--){
   unsigned long u=0,mx=0; double ss=0;
   for(auto a:A){u+=!!a;mx=max(mx,(unsigned long)a);ss+=1.0*a*a;}
   cout<<i<<" "<<u<<" "<<double(u)/A.size()<<" "<<mx<<" "<<ss/A.size()<<endl;
   for(int j=0;j<int(A.size())/2;j++) A[j]+=A[j+A.size()/2];
   A.resize(A.size()/2);
 }
}
