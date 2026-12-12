#include <algorithm>
#include <vector>
#include <iostream>
#include <numeric>
using namespace std;
int main(int argc,char**argv){
 int Q=atoi(argv[1]),N=atoi(argv[2]);
 for(int q=3;q<=Q;q+=2){
  vector<int> all;
  for(int a=1;a<=q;a++){
   if(gcd(a,q)!=1) continue;
   vector<int> V={a},W;
   int mx=0,count=0,last=0,wide=0,first=0;
   for(int j=1;j<=N;j++){
    W.clear();
    for(int v:V){
     int x=2*v;
     if(x<=(j+2)*q) W.push_back(x);
     if(x>=j*q) W.push_back(x-j*q);
    }
    if(W.size()>V.size()) {count++;last=j;}
    if(W.size()>1&&j%2==0){
     sort(W.begin(),W.end());W.erase(unique(W.begin(),W.end()),W.end());
    }
    V.swap(W);mx=max(mx,int(V.size())); if(V.size()==1)wide=j;
    if(V.size()>=10&&!first)first=j;
   }
   cout<<q<<" "<<a<<" "<<count<<" "<<last<<" "<<mx<<" "<<V.size()<<" "<<wide<<" "<<first<<"\n";
  }
 }
}
