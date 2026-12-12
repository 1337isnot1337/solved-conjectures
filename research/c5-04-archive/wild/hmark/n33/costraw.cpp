#include<bits/stdc++.h>
using namespace std;
int w(int x){return __builtin_popcount(x);}
int c2(int a){return a*(a-1)/2;}
int main(int argc,char**argv){
 vector<int> t,pa;
 for(int i=0;i<512;i++){if(w(i)==3)t.push_back(i);if(w(i)==2)pa.push_back(i);}
 int k,g;long long b;
 int cap=stoi(argv[1]);
 set<array<int,5>> ex;
 while(cin>>k>>g>>b){
  vector<int> fam,rem,d(9),p(36);
  int tt=0,pp=0;
  for(int a:t){
   bool hit=a<256?bool(b>>tt++&1):!(g>>pp++&1);
   if(!hit){rem.push_back(a);continue;}
   fam.push_back(a);
   for(int i=0;i<9;i++) d[i]+=a>>i&1;
   for(int i=0;i<36;i++)p[i]+=((a&pa[i])==pa[i]);
  }
  assert((int)fam.size()==k);
  int mv=0,dv=-k*k;
  for(int a:d)dv+=a*a;
  for(int y:p)mv+=c2(y);
  int r=dv-840+28*k-2*mv;
  assert(r>=0);
  vector<int> cr,cm;
  for(int a:rem){
   int dr=30,dm=0;
   for(int x:fam){
    dr-=2*((x&a)==0);dm+=w(x&a)==2;
   }
   cr.push_back(dr);cm.push_back(dm);
  }
  sort(cr.begin(),cr.end());sort(cm.begin(),cm.end());
  int lowr=r,lowm=mv;
  for(int n=k;n<=cap;n++){
   int j=n-k;
   int D=-n*n,M=0;
   for(int a:d)D+=a*a;
   for(int y:p)M+=c2(y);
   int bmin=0;
   if(n!=28&&n!=40&&n!=42&&n!=46)bmin=10;
   int R=max(bmin,lowr-2*(r==0?(j*j/4):c2(j)));
   ex.insert({n,k,R,max(lowm,M),D});
   if(n==cap)break;
   lowr+=cr[j];lowm+=cm[j];
   for(int t=0;t<3;t++){
    ++*min_element(d.begin(),d.end());
    ++*min_element(p.begin(),p.end());
   }
  }
 }
 for(auto t:ex){for(int v:t)cout<<v<<' ';cout<<'\n';}
}
