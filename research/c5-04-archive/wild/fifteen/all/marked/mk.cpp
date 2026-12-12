#define main buildall
#include "../../enum.cpp"
#undef main
#include<fstream>
#include<iostream>
#include<unordered_map>
#include<ctime>
using namespace std;
const int R=1<<14;
int inv[4]={0,2,1,3};
int cat[ALL+1];
int type[ALL+1][15],rbit[ALL+1];
int typecnt=0;
U sym(int a,int b){
 int x=((a&b&R)?3:((a&R)?1:((b&R)?2:0)));
 U t=x;
 for(int i=0;i<7;i++){
  int m=a>>(2*i)&3,n=b>>(2*i)&3;
  int p=(m&1)+2*(n&1),q=(m>>1)+(n&2);
  int z=p>=q?p*(p+1)/2+q:q*(q+1)/2+p;
  t+=U(4)<<(3*z);
 }
 return t;
}
vector<int> values,sorts;
map<U,int> uni;
vector<vector<int>> pairs;
map<U,int> cls;
int base(int a){
 auto id=sym(a,0);
 auto p=cls.emplace(id,cls.size());
 if(p.second)sorts.push_back(a);
 return p.first->second;
}
int get(int a,int b){
 U id=min(sym(a,b),sym(b,a));
 auto p=uni.emplace(id,uni.size());
 if(p.second)pairs.push_back({a,b,base(a),base(b)});
 return p.first->second;
}
int xm[]={3+R,63};
void top(){
 for(int a=0;a<=ALL;a++)if(pc(a)==3||pc(a)==6){
  values.push_back(a);cat[a]=base(a);
 }
 for(int i:sorts)for(int j:values)get(i,j);
 cerr<<sorts.size()<<" "<<pairs.size()<<" "<<clock()/1.e6<<endl;
}
int mid(V p){
 sort(p.begin(),p.end());p.erase(unique(p.begin(),p.end()),p.end());
 int z=idx(p,false);
 assert(z>=0);return z;
}
void rel(){
 ofstream out("classes");
 for(int x:sorts)out<<x<<" ";out<<"\n";
 for(auto &p:pairs){for(int x:p)out<<x<<" ";out<<mid({p[0],p[1]})<<"\n";}
 out.close();
 ofstream stats("incl");
 // E over a marked colour/pointed cut
 vector<int> k(1,0);k.insert(k.end(),values.begin(),values.end());
 for(int m:xm){
  map<int,V> runs;
  for(int v:sorts)if(true){
   // iterate reps of H_m orbits with frequency computed separately
  }
  map<U,pair<int,int>> rec;
  for(int a:values){
   U u=sym(m,a);
   rec[u].first=a;
   rec[u].second++;
  }
  for(auto t:rec){
   auto [a,w]=t.second;
   for(int b:values){
    int f=mid({m,a,b});
    auto &v=runs[f];
    if(v.empty())v.resize(pairs.size(),0);
    v[get(a,b)]+=w;
   }
  }
  for(auto &[q,row]:runs){
   stats<<pc(m)<<" "<<q;
   for(int j=0;j<(int)row.size();j++)if(row[j])stats<<" "<<j<<" "<<row[j];
   stats<<"\n";
  }
 }
 cerr<<"incl "<<pairs.size()<<" "<<clock()/1.e6<<endl;
 ofstream inc("design");
 for(int z=0;z<sorts.size();z++){
  int a=sorts[z];
  for(int k:{2,3}){
   map<U,int> m;
   for(int b=0;b<=ALL;b++)if(pc(b)==k)m.emplace(sym(a,b),b);
   for(auto [u,b]:m){
    inc<<z<<" "<<k<<" "<<(k==3?get(a,b):-1);
    map<int,int> h;
    for(int v:values)if((b&v)==b&&pc(v)==(k==2?3:6))h[get(a,v)]++;
    for(auto [i,j]:h)inc<<" "<<i<<" "<<j;
    inc<<"\n";
   }
  }
 }
 cerr<<"design "<<pairs.size()<<" "<<clock()/1.e6<<endl;
}
void table(){
 V p;
 ifstream f("../pat");
 int a,b;
 while(f>>a>>b){V p(a+b); for(int&u:p)f>>u;idx(p,true);}
}
#ifndef RAW_ONLY
int main(){
 table();top();rel();
 for(int i=0;i<sorts.size();i++)cerr<<i<<" "<<sorts[i]<<" "<<pc(sorts[i])<<" "<<get(sorts[i],sorts[i])<<endl;
}
#endif
