#include <iostream>
#include <vector>
#include <algorithm>
#include <random>
#include <cstdint>
#include <functional>
#include <array>
#include <string>
using namespace std;
using I=uint64_t;
constexpr int N=27;
using Poly=array<I,N+1>;
Poly R,H;
struct Tree{ int n;string s;Poly q; };
vector<Tree> t;
int a[N+2];
struct E{I h; int i,j;};
vector<E> buff;
vector<string> names;
string name(vector<int> const &x){
 string s="(";
 for(int i:x)s+=t[i].s;
 return s+")";
}
Poly multiply(const Poly &f,int l,const Poly &g,int m){
 Poly ans={};
 for(int j=0;j<=m;++j)for(int i=0;i<=l;++i)ans[i+j]+=f[i]*g[j];
 return ans;
}
template<class W>void walk(int n,int r,int upper,vector<int>&x,Poly const &p,W& fn){
 if(r==0){fn(x,p);return;}
 int b=min(a[min(r,N)+1]-1,upper);
 for(int i=b;i>=0;--i){
  x.push_back(i);
  walk(n,r-t[i].n,i,x,multiply(p,n-r,t[i].q,t[i].n),fn);
  x.pop_back();
 }
}
I hashv(Poly const&p,int k){I h=0;for(int j=1;j<=k;++j)h+=H[j]*p[j];return h;}
void resolve(int n,int b,int even){
 sort(buff.begin(),buff.end(),[](E l,E r){return l.h<r.h;});
 int nc=0;long long pairs=0;
 for(size_t i=0;i<buff.size();){
  size_t j=i+1;while(j<buff.size() && buff[i].h==buff[j].h)++j;
  if(j>i+1){
   ++nc;pairs+=(j-i)*(j-i-1)/2;
   if(nc<=3){
    cout<<"sample "<<n<<" "<<b<<" "<<even<<" "<<j-i;
    for(size_t k=i;k<min(i+4,j);++k)if(even) cout<<" "<<t[buff[k].i].s<<"/"<<t[buff[k].j].s;else cout<<" "<<names[buff[k].i];
    cout<<"\n";
   }
  }
  i=j;
 }
 if(nc)cout<<"collision "<<n<<" "<<b<<" "<<even<<" "<<buff.size()<<" "<<nc<<" "<<pairs<<"\n";
 buff.clear();names.clear();
}
int main(int argc,char**argv){
 int last=argc>1?atoi(argv[1]):19;
 mt19937_64 rng(513575);for(auto&x:R)x=rng();for(auto&x:H)x=rng();
 vector<int>x;Poly one{};one[0]=1;
 for(int k=1;k<=last;++k){
  a[k]=a[k+1]=t.size();
  auto build=[&](vector<int>const &x,Poly p){
   for(int j=0;j<k;++j)p[k]+=p[j]*R[k-j];
   t.push_back({k,name(x),p});
  };
  walk(k-1,k-1,a[k]-1,x,one,build);
  a[k+1]=t.size();
  vector<E> u;
  auto n=a[k+1]-a[k];
  cerr<<"n "<<k<<" "<<n<<endl;
  for(int s=k-2;s>=1;--s){
   u.clear();
   for(int i=a[k];i<a[k+1];++i)u.push_back({hashv(t[i].q,s),i,0});
   sort(u.begin(),u.end(),[](E l,E r){return l.h<r.h;});
   bool f=false;
   for(int i=1;i<n;++i)if(u[i-1].h==u[i].h){
    cout<<"max "<<k<<" "<<s+1<<" "<<t[u[i-1].i].s<<" "<<t[u[i].i].s<<endl;f=true;break;}
   if(f)break;
  }
 }

}
