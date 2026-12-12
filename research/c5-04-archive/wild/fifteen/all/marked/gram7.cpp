#define RAW_ONLY
#include "mk.cpp"
using Int=long long;
using Poly=unordered_map<U,Int>;
U cell(int i,int j){return U(1)<<((i*4+j)*4);}
int count(U q,int i,int j){return (q>>((i*4+j)*4))&15;}
Poly basepoly(int h[5]){
 Poly p={{0,1}};
 for(int sz=1;sz<=4;sz++){
  for(int z=h[sz];z<h[sz-1];z++){
   Poly q; V v;for(int i=0;i<sz;i++)v.push_back(i);
   do{
    U m=0;int sign=1;
    for(int i=0;i<sz;i++){
     m+=cell(i,v[i]);
     for(int j=0;j<i;j++)if(v[j]>v[i])sign=-sign;
    }
    for(auto [k,c]:p)if(c)q[k+m]+=sign*c;
   }while(next_permutation(v.begin(),v.end()));
   p=move(q);
  }
 }
 return p;
}
struct Tab{
 int a,b,c,r[4][4]={};
 void read(){
  cin>>a>>b>>c;
  for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)cin>>r[i][j];
 }
};
Poly trans(const Poly& x,const Tab& t,bool col){
 Poly p=x;
 for(int i=2;i>=0;i--)for(int j=i+1;j<4;j++)if(t.r[i][j]){
  for(int l=1;l<=t.r[i][j];l++){
   Poly q;
   for(auto [k,c]:p)if(c)for(int b=0;b<4;b++){
    int s=col?count(k,b,i):count(k,i,b);if(!s)continue;
    U m=col?cell(b,j)-cell(b,i):cell(j,b)-cell(i,b);
    q[k+m]+=c*s;
   }
   if(l>1)for(auto& [k,c]:q)c/=l;
   p=move(q);
  }
 }
 return p;
}

int bin(int n,int k){
 if(k<0||k>n)return 0;
 return k==0?1:bin(n-1,k-1)+bin(n-1,k);
}
void add(map<int,Int>& val,U key,Tab ta, Tab tb, Int w){
 int d=ta.a;assert(d==tb.a);
 int m=count(key,1,1);int a=R*ta.b,b=R*tb.b;
 for(int j=0;j<d+m;j++)a+=1<<(2*j);
 int p=d+m;
 for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=1||j!=1)
 for(int k=0;k<count(key,i,j);++k){
   a|=((1<<i)-1)<<(2*p);
   b|=((1<<j)-1)<<(2*p);p++;
 }
 assert(p==7&&pc(a)==ta.c);
 for(int r=0;r<=d+m;r++){
   int coeff=0,bb=b;
   for(int j=0;j<=r;j++)coeff+=(j&1?-1:1)*bin(d,j)*bin(m,r-j);
   if(!coeff)continue;
   for(int j=0;j<d+m;j++)bb+=(1+(j<r))<<(2*j);
   assert(pc(bb)==tb.c);
   val[get(a,bb)]+=(w*coeff)<<(7-(d+m));
 }
}
int main(){
 top();
 int h[5]={},l,n=0;
 while(cin>>h[0]>>h[1]>>h[2]>>h[3]>>l){
  vector<Tab> tabs(l);for(auto &t:tabs)t.read();
  Poly base=basepoly(h);
  cout<<l<<' '<<tabs[0].a<<' '<<h[0]<<' '<<h[1]<<' '<<h[2]<<'\n';
  for(int i=0;i<l;i++){
   auto x=trans(base,tabs[i],false);
   for(int j=0;j<=i;++j){
    auto p=trans(x,tabs[j],true);
    map<int,Int> val;
    for(auto [k,c]:p)if(c)add(val,k,tabs[i],tabs[j],c);
    for(auto [k,v]:val)if(v)cout<<k<<" "<<v<<" ";
    cout<<'\n';
   }
  }
 }
 cerr<<"done "<<pairs.size()<<endl;
}
