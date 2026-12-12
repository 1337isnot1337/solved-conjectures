from pathlib import Path
from itertools import product
from tab import shapes,ssyt
with open('tab7','w')as out:
 for d in range(7):
  n=7-d
  for sh in shapes(n,n,3):
   pos=[]
   for r,j in product([0,1],[3,6]):
    for u in range(n+1):
     s=j-d-r-2*u
     if s<0 or s+u>n:continue
     cnt=(n-u-s,s,u)
     for t in ssyt(sh,cnt):
      pos.append([d,r,j]+[(t[b][a] if b<len(t)and a<len(t[b])else 0) for a in range(4)for b in range(a+1,4)])
   if not pos:continue
   print(*sh,*([0]*(4-len(sh))),len(pos),file=out)
   for w in pos:print(*w,file=out)
src=Path('../../gram.cpp').read_text()
src=src[src.index('using Int='):src.index('unordered_map<U,int> known;')]
src='#define RAW_ONLY\n#include "mk.cpp"\n'+src+r"""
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
"""
Path('gram7.cpp').write_text(src)
