#include <bits/stdc++.h>
using namespace std;
using U=uint8_t;
using V=uint16_t;
using W=uint64_t;
using Word=array<U,6>;
using Code=array<U,15>;
using Card=array<V,2>;
using Six=array<Card,6>;
int f(int i,int j){if(i>j)swap(i,j);return j*(j-1)/2+i;}
int ht(int a,int b,int c){int x=(1<<a)|(1<<b)|(1<<c);return __builtin_popcount(x)==3? x :0;}
struct St{
 int root[6][6]{};
 W forbid[6]{};
 int trip[15][6][6]{};
 int bad[15][6]{};
 int marginal[36]{};
 int count=0;
 vector<V> star;
 Word x{};
 int links=0,tri=0;
 W old=0;
 explicit St(const Code& z){
  for(int i=0;i<6;++i)for(int j=0;j<i;++j){
   root[i][j]=root[j][i]=z[f(i,j)];
   for(int k=0;k<j;++k){
    int h=ht(z[f(i,j)],z[f(i,k)],z[f(j,k)]);
    if(h){++tri;old|=1UL<<h;
    for(int a:{i,j,k})forbid[a]|=1UL<<(63^h);}
   }
  }
  for(int i=0;i<6;++i){
   links+=__builtin_popcountll(forbid[i]);
   for(int j=0;j<i;++j)for(int a=0;a<6;++a)for(int b=0;b<6;++b){
    int h=ht(root[i][j],a,b);trip[f(i,j)][a][b]=h;
    if((forbid[i]|forbid[j])>>h&1)bad[f(i,j)][a]|=1<<b;
   }
  }
 }
 template<int i>void rec(int code,W b){
  if constexpr(i==6){
   for(int a=0;a<6;a++)marginal[a*6+x[a]]++;
   count++;star.push_back(code);
  }else{
   int m=63;
   for(int j=0;j<i;j++)m&=~bad[i*(i-1)/2+j][x[j]];
   while(m){
    int a=__builtin_ctz(m);m&=m-1;x[i]=a;
    W d=b;bool pass=true;
    for(int j=0;j<i;j++){
      int h=trip[i*(i-1)/2+j][x[j]][a];
      if(d>>h&1){pass=false;break;}
      if(h)d|=1UL<<(63^h);
    }
    if(pass)rec<i+1>(code*6+a,d);
   }
  }
 }
};
int main(){
 FILE *g=fopen("O5.dat","rb");
 U Z[1057][10];assert(fread(Z,10,1057,g)==1057);fclose(g);
 FILE *s=fopen("S6.dat","rb"),*p=fopen("parts.dat","rb");
 FILE *o=fopen("stars.dat","wb");
 ofstream txt("stars.txt");
 Six row;U cp;int id=0,t=0,d=0;
 while(fread(&row,12,2,s)==2){
  assert(fread(&cp,1,1,p)==1);
  if(cp){
   Code z{};copy(Z[row[0][0]],Z[row[0][0]]+10,z.begin());
   int v=row[0][1];for(int i=14;i>=10;--i){z[i]=v%6;v/=6;}
   St a(z);a.rec<0>(0,0UL);int b=*min_element(a.marginal,a.marginal+36);
   if(!b)++d;
   txt<<id<<" "<<int(cp)<<" "<<a.tri<<" "<<a.links<<" "<<a.count<<" "<<b<<" ";
   for(int c:z)txt<<c;txt<<"\n";
   fwrite(a.star.data(),sizeof(V),a.count,o);
   ++t;
  }
  ++id;
 }
 cout<<"n "<<id<<" roots "<<t<<" fail support "<<d<<endl;
}
