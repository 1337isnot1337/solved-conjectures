#include<algorithm>
#include<array>
#include<iostream>
#include<random>
#include<vector>
#include<cassert>
#include<map>
using namespace std;
using T=array<array<int,16>,16>;
int count(int a){return __builtin_popcount(a);}
const int F=65535;
struct Split {
 int masks[10],bad[128],cost[128],cross[128];
 Split(){
  int n=0;for(int i=1;i<64;++i)if(count(i)==3&&i&1)masks[n++]=i;
  for(int i=0;i<128;++i){
   bad[i]=cost[i]=cross[i]=0;
   for(int j=0;j<10;j++){
    if(i==masks[j]||i==(63^masks[j]))bad[i]|=1<<j;
    if(count(i&masks[j])==1)cross[i]|=1<<j;
    if(count(i&masks[j])==2)cost[i]|=1<<j;
   }
  }
 }
};
Split bs;
vector<array<int,6>> sets;
struct Tag {int h,d,r,z,j,a,b,w,s;};
Tag assess(const T& c,const array<int,6>& S){
 int edge[16]={},rp[16]={},h=0,d=0,u=0,v=0,ci[6],cj[8],nz=0;
 for(int j=0;j<6;j++)rp[c[0][S[j]]]=1<<j;
 for(int j=0;j<6;j++)
  for(int i=0;i<j;i++){
   int k=c[S[i]][S[j]];
   int e=(1<<i)+(1<<j);
   if(count(edge[k])==4||(edge[k]&&rp[k]))return {-1};
   if(rp[k]){
    ci[h++]=e;
    u|=bs.bad[rp[k]+e];
   }
   if(edge[k])cj[d++]=edge[k]+e;
   edge[k]+=e;
  }
 int good=0,weak=0,score=15,finalj=8,conf=0;
 for(int j=0;j<10;j++)if(!(u>>j&1)){
  int b=0,w=0;
  for(int i=0;i<d;i++)b+=count(cj[i]&bs.masks[j])==2;
  for(int i=0;i<h;i++)w+=count(ci[i]&bs.masks[j])==1;
  finalj=min(finalj,b);
  int s=h+3*b;score=min(score,s);
  if(s<=3||(s==4&&(h+d>6||w>=2))||(h==2&&b==1)||(h==0&&b==2)||(h==5&&b==0&&h+d>=9))good++;
  if(s<=3)weak++;
  if(s==4&&w==1)conf++;
 }
 return {h,d,count(u),10-count(u),finalj,good,weak,conf,score};
}
bool work(){
 T c;string name;
 if(!(cin>>name))return false;
 for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){cin>>c[i][j];c[j][i]=c[i][j];}
 cout<<name<<" ";
 int valid=0,h3=0,h2=0,h4=0,w=0,s=0,s1=0,s2=0,all=0,one=0;
 map<pair<int,int>,array<int,5>> pr;
 for(auto S:sets){
   auto x=assess(c,S);
   if(x.h<0)continue;
   valid++;
   h2+=x.h<=2;h3+=x.h<=3;h4+=x.h<=4;
   w+=x.b>0;s+=x.a>0;
   s1+=x.a>0||x.w>=2; s2+=x.s<=6;
   one+=x.s<=7;all+=x.s<=9;
   auto &v=pr[{x.h,x.d}];
   v[0]++;v[1]+=x.b>0;v[2]+=x.a>0;v[3]+=x.a>0||x.w>=2;v[4]+=x.s<=6;
 }
 cout<<valid<<" "<<h2<<" "<<h3<<" "<<h4<<" weak "<<w<<" "<<s<<" "<<s1<<" <=6 "<<s2<<" "<<one<<" "<<all<<endl;
 if(name=="p0"||name=="f2"){
  for(auto [k,v]:pr){
    cout<<k.first<<" "<<k.second<<":";
    for(int a:v)cout<<" "<<a;
    cout<<endl;
  }
 }
 return true;
}
int main(){
 for(int i=2;i<=F;i+=2)if(count(i)==6){
  array<int,6> a;int z=0;for(int j=1;j<=15;j++)if(i>>j&1)a[z++]=j;sets.push_back(a);
 }
 while(work()){}
}
