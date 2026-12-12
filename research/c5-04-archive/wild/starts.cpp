#include<bits/stdc++.h>
using namespace std;
using A = array<int,16>;
using F = array<A,16>;
int bit(int x){ return __builtin_popcount((unsigned)x); }
int part[10], P[128];
struct Profile {
 int tot=0,sol=0,mn=100;
 array<int,64> scores{};
 array<int,16> wins{};
};
int test(const F& f,int six,Profile &z){
 int mask[16]={},rt[16]={};
 for(int i=0;i<7;++i)for(int j=0;j<i;j++){
  int x=P[1<<i],y=P[1<<j];
  int c=f[x][y];mask[c]|=(1<<i)|(1<<j);
  if(j==0)rt[c]=(1<<i);
 }
 int h=0,d=0,n=0,ban=0,H[7],RR[7],D[9];
 for(int c=1;c<=15;c++){
  if(bit(mask[c])>=6)return -1;
  if(bit(mask[c])==4) {
   if(rt[c])H[h]=mask[c]^1,RR[h++]=rt[c];
   else D[d++]=127^mask[c];
  }
  if(mask[c])n++;
 }
 int best=100,narrow=0,win=0;
 for(int a:part){
  int w=0,u=0,j=0;
  for(int k=0;k<h;k++){
   int t=(H[k]&a);if(t==H[k]||!t){u=1;break;}
   w+=bit((H[k]^RR[k])&a)==1;
  }
  if(u)continue;
  for(int k=0;k<d;k++)j+=bit(D[k]&a)==1;
  int s=36+h+3*j;
  best=min(best,s);z.scores[s]++;
  if(s<=39 || (s==40&&(h==1||n<15||w>=2)) || (s==41&&(j==1||n<=12)) || (s==42&&j==2))win++;
  if(s==40&&w==1)narrow++;
 }
 z.tot++;win+=narrow>=2;z.sol+=(win>0);z.mn=min(z.mn,best);
 z.wins[h]+=(win>0);return best;
}
Profile check(const F &f) {
 Profile z;
 for(int s=1;s<65536;s+=2)if(bit(s)==7){
  int k=0;
  for(int i=0;i<16;++i)if(s>>i&1)P[1<<k++]=i;
  test(f,s,z);
 }
 return z;
}
int main(){
 int t=0;
 for(int i=2;i<128;i+=4)if(bit(i)==3)part[t++]=i;
 F f{};string s;
 while(cin>>s){
  for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)cin>>f[i][j],f[j][i]=f[i][j];
  for(int i=0;i<16;++i){set<int> u(f[i].begin(),f[i].end());assert(u.size()==16);}
  auto p=check(f);cout<<s<<" admissible "<<p.tot<<" settled "<<p.sol<<" min "<<p.mn<<" starts";for(int k=36;k<44;k++)cout<<" "<<p.scores[k];cout<<" by_h";for(int k=0;k<7;k++)cout<<" "<<p.wins[k];cout<<endl;
 }
}
