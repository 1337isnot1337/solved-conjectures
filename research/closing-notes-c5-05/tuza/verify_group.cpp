#include <bits/stdc++.h>
using namespace std;
map<string,map<string,int>> val;
string canon(string s) {
 string b=s,p="012";
 do{string t=s; for(char&c:t)c=p[(c-48)%3]+(c>='3'?3:0);b=min(b,t);}while(next_permutation(p.begin(),p.end()));
 return b;
}
bool allowed(string s){
 int i=s[0]%3,j=s[1]%3,k=s[2]%3;
 if(s[0]==s[1]||s[1]==s[2]||s[0]==s[2])return true;
 if(i==j)return s[2]<'3';if(i==k)return s[1]<'3';if(j==k)return s[0]<'3';
 return ((s[0]>='3')+(s[1]>='3')+(s[2]>='3'))%2==0;
}
string word(int n,int r){
 string w(n,'0');for(int i=n;i-->0;)w[i]+=r%6,r/=6;return w;
}
int score(string y,string u){
 string ar{y[0],u[0]},ars=ar+u[1],rs=u.substr(0,2);
 int v=val["u"][canon(y+u[0])]+val["pair"][canon(ar)]-val["pair"][canon(rs)]+val["permutation"][canon(ars)];
 for(int i:{1,2})v+=val[to_string(i+1)][canon(string{y[i],u[0],u[i+1]})]-val[to_string(i+1)][canon(ars)];
 return v+val["double"][canon(y.substr(0,2)+u.substr(0,3))]-val["double"][canon(string{y[1],y[3],u[0],u[2],u[4]})];
}
int main(){
 string c,w;int v;while(cin>>c>>w>>v)val[c][w]=v;
 for(int i=0;i<216;++i){w=word(3,i);sort(w.begin(),w.end());int s=0;
 do{s+=val["permutation"][canon(w)];}while(next_permutation(w.begin(),w.end()));assert(s==0);}
 int N=0,L=0,mn=INT_MAX,relax=0;
 for(int n=0;n<1296;++n){
  string y=word(4,n);
  if(!allowed(y.substr(0,3))||!allowed(y.substr(0,1)+y.substr(2)))continue;
  int z=0;for(char a='0';a<='5';a++)z+=val["u"][canon(y+a)];assert(!z);
  ++N;vector<array<int,3>> a;
  for(int ix=0;ix<7776;ix++){
   string u=word(5,ix);bool good=true;
   for(int i=0;i<5&&good;i++)for(int j=0;j<i&&good;j++)good&=allowed(string{u[i],u[j],y[i-j-1]});
   if(!good)continue;
   int b=score(y,u);reverse(u.begin(),u.end());b+=score(y,u);
   a.push_back({ix/6,ix%1296,b});++L;
  }
  int d[1296]={};
  for(int r=1;;r++){
   bool any=false;for(auto [x,z,q]:a)if(d[x]>d[z]+q-16)d[x]=d[z]+q-16,any=true;
   if(!any){relax=max(relax,r);break;}
   assert(r<=1296);
  }
  for(auto [x,z,q]:a)mn=min(mn,d[z]+q-d[x]);
 }
 cout<<N<<" color words; "<<L<<" extensions; "<<mn<<" lower; "<<relax<<" passes\n";
}
