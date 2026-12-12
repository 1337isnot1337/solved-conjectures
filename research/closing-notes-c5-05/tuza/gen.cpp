#include <bits/stdc++.h>
using namespace std;
using Vi=vector<int>;
struct Perm{
 int p[6],c[6],e[15];
};
bool ok[6][6][6];
int pos(int i,int j) { if(i>j) swap(i,j); return j*(j-1)/2+i; }
vector<Perm> perm[7];
void init(){
 set<string> fam={"012","013","014","023","025","045","124","125","135","234"};
 for(int x=0;x<6;x++)for(int y=0;y<6;y++)for(int z=0;z<6;z++){
  string s={char('0'+x),char('0'+y),char('0'+z)}; sort(s.begin(),s.end());
  ok[x][y][z]=x==y||x==z||y==z||fam.count(s);
 }
 for(int n=1;n<=6;n++){
  Perm t{};
  iota(t.p,t.p+n,0);
  do{
   for(int j=1;j<n;j++) for(int i=0;i<j;i++) t.e[pos(i,j)]=pos(t.p[i],t.p[j]);
   iota(t.c,t.c+3,0);
   do{
    for(int i=0;i<3;i++)t.c[i+3]=t.c[i]+3;
    perm[n].push_back(t);
   }while(next_permutation(t.c,t.c+3));
  }while(next_permutation(t.p,t.p+n));
 }
}
int a[16]; long long countpat[7]; ofstream out[7];
bool canon(int n){
 int len=pos(0,n);
 for(auto &t:perm[n]){
  for(int e=0;e<len;e++){
   int z=t.c[a[t.e[e]]];
   if(z>a[e]) break;
   if(z<a[e]) return false;
  }
 }
 return true;
}
int lim=5;
void gen(int n=1,int i=0){
 if(i<n){
  for(int c=0;c<6;c++){
   int j=0;
   while(j<i&&ok[a[pos(j,i)]][a[pos(j,n)]][c])j++;
   if(j<i)continue;
   a[pos(i,n)]=c; gen(n,i+1);
  }
 }else if(canon(n+1)){
  countpat[n+1]++;
  for(int j=0;j<pos(0,n+1);j++) out[n+1]<<a[j]; out[n+1]<<'\n';
  if(n+1<lim) gen(n+1);
 }
}
int main(int argc,char**argv){
 if(argc>=2)lim=atoi(argv[1]);
 init();for(int j=2;j<=lim;j++) out[j].open("k"+to_string(j));
 gen();for(int j=2;j<=lim;j++) cerr<<j<<" "<<countpat[j]<<"\n";
}
