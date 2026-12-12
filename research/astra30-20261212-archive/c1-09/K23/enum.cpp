#include<bits/stdc++.h>
using namespace std;
using C=uint8_t;
using Word=array<C,5>;using Hue=array<C,6>;using Edges=array<C,10>;using Color6=array<C,15>;
int edge(int i,int j){if(i>j)swap(i,j);return j*(j-1)/2+i;}
struct Sym{ Word p;Hue a;Edges m; };
vector<Sym>sy;vector<Edges>Z;vector<vector<int>>aut;
vector<unsigned>D;
using Key=array<unsigned short,2>;
using Eq=array<Key,6>;
void triangles(){}
int ok(const C*w,int n){
 int count=0;
 for(int i=0;i<n;i++)for(int j=0;j<i;j++){
  int e[4],k=0;
  for(int v=0;v<n;v++)if(v!=i&&v!=j){
   int a=w[edge(i,v)],b=w[edge(j,v)];
   if(a==b)continue;
   int g=(1<<a)|(1<<b);
   for(int h=0;h<k;h++)if(!(e[h]&g))
     for(int t=0;t<h;t++)if((e[t]|e[h]|g)==63)return -1;
   e[k++]=g;
  }
 }
 for(int k=2;k<n;k++)for(int j=1;j<k;j++)for(int i=0;i<j;i++)
  count+=w[edge(i,j)]==w[edge(j,k)]&&w[edge(i,j)]==w[edge(i,k)];
 return count;
}
void gen(Edges &e,int k,int n,int code){
 if(k==10){
  if(D[code]!=UINT_MAX||ok(e.data(),5)<0)return;
  int id=Z.size();Z.push_back(e);aut.emplace_back();
  for(int a=0;a<int(sy.size());a++){
   const Sym&s=sy[a];Hue inv{};for(int c=0;c<6;c++)inv[s.a[c]]=c;
   int q=0;for(int j:s.m)q=q*6+inv[e[j]];
   if(D[q]!=UINT_MAX && int(D[q]>>17)!=id)abort();
   if(q==code)aut[id].push_back(a);
   D[q]=(id<<17)|a;
  }
  return;
 }
 for(int x=0;x<min(6,n+1);x++){e[k]=x;gen(e,k+1,max(n,x+1),code*6+x);}
}
void setup(){
 Word p={0,1,2,3,4};
 do{
  Hue f{0,1,2,3,4,5};
  do{
   Sym s{};s.p=p;s.a=f;
   for(int i=0;i<5;i++)for(int j=0;j<i;j++)s.m[edge(p[i],p[j])]=edge(i,j);
   sy.push_back(s);
  }while(next_permutation(f.begin(),f.end()));
 }while(next_permutation(p.begin(),p.end()));
 D.resize(60466176,UINT_MAX);
 Edges e;gen(e,0,0,0);
 cout<<"K5s "<<Z.size()<<" labeled "<<count_if(D.begin(),D.end(),[](int x){return x!=-1;})<<endl;
 FILE*g=fopen("O5.dat","wb");fwrite(Z.data(),10,Z.size(),g);fclose(g);
 FILE* fa=fopen("auts.dat","wb");
 for(auto &A:aut){
   unsigned short q=A.size();assert(q==A.size());fwrite(&q,2,1,fa);
   for(int k:A){fwrite(sy[k].p.data(),5,1,fa);fwrite(sy[k].a.data(),6,1,fa);}
 }
 fclose(fa);
}
int code(int i,const Word&r){
 int best=1<<20;
 for(int k:aut[i]){
  auto &s=sy[k];int h=0;for(int j:s.p)h=h*6+s.a[r[j]];
  best=min(best,h);
 }
 return best;
}
int main(){
 triangles();setup();
 FILE *out=fopen("S6.dat","wb"),*parts=fopen("parts.dat","wb");
 long long n=0,m=0;int cnt[21]={0};
 for(int i=0;i<int(Z.size());i++){
  if(i%200==0)cout<<"step "<<i<<" "<<n<<endl;
  Color6 w{};copy(Z[i].begin(),Z[i].end(),w.begin());Word u;
  for(int v=0;v<7776;v++){
   int a=v;for(int j=4;j>=0;j--){w[10+j]=u[j]=a%6;a/=6;}
   if(code(i,u)!=v)continue;
   int cp=ok(w.data(),6);if(cp<0)continue;
   Eq z{};z[0]={static_cast<unsigned short>(i),static_cast<unsigned short>(v)};
   bool good=1;
   for(int j=0;j<5;j++){
    int q=0;
    for(int b=1;b<5;b++)for(int a=0;a<b;a++){
     int x=a==j?u[b]:b==j?u[a]:Z[i][edge(a,b)];q=6*q+x;
    }
    if(D[q]==UINT_MAX)abort();
    int k=D[q]>>17;if(k<i){good=0;break;}
    auto &s=sy[D[q]&131071];Word h{};
    for(int l=0;l<5;l++){int a=s.p[l];h[l]=s.a[a==j?u[j]:Z[i][edge(a,j)]];}
    int c=code(k,h);
    if(k==i&&c<v){good=0;break;}
    z[j+1]={static_cast<unsigned short>(k),static_cast<unsigned short>(c)};
   }
   if(!good)continue;
   assert(cp<=20);
   n++;cnt[cp]++;C pp=cp;
   fwrite(&z,sizeof z,1,out);fwrite(&pp,1,1,parts);
  }
 }
 fclose(out);fclose(parts);cout<<"K6 orbits "<<n<<endl;
 for(int c=0;c<=20;c++)cout<<c<<"="<<cnt[c]<<" ";cout<<endl;
}
