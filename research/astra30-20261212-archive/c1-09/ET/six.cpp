#define NO_COUNT
#include "count6.cpp"
using Word=array<unsigned char,5>;
using Hue=array<unsigned char,6>;
using Edges=array<unsigned char,10>;
struct Sym{ Word p;Hue a;Edges m; };
vector<Sym>sy;
vector<int>aut[6222];
int edge(int i,int j){if(i>j)swap(i,j);return j*(j-1)/2+i;}
using Key=array<unsigned short,2>; // parent and code for extension
using Eq=array<Key,6>;
vector<unsigned> D;
void setup(){
 Word p={0,1,2,3,4};
 do{
  Word f={0,1,2};
  do{
   Sym s{};s.p=p;
   for(int i=0;i<6;i++)s.a[i]=f[i%3]+(i>=3)*3;
   for(int i=0;i<5;i++)for(int j=0;j<i;j++)s.m[edge(p[i],p[j])]=edge(i,j);
   sy.push_back(s);
  }while(next_permutation(f.begin(),f.begin()+3));
 }while(next_permutation(p.begin(),p.end()));
 D.resize(60466176,UINT_MAX);
 // sym given by transformed read: hue a applied to G[p[i],p[j]] gives representative Z_0
 for(int i=0;i<6222;i++){
  int key=0;for(int x:Z[i])key=6*key+x;
  for(int k=0;k<(int)sy.size();k++){
   const Sym&s=sy[k];Hue inv{};
   for(int c=0;c<6;c++)inv[s.a[c]]=c;
   int q=0;for(int j:s.m)q=q*6+inv[Z[i][j]];
   if(D[q]!=UINT_MAX && (D[q]>>10)!=(unsigned)i)abort();
   if(key==q)aut[i].push_back(k);
   D[q]=(i<<10)|k;
  }
 }
}
int code(int i,const R&r){
 int best=1<<20;
 for(int k:aut[i]){
  auto &s=sy[k];
  int h=0;for(int j:s.p)h=h*6+s.a[r[j]];
  best=min(best,h);
 }
 return best;
}
int main(){
 init();setup();
 FILE *out=fopen("S6.dat","wb");long long n=0,m=0;int cnt[6];
 for(int i=0;i<6222;i++){
  rows.clear();R r;go(i,0,r);
  for(auto &u:rows){
   int id=code(i,u);int v=0;for(int x:u)v=6*v+x;
   if(id!=v)continue;
   Eq z{};z[0]={static_cast<unsigned short>(i),static_cast<unsigned short>(v)};
   bool good=1;
   for(int j=0;j<5;j++){
    // delete j and replace it with the original sixth
    int q=0;
    for(int b=1;b<5;b++)for(int a=0;a<b;a++){
      int x=a==j?u[b]:b==j?u[a]:Z[i][edge(a,b)];q=6*q+x;
    }
    if(D[q]==UINT_MAX)abort();
    int k=D[q]>>10;
    if(k<i){good=0;break;}
    auto &s=sy[D[q]&1023];R h;
    for(int l=0;l<5;l++){int a=s.p[l];h[l]=s.a[a==j?u[j]:Z[i][edge(a,j)]];}
    int c=code(k,h);
    if(k==i&&c<v){good=0;break;}
    z[j+1]={static_cast<unsigned short>(k),static_cast<unsigned short>(c)};
   }
   if(!good)continue;
   n++;
   fwrite(&z,sizeof z,1,out);
  }
 }
 fclose(out);cout<<"orbits "<<n<<endl;
 FILE* fa=fopen("auts.dat","wb");
 for(int i=0;i<6222;i++){
  unsigned short q=aut[i].size();fwrite(&q,2,1,fa);
  for(int k:aut[i]){unsigned short h=k;fwrite(&h,2,1,fa);}
 }
 fclose(fa);
}
