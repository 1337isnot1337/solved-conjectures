#define main s6main
#include "six.cpp"
#undef main
int main(){
 init();setup();
 const int n=565359;
 vector<Eq> base(n);FILE *f=fopen("S6.dat","rb");if(fread(base.data(),sizeof(Eq),n,f)!=n)abort();fclose(f);
 vector<int> look(6222*7776,-1);
 for(int z=0;z<n;z++)for(auto &a:base[z]){
  int &k=look[a[0]*7776+a[1]];if(k!=-1&&k!=z)abort();k=z;
 }
 fprintf(stderr,"all ids %zu\n",count_if(look.begin(),look.end(),[](int k){return k>=0;}));
 f=fopen("cardmap.dat","wb");fwrite(look.data(),4,look.size(),f);fclose(f);
 vector<int> tot(n,0);FILE*h=fopen("support.dat","wb");
 int m;while(cin>>m){
  vector<vector<int>> G(m,vector<int>(m));
  for(auto&t:G)for(int &c:t)cin>>c;
  array<int,6> a{};vector<int>T(n,0);
  auto go=[&](auto&&self,int j)->void{
   if(j==6){
    int w=0;
    for(int i=0;i<5;i++)for(int k=0;k<i;k++)w=6*w+G[a[k]][a[i]];
    if(D[w]==UINT_MAX)abort();
    int id=D[w]>>10;auto&s=sy[D[w]&1023];R r;
    for(int k=0;k<5;k++)r[k]=s.a[G[a[s.p[k]]][a[5]]];
    int u=look[7776*id+code(id,r)];if(u==-1)abort();
    int f=720,d=1;for(int k=1;k<6;k++)if(a[k]==a[k-1]){d++;f/=d;}else d=1;
    T[u]+=f;tot[u]+=f;
    return;
   }
   for(a[j]=j?a[j-1]:0;a[j]<m;a[j]++)self(self,j+1);
  };go(go,0);
  printf("%d order %d per %ld total %ld\n",m,accumulate(T.begin(),T.end(),0),n-count(T.begin(),T.end(),0),n-count(tot.begin(),tot.end(),0));fflush(stdout);
  fwrite(T.data(),4,n,h);
 }
 fclose(h);
}
