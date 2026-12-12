#define main unused
#include "gen.cpp"
#undef main
int part[6];
unsigned long long ctot;
vector<pair<int,int>> L;
bool saveall;
void ext(int p=0){
 if(p==L.size()){
  ctot++;if(saveall){for(int i=0;i<p;i++)cout<<char(48+a[i]);cout<<'\n';}
  return;
 }
 auto [i,j]=L[p];int u=part[i],v=part[j];
 for(int c=0;c<6;c++)if(ok[u][v][c]){
  int q=0;
  while(q<i&&ok[c][a[pos(q,i)]][a[pos(q,j)]])++q;
  if(q==i){a[p]=c;ext(p+1);}
 }
}
int main(int argc,char**argv){
 init();string word=argv[1];saveall=argc>2;
 for(int i=0;i<word.size();i++)part[i]=word[i]-48;
 for(int j=0;j<word.size();j++)for(int i=0;i<j;i++)L.emplace_back(i,j);
 ext();cerr<<word<<" count "<<ctot<<"\n";
}
