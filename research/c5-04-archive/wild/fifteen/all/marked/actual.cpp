#define RAW_ONLY
#include "mk.cpp"
int main(){
 top(); vector<long long> cnt(pairs.size());
 vector<int> sz(sorts.size());
 for(int a:values)sz[cat[a]]++;
 for(int i=0;i<sorts.size();i++)for(int b:values)cnt[get(sorts[i],b)]+=sz[i];
 for(int i:cnt)cout<<i<<" ";cout<<"\n";
 string name;
 while(cin>>name){
  int t[16][16]={};
  for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){
   int k;cin>>k;t[k][i]=j;t[k][j]=i;
  }
  vector<long long> f(pairs.size());
  bool ok=true;
  for(int c=1;c<16;c++){
   int v[16]={},u=0;v[t[c][0]]=R;
   for(int i=1;i<16;i++)if(t[c][i]>i){v[i]=1<<u++; v[t[c][i]]=1<<u++;}
   int seen[1<<15]={};V sets;
   for(int k=1;k<16;k++){
    int g[7]={},q=0;
    for(int i=1;i<16;i++)if(t[k][i]>i)g[q++]=v[i]|v[t[k][i]];
    assert(q==7);
    for(int i=0;i<7;i++){
     sets.push_back(v[t[k][0]]|g[i]);
     for(int j=0;j<i;j++)for(int l=0;l<j;l++)sets.push_back(g[i]|g[j]|g[l]);
    }
   }
   for(int i:sets)if(seen[i]++)ok=false;
   if(!ok)break;
   for(int i:sets)for(int j:sets)f[get(i,j)]++;
  }
  cerr<<name<<" "<<ok<<endl;
  if(ok){for(long long i:f)cout<<i<<" ";cout<<"\n";}
  if(name=="p2")break;
 }
}
