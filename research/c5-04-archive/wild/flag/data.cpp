#include "flag.hpp"
struct Group {int k,tot;int counts[16];};
struct Node{int old,amount;};
int ocode[3000][6][16];
u64 maskof[3000];
int invperm[120][6];
vector<Group> groups;
vector<Node> nodes;
void prices(){
 for(int p=0;p<120;p++)for(int j=0;j<6;j++)invperm[p][porder[p][j]]=j;
 for(int i=0;i<bases.size();i++){
  auto &b=bases[i];int k=b.count;
  int mask[16]={};u64 r=0;
  for(int e=0;e<15;e++){
   mask[b.cols[e]]|=em[e];
   for(int f=0;f<e;f++)if(b.cols[e]==b.cols[f])r|=1ULL<<pid6[e][f];
  }
  maskof[i]=r;
  vector<int> aut;
  int cc[120][16];
  for(int p=0;p<120;p++)if(mapcode(r,p)==r){
   aut.push_back(p);
   for(int e=0;e<15;e++)cc[p][b.cols[e]]=b.cols[permEdge[p][e]];
   cc[p][k]=k;
  }
  assert(aut.size()==b.stabilizer);
  for(int j=0;j<6;j++){
   if(ocode[i][j][k])continue;
   int w=*min_element(aut.begin(),aut.end(),[&](int x,int y){return porder[x][j]<porder[y][j];});
   if(porder[w][j]<j)continue;
   Group g{};g.k=nodes.size();
   for(int c=0;c<=min(k,14);c++){
    if((mask[c]>>j&1) || ocode[i][j][c])continue;
    int id=nodes.size();nodes.push_back({(int)groups.size(),0});
    for(int p:aut){
     int &v=ocode[i][porder[p][j]][cc[p][c]];
     if(!v)nodes[id].amount+=c==k?15-k:1;
     assert(!v||v==id+1);v=id+1;
    }
    g.counts[g.tot++]=nodes[id].amount;
   }
   groups.push_back(g);
  }
 }
 cerr<<"groups "<<groups.size()<<" nodes "<<nodes.size()<<endl;
}
struct Data {uint32_t ids[36];float prior;};
FILE *out;
size_t roweightSum[16];
double weightSum[16];
void process(int n){
 if(!ntp&&assess(pairs0,ndup)<0)return;
 int cnt=1;
 Canon key[7];
 for(int d=1;d<6;d++){
  key[d]=lookup.at(pkey[d]);
  if(key[d].idx>bidx)return;
  cnt+=key[d].idx==bidx;
 }
 key[6]={(uint16_t)bidx,0};
 Data row;
 for(int d=1;d<=6;d++){
  int b=key[d].idx, p=key[d].perm;
  auto &z=bases[b];
  int cmap[15];
  fill(cmap,cmap+n,z.count);
  int v[6];
  for(int i=0;i<6;i++)v[i]=porder[p][i]+(porder[p][i]>=d);
  for(int j=1;j<6;j++)for(int i=0;i<j;i++)cmap[col[pid(v[i],v[j])]]=z.cols[pid(i,j)];
  for(int j=0;j<6;j++){
    int c=cmap[col[pid(v[j],d)]];
    int t=ocode[b][j][c];assert(t>0);
    row.ids[6*(d-1)+j]=t-1;
  }
 }
 double pr=1./(bases[bidx].stabilizer*cnt);
 for(int i=0;i<n;i++)pr*=15-i;
 for(int i=0;i<n;i++)for(int j=0;j<ccount[i];j++)pr*=15./(15-2*j);
 row.prior=pr/1.e12;
 roweightSum[bt]++;weightSum[bt]+=row.prior;
 fwrite(&row,sizeof(row),1,out);
}
int main(){
 init();initscore();lookup.reserve(340000);basegen(0,0,0);
 prices();
 ofstream x("nodes");
 for(int j=0;j<nodes.size();j++)x<<nodes[j].old<<" "<<nodes[j].amount<<"\n";
 x.close();
 out=fopen("joint.bin","wb");
 for(int i=0;i<(int)bases.size();++i){
  auto &b=bases[i];
  ndup=ntp=0;
  bidx=i;bt=b.count;
  for(int j=0;j<15;j++)add(j,b.cols[j]);
  assignstar(0,b.count);
  for(int j=14;j>=0;j--)remove_edge(j,b.cols[j]);
 }
 fclose(out);
 for(int i=0;i<=15;i++)if(roweightSum[i])cerr<<i<<" "<<roweightSum[i]<<" "<<weightSum[i]<<endl;
}
