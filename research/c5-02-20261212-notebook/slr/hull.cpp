#include "box.h"
using VS=vector<int>;
constexpr int SIZ=160;
struct Better:Solver{
 int mode=0;int cuts=0;int original=0;
 // one representative per identical or dominated clause (only tests earlier shorter lists)
 void filter(){
  vector<vector<Diff>> out;
  sort(C.begin(),C.end(),[](auto&a,auto&b){return a.size()<b.size();});
  vector<VS> byEdge((n+1)*(n+1));
  for(auto&G:C){
   bool redundant=false;
   for(auto c:G){
    if(c.i==c.j && c.val>=-tol){redundant=true;break;}
    for(int k:byEdge[c.i*(n+1)+c.j]){
     bool match=true;
     for(auto d:out[k]){
      bool sub=false;
      for(auto z:G)if(z.i==d.i && z.j==d.j && z.val>=d.val-tol){sub=true;break;}
      if(!sub){match=false;break;}
     }
     if(match){redundant=true;break;}
    }
    if(redundant)break;
   }
   if(redundant)continue;
   int id=out.size();
   if(!G.empty()&&G.size()<=12){
    auto h=*min_element(G.begin(),G.end(),[&](auto l,auto u){return byEdge[l.i*(n+1)+l.j].size()<byEdge[u.i*(n+1)+u.j].size();});
    byEdge[h.i*(n+1)+h.j].push_back(id);
   }
   out.push_back(move(G));
  }
  C.swap(out);
 }
 void resolve2(){
  int f=C.size();
  vector<vector<pair<int,double>>> by((n+1)*(n+1));
  for(int h=0;h<f;h++){
   auto g=C[h];
   if(g.size()>8)continue;
   for(auto a:g){
    if(a.i==a.j)continue;
    for(auto [b,y]:by[a.j*(n+1)+a.i]){
     if(y+a.val>=-tol)continue;
     if(g.size()+C[b].size()>9)continue;
     auto z=g;z.insert(z.end(),C[b].begin(),C[b].end());
     erase_if(z,[&](Diff e){return (e.i==a.i&&e.j==a.j)||(e.j==a.i&&e.i==a.j);});
     C.push_back(move(z));cuts++;
    }
    by[a.i*(n+1)+a.j].emplace_back(h,a.val);
   }
  }
 }
 // Hull propagation. Every disjunct entails its new shortest path for u,v.
 int propagate(Dom&D,VS&todo,bool hull){
  bool change=true;int actions=0;
  while(change){
   change=false;int ct=0;
   for(int h:todo){
    Diff live[24];int q=0;bool ok=false;
    for(auto e:C[h]){
     if(D.ok(e)){ok=true;break;}
     if(D.poss(e)){
      if(q<24)live[q]=e;
      q++;
      if(q>=2&&!hull)break;
     }
    }
    if(ok)continue;
    if(q==0)return -1;
    if(q==1){
     if(!D.add(live[0]))return -1;
     change=true;actions++;continue;
    }
    todo[ct++]=h;
    if(hull&&q<=9){
     int L[10]={0},R[10]={0},p=1,b=1;
     for(int k=0;k<q;k++){
      if(find(L,L+p,live[k].i)==L+p)L[p++]=live[k].i;
      if(find(R,R+b,live[k].j)==R+b)R[b++]=live[k].j;
     }
     for(int j=0;j<p;j++)for(int x=0;x<b;x++){
      int u=L[j],v=R[x];if(u==v)continue;
      double best=-1.e5,c=D.d[u][v]-tol;
      for(int k=0;k<q;k++){
       auto [a,e,w]=live[k];
       best=max(best,D.d[u][a]+w+D.d[e][v]);
       if(best>=c)break;
      }
      if(best<c){
       if(!D.add({u,v,best}))return -1;
       change=true;actions++;
      }
     }
    }
   }
   todo.resize(ct);
   if(actions>5000)break;
  }
  return actions;
 }
 double cand[128][128];unsigned stamp[128][128]={},seq=0;
 int head=0,root=0;
 bool search2(Dom&D,VS todo,int depth=0){
  if(++used>budget)return false;
  int t=propagate(D,todo,false);
  if(t<0)return false;
  if(mode&1 && (depth==0 || (depth<=4 && mode&2)|| (mode&4))){
   int u=propagate(D,todo,true);
   if(u<0)return false;
   t+=u;
  }
  if(!depth){firstCount=todo.size();firstUnit=t;}
  for(int i=0;i<=n;i++)S[i]=.5*(D.d[0][i]-D.d[i][0]);
  double best=-1.e30;
  int g=-1,hits=0;
  ++seq;
  for(int h:todo){
   bool done=false;int m=0;double val=-1000;
   for(auto e:C[h]){
    double v=S[e.i]+e.val-S[e.j];
    if(v>=-tol){done=true;break;}
    if(D.poss(e)){m++;val=max(val,v);}
   }
   if(done)continue;
   if(!m)return false;
   if(mode&8){
    for(auto e:C[h])if(D.poss(e)){
     if(stamp[e.i][e.j]!=seq){stamp[e.i][e.j]=seq;cand[e.i][e.j]=0;}
     cand[e.i][e.j]+=1./(m*(m-1)+1);
    }
   }
   double cost=-m-4*val;
   if(cost>best){best=cost;g=h;}
   hits++;
  }
  if(!depth){root=hits;head=g;}
  if(!hits)return true;
  vector<Diff> branch;
  for(auto e:C[g])if(D.poss(e))branch.push_back(e);
  auto score=[&](Diff z){return S[z.i]+z.val-S[z.j]+(mode&8?.1*cand[z.i][z.j]:0);};
  sort(branch.begin(),branch.end(),[&](Diff a,Diff b){return score(a)>score(b);});
  for(auto e:branch){
   Dom T=D;
   if(T.add(e)&&search2(T,todo,depth+1))return true;
   if(used>=budget||!D.add({e.j,e.i,-e.val}))break;
  }
  return false;
 }
 void go(const string&tag,int U){
  cin>>n>>N>>budget; if(U)budget=U;
  assert(n<M);r[0]=0;
  for(int i=1;i<=n;i++){cin>>v[i]>>a[i]>>r[i];assert(r[i]<=1.000000001);r[i]/=v[i];}
  make();original=C.size();
  if(mode&16)filter();
  if(mode&32){resolve2();filter();}
  VS A(C.size());iota(A.begin(),A.end(),0);
  stable_sort(A.begin(),A.end(),[&](int x,int y){return C[x].size()<C[y].size();});
  Dom D;D.init(n+1,r);
  used=firstCount=firstUnit=0;
  bool y=search2(D,A);
  cout<<tag<<" "<<(y?"OK":used>=budget?"?":"-")<<" "<<C.size()<<" "<<firstCount<<" "<<firstUnit<<" "<<used;
  if(y){for(int i=1;i<=n;i++)cout<<" "<<v[i]<<":"<<setprecision(14)<<a[i]-S[i]*v[i]/N;}
  else cout<<" root "<<root<<" cuts "<<cuts<<" CPU "<<double(clock())/CLOCKS_PER_SEC;
  cout<<endl;
 }
};
int main(int argc,char**argv){
 string tag;
 while(cin>>tag){
  auto z=make_unique<Better>();
  z->mode=argc>1?atoi(argv[1]):49;
  z->go(tag,argc>2?atoi(argv[2]):0);
 }
}
