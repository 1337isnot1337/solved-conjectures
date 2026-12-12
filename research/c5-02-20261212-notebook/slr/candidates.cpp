#include <bits/stdc++.h>
using namespace std;
constexpr int M=128;
constexpr double tol=1.e-12;
struct Diff {int i,j; double val;};
struct Dom {
 int n;
 double d[M][M]; // d[i][j] >= x_j - x_i
 void init(int N, const double*r) {
  n=N;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)d[i][j]=i==j?0:r[i]+r[j];
 }
 bool ok(Diff c)const{return d[c.i][c.j]<=c.val+tol;}
 bool poss(Diff c)const{return d[c.j][c.i]+c.val>=-tol;}
 bool add(Diff c) {
  if(!poss(c))return false;
  if(ok(c))return true;
  auto [u,v,z]=c;
  for(int i=0;i<n;i++){
   double a=d[i][u]+z;
   if(a<d[i][v]-tol){
    for(int j=0;j<n;j++)d[i][j]=min(d[i][j],a+d[v][j]);
   }
  }
  return true;
 }
};
struct Arc {int i; double t; bool operator<(Arc a)const{return t<a.t;}};
struct Solver {
 int n;double N;int v[M];double a[M],r[M],S[M];
 vector<vector<Diff>>C;
 vector<pair<Arc,Arc>> gaps; vector<pair<double,double>> span;
 int budget,used,firstCount,firstUnit;
 map<int,int> why;
 vector<vector<Arc>> lefts,rights;
 void make(double boost=0.){
  vector<Arc> A;
  double w=0;
  for(int i=1;i<=n;i++){
   double t=a[i]-floor(a[i]);
   for(int j=1;j<=v[i];j++){
    double z=(j-t)*N/v[i];
    A.push_back({i,z});
   }
   w=max(w,r[i]+1./v[i]);
  }
  sort(A.begin(),A.end());int m=A.size();
  for(int j=0;j<m;j++)A.push_back({A[j].i,A[j].t+N});
  for(int z=m/2;z<m/2+m;z++){
   auto u=A[z],h=A[z+1];
   if(h.t-u.t<tol)continue;
   vector<Arc> L,R;double le=u.t,ri=h.t;
   for(int j=z;j>=0&&A[j].t+w>=le-tol;j--){
    auto [i,t]=A[j];double e=t+1./v[i];
    if(e+r[i]<le-tol)continue;
    le=max(le,e-r[i]);L.push_back({i,e});
   }
   for(int j=z+1;j<int(A.size())&&A[j].t-w<=ri+tol;j++){
    auto [i,t]=A[j];double s=t-1./v[i];
    if(s-r[i]>ri+tol)continue;
    ri=min(ri,s+r[i]);R.push_back({i,s});
   }
   if(le>=ri-tol)continue;
   vector<Diff> cs;
   for(auto [i,e]:L)if(e+r[i]>=le-tol)
    for(auto [j,s]:R)if(s-r[j]<=ri+tol && e+r[i]+boost>=s-r[j]-tol)
     cs.push_back({i,j,e-s+boost});
   lefts.push_back(move(L));rights.push_back(move(R));span.emplace_back(le,ri); C.push_back(move(cs));gaps.push_back({u,h});
  }
 }
 bool search(const Dom& before,vector<int> todo,int depth=0){
  if(++used>budget)return false;
  Dom D=before;
  bool change=true;int unit=0;
  while(change){
   change=false;int ct=0;
   for(int h:todo){
    int l=0;Diff only;bool sat=false;
    for(auto c:C[h]){
     if(D.ok(c)){sat=true;break;}
     if(D.poss(c)){only=c;l++;if(l>1)break;}
    }
    if(sat)continue;
    if(l==0){why[h]++;return false;}
    if(l==1){
     if(!D.add(only)){why[h]++;return false;}
     change=true;unit++;
    }else todo[ct++]=h;
   }
   todo.resize(ct);
  }
  if(depth==0){firstCount=todo.size();firstUnit=unit;}
  for(int i=0;i<=n;i++)S[i]=(D.d[0][i]-D.d[i][0])*.5;
  int best=-1;double bv=-1e9;
  vector<Diff> choices;
  for(int h:todo){
   int l=0;bool ok=false;double mx=-1e9;
   for(auto c:C[h]){
    double w=S[c.i]+c.val-S[c.j];
    if(w>=-tol){ok=true;break;}
    if(D.poss(c)){l++;mx=max(mx,w);}
   }
   if(ok)continue;
   double val=-l-4*mx;
   if(val>bv){bv=val;best=h;}
  }
  if(best<0)return true;
  for(auto c:C[best])if(D.poss(c))choices.push_back(c);
  sort(choices.begin(),choices.end(),[&](Diff a,Diff b){return S[a.i]+a.val-S[a.j]>S[b.i]+b.val-S[b.j];});
  for(auto c:choices){
   Dom E=D;
   if(E.add(c)&&search(E,todo,depth+1))return true;
   if(used>=budget)break;
   if(!D.add({c.j,c.i,-c.val}))break;
  }
  return false;
 }
 void run(string tag){
  cin>>n>>N>>budget;
  assert(n<M);r[0]=0;
  for(int i=1;i<=n;i++){cin>>v[i]>>a[i]>>r[i];assert(r[i]<=1.000000001);r[i]/=v[i];}
  make();vector<int> which(C.size());iota(which.begin(),which.end(),0);
  stable_sort(which.begin(),which.end(),[&](int a,int b){return C[a].size()<C[b].size();});
  Dom D;D.init(n+1,r);
  used=firstCount=firstUnit=0;
  bool y=search(D,which);
  cout<<tag<<" "<<(y?"OK":used>=budget?"?":"-")<<" "<<C.size()<<" "<<firstCount<<" "<<firstUnit<<" "<<used<<" ";
  if(y){
   for(int i=1;i<=n;i++)cout<<v[i]<<":"<<setprecision(14)<<a[i]-S[i]*v[i]/N<<" ";
  }else if(!why.empty()){
   auto it=max_element(why.begin(),why.end(),[](auto a,auto b){return a.second<b.second;});
   auto [l,r]=gaps[it->first];
   cout<<v[l.i]<<"/"<<v[r.i]<<"@"<<fmod(l.t/N,1.)<<","<<fmod(r.t/N,1.)<<"("<<it->second<<")";
  }
  cout<<endl;
 }
};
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
struct State:Dom {int id[M][M];};
struct Sieve:Better {
 struct Why {int h;int i,j,k;};
 vector<Why> log;
 int reason(int h,int i=0,int j=0,int k=0){
  if(h==-1&&j==0&&k==0)return i;
  log.push_back({h,i,j,k});return log.size()-1;
 }
 void add(State&D,Diff c,int cause){
  auto [u,w,z]=c;
  for(int a=0;a<=n;a++){
   double y=D.d[a][u]+z;
   if(y<D.d[a][w]-tol){
    for(int b=0;b<=n;b++)if(y+D.d[w][b]<D.d[a][b]-tol){
     D.d[a][b]=y+D.d[w][b];D.id[a][b]=reason(-1,cause,D.id[a][u],D.id[w][b]);
    }
   }
  }
 }
 int implied(State&D,int h){
  int u=reason(h);
  for(auto c:C[h])if(!D.poss(c))u=reason(-1,u,D.id[c.j][c.i]);
  return u;
 }
 int mxnode;
 int solve0(State&D,vector<int> todo){
  if(++used>mxnode)return 0;
  bool change=true;
  while(change){
   change=false;int j=0;
   for(int h:todo){
    int t=0;Diff only;bool ok=false;
    for(auto c:C[h]){
     if(D.ok(c)){ok=true;break;}
     if(D.poss(c)){only=c;if(++t==2)break;}
    }
    if(ok)continue;
    if(t>1){todo[j++]=h;continue;}
    int mark=implied(D,h);if(!t)return mark;
    change=true;add(D,only,mark);
   }
   todo.resize(j);
  }
  int best=-1,ts=100000;
  double bs=-1.;
  for(int i=0;i<=n;i++)S[i]=.5*(D.d[0][i]-D.d[i][0]);
  for(int h:todo){
   int t=0;bool ok=false;double val=1e5;
   for(auto c:C[h]){
    double r=S[c.j]-S[c.i]-c.val;
    if(r<=tol){ok=true;break;}
    if(D.poss(c)){val=min(val,r);t++;if(t>ts){ok=true;break;}}
   }
   if(!ok&&(t<ts || (t==ts&&val>bs))){ts=t;bs=val;best=h;}
  }
  if(best<0)return 0;
  int proof=implied(D,best);
  for(auto c:C[best])if(D.poss(c)){
   State z=D;
   add(z,c,0);
   int u=solve0(z,todo);if(!u)return 0;
   proof=reason(-1,proof,u);
   if(D.ok(c))break;
   add(D,{c.j,c.i,-c.val},0);
  }
  return proof;
 }
 bool sat(const vector<int>& which,vector<int>& conflict,int nodes){
  State D;static_cast<Dom&>(D)=rel;memset(D.id,0,sizeof(D.id));used=0;mxnode=nodes;
  log.clear();log.push_back({-1,0,0,0});
  int mark=solve0(D,which);
  if(!mark)return true;
  vector<char> vis(mark+1),done(C.size());vis[mark]=1;
  for(int p=mark;p>0;p--)if(vis[p]){
   auto [h,i,j,k]=log[p];vis[i]=vis[j]=vis[k]=1;
   if(h>=0&&!done[h]){done[h]=1;conflict.push_back(h);}
  }
  return false;
 }
 int mode=1;bool weaken(const vector<int>& which,vector<int>& core){
  if(sat(which,core,mode))return true;
  if(core.size()<80){
   int init=max(1,used);
   for(int i=0;i<int(core.size());){
    vector<int> w=core;w.erase(w.begin()+i);vector<int> t;
    if(sat(w,t,min(2*init,12)))i++;
    else {core.swap(t);i=0;}
   }
  }
  return false;
 }

 Dom rel;
 int qt,L,hits,queries,bo,limited,unc,exam;
 double capR;
 struct Window {double a,b;};
 vector<Window> need;
 vector<VS> cores;
 VS valid;
 using U=uint64_t;static constexpr U all=~U(0);
 U mask(int q,int h){
  auto [u,v]=need[h]; // shift must belong to [-vq-1,-uq+1] up to a period
  double x=(-q*v-1.)*(64./N),y=(-q*u+1.)*(64./N);
  int l=ceil(x-.50000001),r=floor(y+.50000001),k=r-l+1;
  return k<=0?0:k>=64?all:rotl((U(1)<<k)-1,l&63);
 }
 bool initialize(int lo){
  double boost=2./lo;
  // Use a fresh copy of the constraints. Every remaining uncovered component
  // must fit inside one interval of the incoming speed.
  C.clear();gaps.clear();span.clear();lefts.clear();rights.clear();need.clear();valid.clear();cores.clear();
  make(boost);
  VS todo(C.size());iota(todo.begin(),todo.end(),0);
  stable_sort(todo.begin(),todo.end(),[&](int i,int j){return C[i].size()<C[j].size();});
  rel.init(n+1,r);
  if(propagate(rel,todo,true)<0)return false;
  need.resize(C.size());
  for(int h=0;h<int(C.size());h++){
   bool done=false;
   vector<Diff> r0;
   for(auto c:C[h]){
    c.val-=boost;
    if(rel.ok(c)){done=true;break;}
    if(rel.poss(c))r0.push_back(c);
   }
   if(done)continue;
   C[h].swap(r0);
   valid.push_back(h);
   double l=span[h].first,u=span[h].second,hi=-1e5,low=1e5;
   for(auto [i,e]:lefts[h]){
    l=max(l,e-rel.d[i][0]);hi=max(hi,e+rel.d[0][i]);
   }
   for(auto [i,e]:rights[h]){
    u=min(u,e+rel.d[0][i]);low=min(low,e-rel.d[i][0]);
   }
   if(l>=u-tol){valid.pop_back();continue;}
   need[h]={max(l,low),min(u,hi)};
   span[h]={l,u};
   if(C[h].empty())cores.push_back({h});
  }
  stable_sort(valid.begin(),valid.end(),[&](int i,int j){return C[i].size()<C[j].size();});
  return true;
 }
 bool finish(string tag,int q,int j,double phaseRadius,VS& base){
  // Solve the tiny remaining cell in the incoming runner phase.
  double y=j/64.,T=N/q;
  auto p=make_unique<Better>();auto &Z=*p;Z.mode=bo;Z.n=n+1;Z.N=N;Z.budget=budget;Z.used=0;
  Z.r[n+1]=phaseRadius/q;
  Dom D=rel;D.n=n+2;
  for(int i=0;i<=n;i++){
   D.d[i][n+1]=D.d[i][0]+Z.r[n+1];
   D.d[n+1][i]=D.d[0][i]+Z.r[n+1];
  }
  D.d[n+1][n+1]=0;
  Z.C.reserve(valid.size()+64);
  for(int h:base)Z.C.push_back(C[h]);
  for(int h:valid)if(mask(q,h)&(U(1)<<j)){
   auto [l,u]=span[h];
   int jl=floor((l-2./q)/T+y)-1,jr=ceil((u+2./q)/T+y)+1;
   // For every consecutive pair of lifts, bridge by the base arcs or reach one of the lifts.
   // This formulation holds even without fixing an anchor for the last runner.
   for(int k=jl;k<=jr;k++){
    double e=(k-y)*T+1./q,s=(k+1-y)*T-1./q;
    if(e-Z.r[n+1]>=u-tol||s+Z.r[n+1]<=l+tol)continue;
    vector<Diff> P=C[h];bool done=false;
    for(auto [i,x]:lefts[h]){
     Diff z{i,n+1,x-s};
     if(D.ok(z)){done=true;break;}
     if(D.poss(z))P.push_back(z);
    }
    if(done)continue;
    for(auto [i,x]:rights[h]){
     Diff z{n+1,i,e-x};
     if(D.ok(z)){done=true;break;}
     if(D.poss(z))P.push_back(z);
    }
    if(done)continue;
    if(P.empty())return false;
    Z.C.push_back(move(P));
   }
  }
  VS X(Z.C.size());iota(X.begin(),X.end(),0);
  stable_sort(X.begin(),X.end(),[&](int i,int j){return Z.C[i].size()<Z.C[j].size();});
  if(!Z.search2(D,X)){if(Z.used>=budget)unc++;return false;}
  cout<<tag<<"_"<<q<<"."<<j<<" OK "<<Z.C.size()<<" "<<Z.firstCount<<" "<<Z.firstUnit<<" "<<Z.used;
  for(int i=1;i<=n;i++)cout<<" "<<v[i]<<":"<<setprecision(14)<<a[i]-Z.S[i]*v[i]/N;
  cout<<" "<<q<<":"<<setprecision(14)<<y-Z.S[n+1]*q/N<<endl;
  return true;
 }
 bool step(string tag,int lo,int hi,int m){
  double R=N/128.;
  for(int q=lo;q<=hi&&exam<m;q++){
   if(find(v+1,v+n+1,q)!=v+n+1)continue;
   U allowed=all;
   // Existing cores rule out most speeds and initial phase cells together.
   for(int p=0;allowed&&p<int(cores.size());p++){
    U g=0;for(int h:cores[p])g|=mask(q,h);
    allowed&=g;
   }
   while(allowed&&exam<m){
    int j=countr_zero(allowed);
    VS base;base.reserve(valid.size());
    for(int h:valid)if(!(mask(q,h)&(U(1)<<j)))base.push_back(h);
    VS core;
    queries++;
    if(!weaken(base,core)){
     U g=0;for(int h:core)g|=mask(q,h);
     allowed&=g;
     cores.push_back(move(core));
     limited++;
     continue;
    }
    exam++;
    if(finish(tag,q,j,R,base)){
     hits++;
     if(!getenv("ALL"))return true;
    }
    allowed&=allowed-1;
   }
  }
  return false;
 }
 void scan(string tag,int maxV,int minV,int maxChecks,int nodes){
  cin>>n>>N>>budget;
  assert(n<M-1);r[0]=0;
  for(int i=1;i<=n;i++){cin>>v[i]>>a[i]>>r[i];r[i]/=v[i];}
  mode=nodes;bo=3;exam=queries=limited=unc=hits=0;
  double start=double(clock())/CLOCKS_PER_SEC;
  int u=minV,cutoff=maxV+1,rounds=0;
  for(int s:{1,48,96,140,190,270,400,640,960,1450,2300,3600,5600,10000,maxV}){
   if(s<u&&s!=1)continue;
   int hi=s==1?min(maxV,47):min(maxV,2*s-1);
   if(hi<u)continue;
   bool ok=initialize(u);rounds++;
   if(getenv("DETAIL"))cerr<<tag<<" ["<<u<<","<<hi<<"] "<<ok<<" active "<<valid.size()<<" hard "<<cores.size()<<" tested "<<exam<<" probes "<<queries<<endl;
   if(!ok){cutoff=u;break;}
   if(step(tag,u,hi,maxChecks)||hi>=maxV||exam>=maxChecks)break;
   u=hi+1;
  }
  cerr<<tag<<" bound "<<cutoff<<" rounds "<<rounds<<" bans "<<limited<<" exact "<<exam<<" unknown "<<unc<<" hit "<<hits<<" dt "<<double(clock())/CLOCKS_PER_SEC-start<<endl;
 }
};
int main(int argc,char**argv){
 string tag;
 while(cin>>tag){
  auto p=make_unique<Sieve>();
  p->scan(tag,argc>1?atoi(argv[1]):640,argc>2?atoi(argv[2]):1,argc>3?atoi(argv[3]):128,argc>4?atoi(argv[4]):20);
 }
}
