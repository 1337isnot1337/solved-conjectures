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
