#include "box.h"
// Extract unsatisfiable subsets of the base interval constraints, including splits.
struct State:Dom {int id[M][M];};
struct Sieve:Solver {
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
  State D;D.init(n+1,r);memset(D.id,0,sizeof(D.id));used=0;mxnode=nodes;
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

 void go(string tag,int V,int lo,int cap,double wid){
  cin>>n>>N>>budget;
  assert(n<M-1);r[0]=0;
  for(int i=1;i<=n;i++){cin>>v[i]>>a[i]>>r[i];r[i]/=v[i];}
  make();vector<int> which(C.size());iota(which.begin(),which.end(),0);
  stable_sort(which.begin(),which.end(),[&](int x,int y){return C[x].size()<C[y].size();});
  vector<vector<int>> bans;
  int cnt=0,tries=0,valid=0,timeout=0;
  int K=ceil(N/(2*wid));double R=N/(2*K);
  auto hit=[&](double q,double y,int h){
   auto [l,u]=span[h];
   double L=(q*l-1.-R)/N+y,U=(q*u+1.+R)/N+y;
   return ceil(L-1.e-10)<=U+1.e-10;
  };
  for(int q=lo;q<=V && tries<cap;q++){
   if(find(v+1,v+n+1,q)!=v+n+1)continue;
   for(int j=0;j<K&&tries<cap;j++){
    double y=double(j)/K;
    cnt++;
    bool dead=false;
    for(auto& core:bans){
     bool touch=false;
     for(int h:core)if(hit(q,y,h)){touch=true;break;}
     if(!touch){dead=true;break;}
    }
    if(dead)continue;
    vector<int> w;w.reserve(which.size());
    for(int h:which)if(!hit(q,y,h))w.push_back(h);
    vector<int> ban;
    if(!weaken(w,ban)){
     if(getenv("CORES")&&bans.size()<20){
      cerr<<tag<<" "<<q<<"."<<j<<" core "<<ban.size()<<":";
      for(int h:ban)cerr<<" "<<v[gaps[h].first.i]<<"/"<<v[gaps[h].second.i]<<"@"<<setprecision(6)<<fmod(span[h].first/N,1.);
      cerr<<endl;
     }
     bans.push_back(move(ban));continue;
    }
    tries++;
    Solver Z;
    Z.n=n+1;Z.N=N;Z.budget=budget;Z.used=0;
    for(int i=0;i<=n;i++){Z.r[i]=r[i];Z.a[i]=a[i];Z.v[i]=v[i];}
    Z.v[n+1]=q;Z.r[n+1]=R/q;Z.a[n+1]=y;
    Z.make();
    vector<int> A(Z.C.size());iota(A.begin(),A.end(),0);
    stable_sort(A.begin(),A.end(),[&](int x,int y){return Z.C[x].size()<Z.C[y].size();});
    Dom D;D.init(n+2,Z.r);
    if(Z.search(D,A)){
     cout<<tag<<"_"<<q<<"."<<j<<" OK "<<Z.C.size()<<" "<<Z.firstCount<<" "<<Z.firstUnit<<" "<<Z.used;
     for(int i=1;i<=n+1;i++)cout<<" "<<Z.v[i]<<":"<<setprecision(14)<<Z.a[i]-Z.S[i]*Z.v[i]/N;
     cout<<endl;valid++;
     if(!getenv("ALL"))goto done;
    }else if(Z.used>=budget)timeout++;
   }
  }
  done:
  cerr<<tag<<" candidates "<<cnt<<" cores "<<bans.size()<<" exact "<<tries<<" unknown "<<timeout<<" hit "<<valid<<" CPU "<<double(clock())/CLOCKS_PER_SEC<<endl;
 }
};
int main(int argc,char**argv){
 string tag;
 while(cin>>tag){
  auto s=make_unique<Sieve>();s->mode=argc>5?atoi(argv[5]):35;s->go(tag,argc>1?atoi(argv[1]):500,argc>2?atoi(argv[2]):1,argc>3?atoi(argv[3]):250,argc>4?atof(argv[4]):.87);
 }
}
