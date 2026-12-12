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
 vector<pair<Arc,Arc>> gaps;
 int budget,used,firstCount,firstUnit;
 map<int,int> why;
 void make(){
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
    for(auto [j,s]:R)if(s-r[j]<=ri+tol && e+r[i]>=s-r[j]-tol)
     cs.push_back({i,j,e-s});
   C.push_back(move(cs));gaps.push_back({u,h});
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
int main(){
 string tag;
 while(cin>>tag){
  auto s=make_unique<Solver>();s->run(tag);
 }
}
