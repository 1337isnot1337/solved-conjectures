// Independent check of a_j(k), see Section 9 of PROOF.md.
// A path p -> J -> q on the (j+2)-punctured sphere is stored as the list of its 2^j full resolutions. Each one is an arc
// from p to q, given by a reduced word in the free group of the plane minus N = j+1 points (one point of J is at infinity).
// D(X,Y) is computed from the definition: the largest crossing number over all pairs of resolutions.
//
// usage: chk j k slack few|all part base   search among the paths that visit the point at infinity in position part (0..j-1);
//                                          writes those with D(X0,Y) <= k to the file base<part>
//        chk j k merge base                merges the j files, prints the distribution of D and the largest clique
// The search applies half twists and keeps the paths with D(X0,Y) <= k + slack. "all" uses more twists per step than "few".
#include <bits/stdc++.h>
using namespace std; typedef vector<signed char> W; typedef vector<W> Path;
int j,k,N,NP;
struct St{ vector<signed char> ord; Path r; }; // ord: names of the points on the line; r: resolutions
void app(W&n,int x){ if(n.size()&&n.back()==-x) n.pop_back(); else n.push_back(x); }
void img(W&n,int x,int i,bool pos){ int a=abs(x),s=x>0?1:-1; if(pos){ if(a==i){ app(n,i);app(n,s*(i+1));app(n,-i);} else if(a==i+1) app(n,s*i); else app(n,x);} else { if(a==i) app(n,s*(i+1)); else if(a==i+1){app(n,-(i+1));app(n,s*i);app(n,i+1);} else app(n,x);} }
St tw(const St&S,int i,bool pos){ St T; T.ord=S.ord; int pp=0,qq=0; for(int a=0;a<N;a++){ if(S.ord[a]==0)pp=a+1; if(S.ord[a]==1)qq=a+1; } swap(T.ord[i-1],T.ord[i]); int p2=0,q2=0; for(int a=0;a<N;a++){ if(T.ord[a]==0)p2=a+1; if(T.ord[a]==1)q2=a+1; }
  auto hh=[&](int a){ if(pos) return a==i?i:0; return a==i+1?-(i+1):0; };
  for(auto&w:S.r){ W n; if(hh(pp)) app(n,-hh(pp)); for(int x:w) img(n,x,i,pos); if(hh(qq)) app(n,hh(qq)); size_t a=0,b=n.size(); while(a<b&&abs(n[a])==p2)a++; while(b>a&&abs(n[b-1])==q2)b--; T.r.push_back(W(n.begin()+a,n.begin()+b)); } return T; }
typedef vector<pair<signed char,signed char>> A; bool side(int x){return x%3!=1&&x<3*N;} inline int cc(int f,int x){int d=x-f;return d<0?d+NP:d;}
A mk(int p,const W&w,int q){ A a; int cur=3*(p-1)+1; for(int x:w){int i=abs(x);int in=x>0?3*(i-1):3*(i-1)+2,out=x>0?3*(i-1)+2:3*(i-1);a.push_back({cur,in});cur=out;} a.push_back({cur,3*(q-1)+1}); return a; }
A rv(const A&a){A r;for(int i=(int)a.size()-1;i>=0;i--)r.push_back({a[i].second,a[i].first});return r;}
int runs(const A&x,const A&y){int c=0;for(size_t i=0;i<x.size();i++)for(size_t l=0;l<y.size();l++){int ix=x[i].first,iy=y[l].first,o=x[i].second;if(ix==iy||o!=y[l].second||!side(o))continue;bool f=cc(o,ix)<cc(o,iy);size_t a=i+1,b=l+1;while(x[a].second==y[b].second&&side(x[a].second)){a++;b++;}int ox=x[a].second,oy=y[b].second;if(ox==oy)continue;int in=x[a].first;if(f==(cc(in,ox)<cc(in,oy)))c++;}return c;}
int isec(const A&x,const A&y,const A&yr){int c=runs(x,y)+runs(x,yr);for(auto&u:x)for(auto&v:y){int a=u.first,b=u.second,p=v.first,e=v.second;if(a==p||a==e||b==p||b==e)continue;if((cc(a,p)<cc(a,b))!=(cc(a,e)<cc(a,b)))c++;}return c;}
struct G{ vector<A> f,r; };
int main(int ac,char**av){ j=atoi(av[1]);k=atoi(av[2]);bool merge=string(av[3])=="merge"; int slack=merge?0:atoi(av[3]); bool few=!merge&&string(av[4])=="few"; int part=merge?-1:atoi(av[5]); string base=av[merge?4:6]; N=j+1;NP=3*N+1;
  // names: 0 = p, 1 = q, 2.. = the points of J on the line. Positions on the line: p, J, q.
  // start(t): the straight path that visits t points of J on the line, then infinity, then the others
  auto start=[&](int t){ St S; S.ord.push_back(0); for(int i=0;i<j-1;i++)S.ord.push_back(2+i); S.ord.push_back(1);
    for(int m=0;m<(1<<j);m++){ W w; for(int i=0;i<t;i++) if(m>>i&1) app(w,i+2); if(m>>(j-1)&1) for(int i=1;i<=N;i++) app(w,i); for(int i=t;i<j-1;i++) if(m>>i&1) app(w,i+2); size_t a=0,b=w.size(); while(a<b&&abs(w[a])==1)a++; while(b>a&&abs(w[b-1])==N)b--; S.r.push_back(W(w.begin()+a,w.begin()+b)); } return S; };
  auto build=[&](const Path&r){ G g; for(auto&w:r){g.f.push_back(mk(1,w,N));g.r.push_back(rv(g.f.back()));} return g; }; // p first, q last
  // D up to the cut-off lim+1; pairs of resolutions that exceeded the limit recently are tried first (this changes the order only)
  int R=1<<j; vector<int> pr(R*R); iota(pr.begin(),pr.end(),0);
  auto D=[&](const G&x,const G&y,int lim){int d=0;for(size_t u=0;u<pr.size();u++){int a=pr[u]/R,t=pr[u]%R;d=max(d,isec(x.f[a],y.f[t],y.r[t]));if(d>lim){for(size_t w=u;w>0;){size_t h=w/2;swap(pr[w],pr[h]);w=h;}return lim+1;}}return d;};
  Path X0=start(j-1).r; G g0=build(X0); auto cls_=[](Path r){ sort(r.begin(),r.end()); return r; };
  if(!merge){ // moves that keep p first and q last: half twists of neighbouring points of J, full twists of p or q about another point
    vector<vector<pair<int,bool>>> mv; for(int z=0;z<2;z++){ for(int i=2;i<=N-2;i++) mv.push_back({{i,(bool)z}});
      for(int e=0;e<2;e++) for(int len=1;len<=N-1;len++) for(int side=0;side<2;side++){ if(few&&((len>1&&len<N-1)||(len==1&&side))) continue; vector<pair<int,bool>> m; auto at=[&](int c){return e?N-c:c;}; for(int c=1;c<len;c++) m.push_back({at(c),(bool)side}); m.push_back({at(len),(bool)z}); m.push_back({at(len),(bool)z}); for(int c=len-1;c>=1;c--) m.push_back({at(c),!side}); mv.push_back(m); } }
    set<Path> cls; deque<St> Q; ofstream f(base+to_string(part)); long visited=0,cnt=0;
    auto offer=[&](const St&U){ if(!cls.insert(cls_(U.r)).second) return; int d=D(g0,build(U.r),k+slack); if(d>k+slack) return; Q.push_back(U); if(d<=k&&cls_(U.r)!=cls_(X0)){ cnt++; for(auto&w:U.r){ f<<w.size(); for(int x:w) f<<' '<<x; f<<'\n'; } } };
    offer(start(part)); while(!Q.empty()){ St T=Q.front();Q.pop_front(); visited++; for(auto&m:mv){ St U=T; for(auto&c:m) U=tw(U,c.first,c.second); offer(U); } }
    printf("chk j=%d k=%d slack=%d %s part %d: paths searched %ld, candidates %ld\n",j,k,slack,av[4],part,visited,cnt); return 0; }
  vector<G> C; set<Path> u; for(int t=0;t<j;t++){ ifstream f(base+to_string(t)); size_t len; while(f>>len){ Path r; for(int m=0;m<R;m++){ if(m) f>>len; W w; for(size_t a=0;a<len;a++){int x;f>>x;w.push_back(x);} r.push_back(w);} if(u.insert(cls_(r)).second) C.push_back(build(r)); } }
  int n=C.size(); vector<vector<char>> adj(n,vector<char>(n,0)); map<int,long> h; for(int a=0;a<n;a++)for(int b=0;b<a;b++){int d=D(C[a],C[b],k);h[d]++;adj[a][b]=adj[b][a]=d<=k;}
  int best=0; function<void(vector<int>&,int)> ex=[&](vector<int>&P,int sz){ if(P.empty()){best=max(best,sz);return;} vector<vector<int>> col; for(int v:P){size_t c=0;for(;c<col.size();c++){bool ok=true;for(int u:col[c])if(adj[u][v]){ok=false;break;}if(ok)break;}if(c==col.size())col.push_back({});col[c].push_back(v);} vector<pair<int,int>> o; for(size_t c=0;c<col.size();c++)for(int v:col[c])o.push_back({c+1,v}); vector<char> alive(n,0); for(int v:P)alive[v]=1; for(int t=(int)o.size()-1;t>=0;t--){ if(sz+o[t].first<=best)return; int v=o[t].second; vector<int> R; for(int u:P)if(alive[u]&&adj[u][v])R.push_back(u); ex(R,sz+1); alive[v]=0; } };
  vector<int> P(n);iota(P.begin(),P.end(),0); if(n)ex(P,0); printf("chk j=%d k=%d merged: candidates=%d  D-hist:",j,k,n); for(auto&e:h)printf(" %d:%ld",e.first,e.second); printf("\nlargest set with X0: %d\n",best+1); }
