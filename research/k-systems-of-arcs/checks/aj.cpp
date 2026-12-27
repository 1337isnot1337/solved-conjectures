// usage: aj j k . See Section 9 of PROOF.md.
// a_j(k): largest family of simple paths p -> (all of z_1..z_j, any order) -> q on the (j+2)-punctured sphere
// with D(X,Y) <= k for all pairs.  D is replaced by the lower bound of Lemma 5.1: i0 + sum over maximal common runs (r + [cross xor r odd]) (terminal runs: r).
// Every family can be moved so that it contains X0 = z_0 z_1 ... z_{j+1} (straight path). Complement of X0 is a disc.
// polygon positions, ccw: corners z_0, z_1 bottom.. ; encoded as cyclic list.
#include <bits/stdc++.h>
using namespace std;
int J,K; int NP; // cyclic positions 0..4J+3
// cyclic order ccw seen from outside-disc interior: corner z0, side e0 bottom, corner z1 bottom, ..., corner z_{J+1}, side eJ top, corner zJ top, ..., side e0 top
// position index: 0=z0; for i=0..J: 2i+1 = e_i bottom; 2i+2 = z_{i+1} (bottom, or q when i=J); then top:
int sideB(int i){return 2*i+1;} int cornB(int i){return 2*i;} // i=0..J+1
int sideT(int i){return 2*(J+1)+2*(J-i)+1;} int cornT(int i){ if(i==J+1) return 2*(J+1); if(i==0) return 0; return 2*(J+1)+2*(J+1-i);}
bool isSide(int x){return x&1;}
int glue(int x){ // side -> glued side
  if(x<2*(J+1)) return sideT((x-1)/2); int t=(x-2*(J+1)-1)/2; return sideB(J-t);}
int cornerPt(int x){ if(x<=2*(J+1)) return x/2; return J+1-(x-2*(J+1))/2;}
struct Seg{ vector<pair<int,int>> c; int a,b; }; // chords (in,out), endpoints punctures
struct Path{ vector<Seg> s; vector<int> ord; };
Seg rev(const Seg&s){Seg r;r.a=s.b;r.b=s.a;for(int i=(int)s.c.size()-1;i>=0;i--)r.c.push_back({s.c[i].second,s.c[i].first});return r;}
int ccw(int from,int x){return ((x-from)%NP+NP)%NP;}
bool parallelEdge(const Seg&s){ if(s.c.size()!=1) return false; int d=abs(s.a-s.b); if(d!=1) return false; int x=s.c[0].first,y=s.c[0].second; int w=ccw(x,y); return w==2||w==NP-2; }
Seg canonEdge(int a,int b){Seg s;s.a=a;s.b=b;int l=min(a,b);int x=cornB(l),y=cornB(l+1);s.c.push_back(a<b?make_pair(x,y):make_pair(y,x));return s;}
int runs(const Seg&x,const Seg&y){ int cnt=0;
  for(size_t i=0;i<x.c.size();i++)for(size_t k=0;k<y.c.size();k++){ int ix=x.c[i].first,iy=y.c[k].first; if(ix==iy) continue; if(x.c[i].second!=y.c[k].second||!isSide(x.c[i].second)) continue;
    int o=x.c[i].second; bool f=ccw(o,ix)<ccw(o,iy); size_t a=i+1,b=k+1; while(x.c[a].second==y.c[b].second&&isSide(x.c[a].second)){a++;b++;}
    int ox=x.c[a].second,oy=y.c[b].second; if(ox==oy) continue; int in=x.c[a].first; bool g=ccw(in,ox)<ccw(in,oy); if(f==g)cnt++; }
  return cnt;}
int isect(const Seg&x,const Seg&y,const Seg&yr){ int cnt=runs(x,y)+runs(x,yr);
  for(auto&u:x.c)for(auto&v:y.c){ int a=u.first,b=u.second,c=v.first,d=v.second; if(a==c||a==d||b==c||b==d)continue; bool p=ccw(a,c)<ccw(a,b),q=ccw(a,d)<ccw(a,b); if(p!=q)cnt++; }
  return cnt;}
// parallel edge as chord bottom vs top: isect uses chord; an edge parallel to e_i crosses segments crossing e_i once per crossing: handled by bottom chord? segment crossing e_i enters side e_i bottom: chord (cornB i, cornB i+1) separates it. ok
int cmpOut(const Seg&x,const Seg&y){ // both leave same corner; return -1 if x first ccw, 0 equal, 1
  int in=x.c[0].first; size_t i=0; while(true){ int ox=x.c[i].second,oy=y.c[i].second; if(ox!=oy) return ccw(in,ox)<ccw(in,oy)?-1:1; if(!isSide(ox)) return 0; i++; in=x.c[i].first; } }
// direction at a puncture z of a segment leaving z: linear key: edges e_{z-1}, e_z parallel handled specially.
// cyclic order ccw around interior puncture z_l: e_l, corner cornB(l), e_{l-1}, corner cornT(l) (at a corner, ccw rotation runs from the next side to the previous one).
// inside a polygon corner, ccw around the puncture equals reversed ccw of the far ends? leaving corner, ccw from corner around polygon = next positions first. At corner with interior to left of boundary (ccw), rotating ccw at the vertex goes from next boundary side to previous side: so ccw(in,out) increasing = rotating ccw.
struct Dir{int sec; const Seg*s;};
int sector(const Seg&s){ int l=s.a; if(parallelEdge(s)) return s.b>l?0:2; int x=s.c[0].first; if(l==0||l==J+1) return 1; return x==cornB(l)?1:3; }
bool lessDir(const Seg&x,const Seg&y,bool&eq){ int a=sector(x),b=sector(y); eq=false; if(a!=b) return a<b; if(a==0||a==2){eq=true;return false;} int c=cmpOut(x,y); eq=c==0; return c<0; }
int rankCross(const Seg&x1,const Seg&x2,const Seg&y1,const Seg&y2){ // all leave same puncture, distinct; alternating?
  const Seg* v[4]={&x1,&x2,&y1,&y2}; int id[4]={0,1,2,3}; sort(id,id+4,[&](int a,int b){bool e;return a!=b&&lessDir(*v[a],*v[b],e);}); return (id[0]<2)!=(id[1]<2)&&(id[1]<2)!=(id[2]<2)&&(id[2]<2)!=(id[3]<2); }
bool same(const Seg&x,const Seg&y){ if(x.a!=y.a||x.b!=y.b) return false; bool px=parallelEdge(x),py=parallelEdge(y); if(px||py) return px&&py; return x.c==y.c; }
struct P2{ vector<Seg> f,r; vector<int> v; }; // f[i]: v[i]->v[i+1]
int Dist(const P2&X,const P2&Y,int lim){ int n=J+1; int i0=0; vector<int> mx(n,-1); vector<int> my(n,-1); vector<bool> rv(n,false);
  for(int i=0;i<n;i++)for(int k=0;k<n;k++){ if(same(X.f[i],Y.f[k])){mx[i]=k;my[k]=i;rv[i]=false;} else if(same(X.f[i],Y.r[k])){mx[i]=k;my[k]=i;rv[i]=true;} }
  bool all=true; for(int i=0;i<n;i++) if(mx[i]<0) all=false; if(all) return -1;
  for(int i=0;i<n;i++)for(int k=0;k<n;k++) if(mx[i]!=k){ i0+=isect(X.f[i],Y.f[k],Y.r[k]); if(i0>lim) return lim+1; }
  vector<int> posY(J+2); for(int t=0;t<J+2;t++) posY[Y.v[t]]=t;
  int tot=i0; int t=0;
  while(t<J+2){ int s=t; while(t<n&&mx[t]>=0) t++; // run vertices s..t along X
    // vertices X.v[s..t]
    bool term=(s==0)||(t==J+1); int inner=0; for(int u=s;u<=t;u++) if(X.v[u]!=0&&X.v[u]!=J+1) inner++;
    if(term){ tot+=inner; }
    else { int r=t-s+1; const Seg&xl=X.r[s-1]; const Seg&xr=X.f[t]; // leaving run at s to left, at t to right
      int ps=posY[X.v[s]],pt=posY[X.v[t]]; bool cross;
      if(r==1){ cross=rankCross(xl,xr,Y.r[ps-1],Y.f[ps]); }
      else { const Seg &xin=X.f[s]; const Seg& xout=X.r[t-1]; const Seg& yl = ps<pt? Y.r[ps-1]:Y.f[ps]; const Seg& yr= ps<pt? Y.f[pt]:Y.r[pt-1];
        // at s: cyclic order from shared direction xin ccw: xl then yl ?
        auto first=[&](const Seg&base,const Seg&a,const Seg&b){ // is a before b ccw from base
          bool e; bool ba=lessDir(base,a,e),bb=lessDir(base,b,e),ab=lessDir(a,b,e); if(ba==bb) return ab; return ba; };
        bool A=first(xin,xl,yl), B=first(xout,xr,yr); cross=(A==B); }
      tot+=r+((cross?1:0)^(r&1)); }
    t++; }
  return tot; }
vector<P2> all;
void build(vector<int>&n){ // n[i] crossings on e_i ; boundary points in ccw order
  int tw=1; for(int i=0;i<J;i++) tw*=3;
  for(int code=0;code<tw;code++){ vector<int> top(J+2,0),bot(J+2,0); int c=code; for(int i=1;i<=J;i++){top[i]=c%3;bot[i]=2-c%3;c/=3;} bot[0]=1;bot[J+1]=1;
    vector<array<int,3>> pts; // position, puncture id or edge idx, index on edge
    for(int i=0;i<=J+1;i++){ for(int u=0;u<bot[i];u++) pts.push_back({cornB(i),i,-1-u}); if(i<=J) for(int u=0;u<n[i];u++) pts.push_back({sideB(i),i,u}); }
    for(int i=J;i>=0;i--){ for(int u=n[i]-1;u>=0;u--) pts.push_back({sideT(i),i,u}); if(i>0) for(int u=0;u<top[i];u++) pts.push_back({cornT(i),i,-1-u}); }
    int M=pts.size(); if(M%2) continue; vector<int> mt(M,-1);
    auto ok=[&](int a,int b){ int x=pts[a][0],y=pts[b][0]; if(x==y) return false; if(isSide(x)&&isSide(y)) return true; if(isSide(x)!=isSide(y)){ int w=ccw(x,y); return w!=1&&w!=NP-1; } if(cornerPt(x)==cornerPt(y)) return false; int w=ccw(x,y); if(w==2) return ccw(x,y)==2 && n[ (x<2*(J+1))? x/2 : cornerPt(y) ]==0; if(w==NP-2) return n[(y<2*(J+1))? y/2 : cornerPt(x)]==0; return true; };
    function<void(int)> rec; vector<int> stk;
    // noncrossing matching via interval recursion
    function<void(vector<pair<int,int>>)> go=[&](vector<pair<int,int>> iv){ while(!iv.empty()&&iv.back().first>iv.back().second) iv.pop_back(); if(iv.empty()){
        // trace path
        map<pair<int,int>,int> idx; // (edge,u) bottom/top index
        vector<int> partner(M,-1); { map<array<int,2>,int> B; for(int a=0;a<M;a++) if(isSide(pts[a][0])){ array<int,2> key={pts[a][1],pts[a][2]}; if(B.count(key)){partner[a]=B[key];partner[B[key]]=a;} else B[key]=a; } }
        vector<vector<int>> ends(J+2); for(int a=0;a<M;a++) if(!isSide(pts[a][0])) ends[pts[a][1]].push_back(a);
        P2 P; int cur=ends[0][0]; int used=0; P.v.push_back(0); int usedChords=0;
        while(true){ Seg s; s.a=pts[cur][1]; int a=cur; while(true){ int b=mt[a]; s.c.push_back({pts[a][0],pts[b][0]}); usedChords++; if(!isSide(pts[b][0])){ s.b=pts[b][1]; a=b; break; } a=partner[b]; }
          P.v.push_back(s.b); if(parallelEdge(s)) s=canonEdge(s.a,s.b); P.f.push_back(s); P.r.push_back(rev(s)); if(s.b==J+1) break; if(s.b==0) return; int o=ends[s.b][0]==a?ends[s.b][1]:ends[s.b][0]; cur=o; if((int)P.f.size()>J+1) return; }
        if(usedChords*2!=M||(int)P.f.size()!=J+1) return; all.push_back(P); return; }
      auto [l,r]=iv.back(); iv.pop_back(); for(int b=l+1;b<=r;b+=2) if(ok(l,b)){ mt[l]=b;mt[b]=l; auto iv2=iv; iv2.push_back({b+1,r}); iv2.push_back({l+1,b-1}); go(iv2);} };
    go({{0,M-1}}); } }
int main(int c,char**v){ J=atoi(v[1]);K=atoi(v[2]); NP=4*(J+1); int s=K-J; vector<int> n(J+1,0);
  function<void(int,int)> gen=[&](int i,int left){ if(i==J+1){build(n);return;} for(int u=0;u<=left;u++){n[i]=u;gen(i+1,left-u);} n[i]=0; }; gen(0,s);
  // dedupe
  auto key=[&](const P2&P){ vector<int> k; for(auto&s:P.f){k.push_back(-1);k.push_back(s.a);for(auto&x:s.c){k.push_back(x.first);k.push_back(x.second);} } return k; };
  map<vector<int>,int> seen; vector<P2> U; for(auto&P:all) if(seen.emplace(key(P),1).second) U.push_back(P);
  P2 X0; for(int i=0;i<=J;i++){Seg e=canonEdge(i,i+1);X0.f.push_back(e);X0.r.push_back(rev(e));} for(int i=0;i<=J+1;i++)X0.v.push_back(i);
  vector<P2> C; int bad=0; for(auto&P:U){ int d=Dist(X0,P,1000),d2=Dist(P,X0,1000); if(d!=d2) bad++; if(d>=0&&d<=K) C.push_back(P); }
  { vector<int> pos(J,0); for(auto&P:C) for(int t=1;t<=J;t++) if(P.v[t]==J) pos[t-1]++; printf("candidates by position of z_J in the path:"); for(int x:pos) printf(" %d",x); puts(""); }
  int N=C.size(); vector<vector<uint64_t>> adj(N,vector<uint64_t>((N+63)/64)); long asym=0; map<int,long> hist; for(int i=0;i<N;i++)for(int k=0;k<i;k++){ int d=Dist(C[i],C[k],K); int d3=(i*31+k)%17==0?min(K+1,Dist(C[k],C[i],K)):min(d,K+1); if(min(d,K+1)!=d3) asym++; hist[min(d,K+1)]++; if(d<=K&&d>=0){adj[i][k/64]|=1ull<<(k%64);adj[k][i/64]|=1ull<<(i%64);} }
  printf("j=%d k=%d raw=%zu distinct=%zu candidates=%d asym=%d/%ld  D-hist:",J,K,all.size(),U.size(),N,bad,asym); for(auto&h:hist)printf(" %d:%ld",h.first,h.second); puts("");
  int best=0; vector<int> cur,bst; long nodes=0; int W=(N+63)/64;
  function<void(vector<uint64_t>)> ex=[&](vector<uint64_t> P){ nodes++; vector<int> ord,col; vector<uint64_t> Q=P; int cl=0; while(true){ bool any=false; for(auto x:Q) if(x){any=true;break;} if(!any)break; cl++; vector<uint64_t> R=Q; for(int w=0;w<W;w++) while(R[w]){ int b=__builtin_ctzll(R[w]); int x=w*64+b; R[w]&=~(1ull<<b); Q[w]&=~(1ull<<b); for(int t=0;t<W;t++) R[t]&=~adj[x][t]; ord.push_back(x);col.push_back(cl);} }
    for(int i=(int)ord.size()-1;i>=0;i--){ if((int)cur.size()+col[i]<=best) return; int x=ord[i]; cur.push_back(x); vector<uint64_t> P3(W); bool any=false; for(int t=0;t<W;t++){P3[t]=P[t]&adj[x][t]; if(P3[t])any=true;} if(!any){ if((int)cur.size()>best){best=cur.size();bst=cur;} } else ex(P3); cur.pop_back(); P[x/64]&=~(1ull<<(x%64)); } };
  vector<uint64_t> P(W); for(int i=0;i<N;i++)P[i/64]|=1ull<<(i%64); if(N) ex(P);
  long cb=1; for(int i=1;i<=J-1;i++) cb=cb*(K-i+1)/i; printf("a_%d(%d) = %d   C(k,j-1) = %ld   nodes=%ld\n",J,K,best+1,cb,nodes); }
