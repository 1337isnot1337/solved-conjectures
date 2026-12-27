// Test of the crossing counter in chk.cpp: for the radial arcs X_s of Section 2 on the (m+2)-punctured sphere,
// the counted number must equal |t| - sc(t) - 1 with t = s - s'. Usage: radial m bound
// Model: p, z_1, ..., z_{m-1}, q on a line and z_m at infinity; between z_i and z_{i+1} the arc runs s_i times around p, z_1, ..., z_i.
#define main chk_main
#include "chk.cpp"
#undef main
int main(int ac,char**av){ int m=atoi(av[1]),B=atoi(av[2]); N=m+1; NP=3*N+1; vector<vector<int>> S; vector<int> s(m-1);
  function<void(int)> rec=[&](int i){ if(i==m-1){S.push_back(s);return;} for(int x=-B;x<=B;x++){s[i]=x;rec(i+1);} }; rec(0);
  vector<A> F,R; for(auto&v:S){ W w; for(int i=0;i<m-1;i++) for(int c=0;c<abs(v[i]);c++){ if(v[i]>0) for(int g=1;g<=i+2;g++) app(w,g); else for(int g=i+2;g>=1;g--) app(w,-g); }
    size_t a=0,b=w.size(); while(a<b&&abs(w[a])==1)a++; while(b>a&&abs(w[b-1])==N)b--; F.push_back(mk(1,W(w.begin()+a,w.begin()+b),N)); R.push_back(rv(F.back())); }
  long pairs=0,bad=0; int mx=0; for(size_t x=0;x<S.size();x++)for(size_t y=0;y<x;y++){ int sum=0,sc=0,last=0; for(int i=0;i<m-1;i++){ int t=S[x][i]-S[y][i]; sum+=abs(t); if(t){ if(last*t<0)sc++; last=t; } }
    int e=sum-sc-1,g=isec(F[x],F[y],R[y]); pairs++; mx=max(mx,e); if(e!=g){ if(!bad) printf("first mismatch: expected %d got %d\n",e,g); bad++; } }
  printf("m=%d |s_i|<=%d: arcs %zu pairs %ld largest number %d mismatches %ld\n",m,B,S.size(),pairs,mx,bad); return bad!=0; }
