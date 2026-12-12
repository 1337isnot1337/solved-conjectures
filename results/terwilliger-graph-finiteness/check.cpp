// Integer certificate for the clique-covering argument. Compile as C++17.
// All inequalities and square roots are evaluated with integer arithmetic.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <vector>

namespace {
using Z = std::int64_t;
using List = std::vector<Z>;
using Table = std::vector<List>;
constexpr Z G = 1000, h = 5, scale = 128;
Z square(Z x) { return x*x; }
[[noreturn]] void fail(const char* msg, Z x, Z y=0) {
    std::cerr << msg << " at " << x << ", " << y << '\n';
    std::exit(1);
}
Z root(Z v) {
    if (v < 0) fail("negative square root",v);
    Z l=0, u=1;
    while (u*u<=v) u*=2;
    while (u-l>1) {
        Z m=(l+u)/2;
        if (m*m<=v) l=m;
        else u=m;
    }
    return l;
}

// Upper bound for 2|E| + m in a graph on m vertices with clique
// number at most t and at most h common neighbors at nonedges.
Table small_edges() {
    Table S(G+1,List(G+1));
    for (Z m=1;m<G;++m) for (Z t=1;t<=m;++t) {
        Z r=m-t;
        Z cut=t*t+2*std::min(h,t-1)*r+S[r][std::min(r,t)];
        Z d=m-1;
        while (d>std::max(h,t) && (d-t)*(d-h+1)>2*h*(m-d-1)) --d;
        Z low=S[m-1][std::min(t,m-1)]+2*d+1;
        S[m][t]=std::max(S[m][t-1],std::min(cut,low));
    }
    return S;
}

// Can three maximal cliques all have order between t and u?
// Check the vertices of the box of new sizes cut by sum <= L.
bool exclude_three(Z L,Z H,Z t,Z u,Z overlap) {
    const Z lo[]={t,t-overlap,t-2*overlap};
    if (lo[2]<0) return false;
    for (int i=0;i<3;++i) for (Z x:{lo[i],u}) {
        int j=(i+1)%3, k=(i+2)%3;
        for (Z y:{lo[j],u}) for (Z z:{lo[k],u,L-x-y}) {
            Z r=L-x-y-z;
            if (r<0 || z<lo[k] || z>u) continue;
            if (H+x*x+y*y+z*z+r*r+2*overlap*(i*x+j*y+k*z+3*r)>=0)
                return false;
        }
    }
    return true;
}

// Find one positive tangent parameter p/scale for the entire seed.
// Each call supplies X >= N sqrt(J), and Q2 = twice the cost.
struct Tangent {
    Z d,k,lower=1,upper=std::numeric_limits<Z>::max(),states=0;
    const List& roots;
    Tangent(Z dd,Z kk,const List& rr) : d(dd),k(kk),roots(rr) {}
    bool add(Z N,Z J,Z Q2) {
        ++states;
        if (N<=0 || J<=0 || J>G || Q2<0) return false;
        Z z=N*roots[J];
        Z m=z*z-k*Q2*scale*scale/d-1;
        if (m<0) return false;
        Z radius=root(m);
        lower=std::max(lower,z-radius);
        upper=std::min(upper,z+radius);
        return lower<=upper;
    }
};

struct Bounds {
    Z L,k,H,half,first;
    List j;
    const Table& S;
    const List& roots;
    Bounds(Z l,Z K,const Table& s,const List& rt)
        : L(l),k(K),H(6*(k-L-1)-L*L),half((L+h)/2),first(2*h),
          j(L+1),S(s),roots(rt) {
        while (first<=half && !exclude_three(L,H,first,L,h)) ++first;
        for (Z b=0;b<L;++b) {
            Z r=L-b, need=-H-b*b-2*h*r;
            auto start=S[r].begin();
            j[b]=std::lower_bound(start+1,start+r+1,need)-start;
            if (j[b]>r) j[b]=L+1;
        }
    }
    Z seed_floor() const {
        for (Z a=1;a<=half;++a)
            if (H+S[L][a]>=0 && j[a]<=a) return a;
        return half+1;
    }
    bool test(Z a,Z t,Tangent& line) const {
        Z r=L-a, up=std::min(half,r+h);
        if (t>j[a] || t>up || !exclude_three(L,H,t,up,h)) return false;
        Z M=2*L;
        for (Z b=t;b<=up;++b) {
            if (j[b]<first) return false;
            M=std::min(M,b+j[b]);
        }
        for (Z n=j[a];n<=std::min(r,up);++n) {
            Z w=r-n;
            Z base=H+a*a+n*n+2*h*n+4*h*w;
            Z D=base+S[w][std::min({w,n,t-1})];
            if (D>=0) for (Z b=n;b<=std::min(up,n+h);++b) {
                if (j[b]>L-b) continue;
                Z m=b-n+1;
                Z bad=n*(60+std::max(2-m,6*(2-m)));
                if (b+M>L+2*h) bad=std::min(bad,6*m*n+50*w);
                if (!line.add(n,j[b]+1,4*D+2*bad+9*(m-1)*w)) return false;
            }
            // Two partners. Check the endpoints of the interval for N.
            if (n>r-t+2*h || a+2*t>L+2*h) continue;
            D=base+S[w][std::min(w,n)];
            if (D<0) continue;
            Z J=L+1;
            for (Z b=t;b<=std::min(up,n+h);++b) J=std::min(J,j[b]+1);
            for (Z N:{n+t-3*h,r})
                if (!line.add(N,J,4*D+90*r+99*N)) return false;
        }
        return true;
    }
};

void finite_part() {
    Table S=small_edges();
    List roots(G+1);
    for (Z j=0;j<=G;++j) roots[j]=root(j*scale*scale);
    Z pairs=0,seeds=0,states=0;
    for (Z L=0;L<G;++L) {
        Z k=(L*L-7*(L+4))/10;
        while (k>=L+2 && ((k*L)%2 || (k*(k-L-1))%7)) --k;
        if (k<L+2) continue;
        ++pairs;
        Bounds f(L,k,S,roots);
        Z low=f.seed_floor();
        if (low>f.half) continue;
        if (low<=h || f.first>f.half) fail("seed range",L);
        for (Z a=low;a<=L+h-low;++a) {
            if (f.j[a]>std::min(f.half,L-a)) continue;
            bool ok=false;
            for (Z t=std::min(f.first,f.j[a]);t>=2*h;--t) {
                Tangent line(a+1,k,roots);
                if (!f.test(a,t,line)) continue;
                ++seeds;
                states+=line.states;
                ok=true;
                break;
            }
            if (!ok) fail("no finite tangent",L,a);
        }
    }
    std::cout << "Below " << G << " checked " << pairs << " parameter bounds, "
              << seeds << " seed sizes and " << states << " tangent constraints.\n";
}

// One normalization for every L >= 1000. The unit is g = 1000/L.
// S[m][t] bounds g^2 (2|E| + order) for order <= m/g and
// clique number <= t/g. This is a different table from small_edges().
Table scaled_edges() {
    constexpr Z c=35;
    Table S(G+1,List(G+1));
    for (Z m=1;m<=G;++m) {
        Z thin=m*(c+root(c*c+8*h*m)+2);
        for (Z t=1;t<=m;++t) {
            if (t<=c) S[m][t]=std::min(m*m,thin);
            else {
                Z r=m-t+1;
                Z cut=t*t+2*h*r+S[r][std::min(r,t)];
                S[m][t]=std::min(m*m,std::max(S[m][t-1],cut));
            }
        }
    }
    return S;
}

void infinite_part() {
    constexpr Z H=-400000, T=180, hi=503;
    Table S=scaled_edges();
    List j(G);
    for (Z b=0;b<G;++b) {
        Z r=G-b, need=-H-square(b+1);
        auto start=S[r].begin();
        j[b]=std::lower_bound(start+1,start+r+1,need)-start-1;
        if (j[b]>=r) j[b]=G+1;
    }
    Z lo=0;
    while (lo<=hi && j[lo]>lo) ++lo;
    if (lo>hi || lo<=h) fail("scaled seed range",lo);
    if (!exclude_three(G,H,T,hi,h)) fail("scaled first multiplicity",T);
    Z M=2*G;
    for (Z b=T;b<=hi;++b) {
        if (j[b]<350) fail("scaled second multiplicity",b);
        M=std::min(M,b+j[b]);
    }
    Z count=0,margin=std::numeric_limits<Z>::max();
    for (Z a=lo;a<=G+h-lo;++a) {
        Z r=G-a;
        if (j[a]<T) fail("scaled first size",a);
        for (Z n=j[a];n<=std::min(r,hi);++n) {
            Z w=r-n;
            Z base=H+square(a+1)+square(n+1);
            Z corr=10*(n+1)+20*w-10200;
            auto test=[&](Z N,Z J,Z Q2) {
                // p' = 270 sqrt(G). Q2 bounds twice the scaled cost.
                Z y=540*N*root(G*J)-square(270)*G;
                Z gap=10*a*y-G*G*Q2;
                if (y<=0 || gap<=0) fail("scaled tangent",a,n);
                margin=std::min(margin,gap);
                ++count;
            };
            Z J=G;
            for (Z b=n;b<=std::min(hi,n+h);++b) J=std::min(J,j[b]);
            Z K=base+S[w][std::min(w,T)];
            if (K+std::max<Z>(0,corr)>=0) {
                Z bad=n+M>G+2*h ? 36*(n+1)+50*w : 72*(n+1);
                test(n,J,4*K+std::max<Z>(0,4*corr+2*bad+45*w));
            }
            if (n>r-T+2*h) continue;
            K=base+w*w+std::max<Z>(0,corr);
            if (K<0) continue;
            for (Z b=T;b<n;++b) J=std::min(J,j[b]);
            test(n+T-3*h,J,4*K+234*r);
        }
    }
    std::cout << "For L >= " << G << " checked " << count << " scaled constraints, seed bins "
              << lo << " through " << G+h-lo << ", minimum integer gap " << margin << ".\n";
}
}  // namespace

int main() {
    finite_part();
    infinite_part();
}
