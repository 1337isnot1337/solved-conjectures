// Exact screen for small prime quotients in the directed triangle problem.
// Build with c++ -O3 -std=c++17. Run without arguments.
// The saturation-by-deletion idea is from the profile note at
// https://github.com/ZDMW5147/two-measure-triangles/blob/e93098874512528dffbd5d9cf18cd0d77ace6ef2/profile.md
// This implementation uses the nonneighbors of the new vertex first.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
#ifdef NDEBUG
#error Assertions are part of the check
#endif
using namespace std;

constexpr int bound = 11;
using Row = unsigned;
using Graph = array<Row, bound>;
using Colors = array<int, bound>;

int size_of(Row s) { return __builtin_popcount(s); }
int first(Row s) { assert(s); return __builtin_ctz(s); }
Row bit(int i) { return 1u << i; }
Row image(const Graph& g, Row s) {
    Row result = 0;
    for (; s; s &= s-1) result |= g[first(s)];
    return result;
}
Graph transpose(const Graph& g, int n) {
    Graph rev{};
    for (int i=0; i<n; ++i)
        for (Row t=g[i]; t; t &= t-1) rev[first(t)] |= bit(i);
    return rev;
}
bool saturated(const Graph& g, const Graph& rev, int n) {
    for (int i=0; i<n; ++i) {
        Row both = g[i] | rev[i] | bit(i);
        if ((both | image(g,g[i])) != bit(n)-1) return false;
    }
    return true;
}
void verify(const Graph& g, const Graph& rev, int n) {
    assert(rev == transpose(g,n) && saturated(g,rev,n));
    for (int i=0; i<n; ++i) {
        assert(g[i] < bit(n) && !(g[i] & (rev[i] | bit(i))));
        assert(!(image(g,g[i]) & rev[i]));
    }
}

// A returned table is always an actual relabeling. Ties in a stable
// partition are broken by trying all choices of the next individual.
Graph canonical(const Graph& g, const Graph& rev, int n, Colors c={}) {
    array<int,bound> order{};
    iota(order.begin(),order.end(),0);
    int colors = 1+*max_element(c.begin(), c.begin()+n);
    while (true) {
        array<array<int,1+2*bound>,bound> key{};
        for (int i=0; i<n; ++i) {
            key[i][0]=c[i];
            for (Row s=g[i]; s; s &= s-1) ++key[i][1+2*c[first(s)]];
            for (Row s=rev[i]; s; s &= s-1) ++key[i][2+2*c[first(s)]];
        }
        sort(order.begin(),order.begin()+n,[&](int i,int j){return key[i]<key[j];});
        c[order[0]]=0;
        for (int i=1;i<n;++i)
            c[order[i]]=c[order[i-1]]+(key[order[i-1]]!=key[order[i]]);
        int next=1+c[order[n-1]];
        if (next==colors) break;
        colors=next;
    }
    if (colors==n) {
        Graph result{};
        for (int i=0;i<n;++i)
            for (Row s=g[i];s;s &= s-1) result[c[i]] |= bit(c[first(s)]);
        return result;
    }
    int j=1;
    while (c[order[j]]!=c[order[j-1]]) ++j;
    Graph best; best.fill(bit(n));
    for (int i=0;i<n;++i) if (c[i]==c[order[j]]) {
        Colors d=c; d[i]=colors;
        best=min(best,canonical(g,rev,n,d));
    }
    return best;
}

// Every module containing i,j must contain all successive distinguishers.
bool prime_graph(const Graph& g, const Graph& rev, int n) {
    for (int i=0;i<n;++i) for (int j=0;j<i;++j) {
        Row seen=bit(i), todo=bit(j);
        while (todo) {
            int k=first(todo);
            seen |= bit(k);
            todo = (todo | (g[i]^g[k]) | (rev[i]^rev[k])) & ~seen;
        }
        if (seen!=bit(n)-1) return false;
    }
    return true;
}
bool circular(const Graph& g, int n) {
    if (n%3!=1) return false;
    int k=n/3;
    array<int,bound> order{};
    Row seen=1;
    for (int i=1;i<n;++i) {
        Row s=g[order[i-1]], next=0;
        for (Row t=s; t; t &= t-1)
            if (size_of(g[first(t)]&s)==k-1) next |= bit(first(t));
        if (size_of(next)!=1 || (seen&next)) return false;
        order[i]=first(next);
        seen |= next;
    }
    for (int i=0;i<n;++i) {
        Row expected=0;
        for (int j=1;j<=k;++j) expected |= bit(order[(i+j)%n]);
        if (g[order[i]]!=expected) return false;
    }
    return true;
}

// Reduce (A^T - U)p=0 by integer row operations. A nonzero row
// of one sign is already a certificate against strict positivity.
bool excluded_by_rows(const Graph& g, const Graph& rev, int n) {
    using Int=int64_t;
    Int a[bound][bound]{};
    for (int i=0;i<n;++i) for (int j=0;j<n;++j)
        a[i][j]=(rev[i]&bit(j)) ? 1 : ((g[i]|bit(i))&bit(j)) ? 0 : -1;
    int r=0;
    for (int j=0;j<n;++j) {
        int pivot=r;
        while (pivot<n && !a[pivot][j]) ++pivot;
        if (pivot==n) continue;
        if (pivot!=r) swap(a[pivot],a[r]);
        for (int i=0;i<n;++i) if (i!=r && a[i][j]) {
            Int h=a[r][j], m=a[i][j], d=0;
            bool neg=false, pos=false;
            for (int l=0;l<n;++l) {
                // All inputs are kept below 10^9 in absolute value.
                Int z=h*a[i][l]-m*a[r][l];
                a[i][l]=z;
                pos |= z>0; neg |= z<0;
                d=gcd(d,z);
            }
            if (pos!=neg) return true;
            if (d) for (int l=0;l<n;++l) {
                a[i][l]/=d; assert(abs(a[i][l])<1000000000);
            }
        }
        ++r;
    }
    if (r==n) return true;
    for (int i=0;i<r;++i) {
        auto [lo,hi]=minmax_element(a[i],a[i]+n);
        if (*lo>=0 || *hi<=0) return true;
    }
    return false;
}

int main() {
    const int known[]={1,1,1,1,2,4,11,43,279,2924,50335};
    set<Graph> previous{Graph{}};
    for (int n=0;n<bound;++n) {
        set<Graph> current, survivors;
        int64_t final_tests=0;
        const bool last=(n+1==bound);
        const Row all=bit(n)-1;
        for (const auto& g:previous) {
            Graph rev=transpose(g,n);
            // Delete a vertex of maximum outdegree, then complete to
            // saturation. Only arcs O -> I can have been added. U is
            // untouched and must see both directions through the new arcs.
            for (Row u=0;u<=all;++u) {
                if (last && !u) continue;
                Row left=all^u;
                Row can_send=image(rev,u)&left;
                Row can_receive=image(g,u)&left;
                if (last && (can_send|can_receive)!=left) continue;
                Row forced=last ? (left^can_receive) : 0;
                Row free_set=last ? (can_send&can_receive) : left;
                for (Row a=free_set;;a=(a-1)&free_set) {
                    Row out=forced|a, in=left^out;
                    int d=size_of(out);
                    bool ok=(image(g,out)&u)==u && (image(rev,in)&u)==u;
                    if (ok) for (Row s=all;s;s &= s-1) {
                        int i=first(s);
                        int degree=(out&bit(i)) ? size_of(g[i]&~in)
                                               : size_of(g[i])+bool(in&bit(i));
                        if (degree>d) {ok=false;break;}
                    }
                    if (ok) {
                        Graph h=g, back=rev;
                        h[n]=out; back[n]=in;
                        for (Row s=out;s;s &= s-1) {
                            h[first(s)] &= ~in;
                            back[first(s)] |= bit(n);
                        }
                        for (Row s=in;s;s &= s-1) {
                            back[first(s)] &= ~out;
                            h[first(s)] |= bit(n);
                        }
                        if (saturated(h,back,n+1)) {
                            if (!last) current.insert(canonical(h,back,n+1));
                            if (n>=3) {
                                // In an antichain of closed out-neighborhoods,
                                // every arc must lie on a directed four-cycle.
                                bool good=true;
                                for (int i=0;i<=n && good;++i) {
                                    Row non=(bit(n+1)-1) ^ (h[i]|back[i]|bit(i));
                                    good=(h[i]&~image(back,non))==0;
                                }
                                if (good && prime_graph(h,back,n+1)) {
                                    ++final_tests;
                                    if (!excluded_by_rows(h,back,n+1)) {
                                        verify(h,back,n+1);
                                        if (!circular(h,n+1)) {
                                            cerr<<"Unresolved at order "<<n+1<<":";
                                            for (int i=0;i<=n;++i) cerr<<" "<<h[i];
                                            cerr<<endl;
                                            return 1;
                                        }
                                        survivors.insert(canonical(h,back,n+1));
                                    }
                                }
                            }
                        }
                    }
                    if (!a) break;
                }
            }
        }
        if (!last) {
            assert(current.size()==size_t(known[n+1]));
            for (auto& g:current) verify(g,transpose(g,n+1),n+1);
        }
        cout<<n+1<<" "<<(last?"-":to_string(current.size()))<<" "
            <<final_tests<<" "<<survivors.size()<<endl;
        if (n>=3) assert(survivors.size()==size_t((n+1)%3==1));
        previous.swap(current);
    }
}
