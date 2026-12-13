// See DEFECT-TURNS.md. Adapted from eg01's check_odd_edge_covers.cpp
// at 275d99a904101e271a5bc4a531eedda52a49d07d in research/erdos-gyarfas-conjecture.
// g++ -O3 -std=c++20 check_defect_turns.cpp && ./a.out
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using Bits = __uint128_t;
int popcount(Bits z) {
    return std::popcount(uint64_t(z)) + std::popcount(uint64_t(z >> 64));
}
int countr_zero(Bits z) {
    return uint64_t(z) ? std::countr_zero(uint64_t(z)) : 64 + std::countr_zero(uint64_t(z >> 64));
}
constexpr Bits bit(int i) {return Bits{1} << i;}
struct Graph {
    int n = 0;
    array<Bits,128> adj{};
    void add(int x, int y) {
        if (x == y || (adj[x] & bit(y)) || popcount(adj[x]) >= 3 || popcount(adj[y]) >= 3)
            throw logic_error("invalid edge");
        n = max(n, max(x,y)+1);
        adj[x] |= bit(y);
        adj[y] |= bit(x);
    }
    void ear(int x, int y, int k) {
        if (n + k - 1 > 127) throw logic_error("size cap");
        while (--k > 0) {
            add(x,n);
            x = n-1;
        }
        add(x,y);
    }
    // For a new k-ear, look for a complementary (32-k)-path by joining
    // simple halves at their only common vertex. The opposite endpoint is
    // blocked during each enumeration, and only the midpoint is omitted.
    struct HalfPaths {
        array<vector<Bits>,128> by_end;
        void left(const Graph &g, int a, int b, int n, Bits seen) {
            if (!n) {
                by_end[a].push_back(seen & ~bit(a));
                return;
            }
            for (Bits e=g.adj[a]&~(seen|bit(b));e;e&=e-1) {
                int w=countr_zero(e);
                left(g,w,b,n-1,seen|bit(w));
            }
        }
        bool right(const Graph &g, int a, int b, int n, Bits seen) const {
            if(!n) {
                for(Bits mask:by_end[a])if(!(mask&seen))return true;
                return false;
            }
            for (Bits e=g.adj[a]&~(seen|bit(b));e;e&=e-1) {
                int w=countr_zero(e);
                if(right(g,w,b,n-1,seen|bit(w)))return true;
            }
            return false;
        }
    };
    bool path(int u,int end,int length) const {
        static HalfPaths hp;
        for(int i=0;i<n;++i)hp.by_end[i].clear();
        hp.left(*this,u,end,length/2,bit(u));
        return hp.right(*this,end,u,length-length/2,bit(end));
    }
    array<int,128> distances() const {
        array<int,128> d, q{};
        d.fill(128);
        d[0] = 0;
        int end = 1;
        for (int i=0; i<end; ++i) {
            int u = q[i];
            for (Bits z=adj[u]; z; z&=z-1) {
                int v = countr_zero(z);
                if (d[v] == 128) {
                    d[v] = d[u]+1;
                    q[end++] = v;
                }
            }
        }
        return d;
    }
};

using Row = array<unsigned,128>;
struct Search {
    Bits bad = bit(4) | bit(8) | bit(16);
    int nodes=0, leaves=0, largest=0, deepest=0, furthest=0;

    // ban[v] records the lengths of ears to v that make a forbidden cycle.
    void paths(const Graph &h, int u, Bits seen, Bits lengths, Row &ban) const {
        for (Bits z = h.adj[u] & ~seen; z; z &= z-1) {
            int v = countr_zero(z);
            ban[v] |= unsigned(lengths >> 1);
            if (lengths >= 8)
                paths(h,v,seen|bit(v),lengths >> 1,ban);
        }
    }
    struct Step {
        const Search &solver;
        const Graph &base;
        Bits open;
        array<Row,128> cache{};
        Bits cached=0;
        int goal=0;
        size_t stop=0;
        vector<Graph> out{};
        struct Ear {int x,y,len;};
        vector<Ear> ears{};

        // A new 32-cycle uses some whole ear. Since its interior is
        // bivalent here, no alternate simple path of length 32-len
        // between the same ends could use any edge of that ear.
        bool makes32(const Graph &g) const {
            if (g.n<32) return false;
            for (auto [x,y,len]: ears)
                if (g.path(x,y,32-len)) return true;
            return false;
        }

        // Alternate k-edge path to goal. Each new ear ends in the
        // base graph. The first step must be new at a bivalent pivot.
        void walk(const Graph &g, int x, Bits used, int k, bool first=false) {
            if (out.size() >= stop) return;
            if (x==goal || k==0) {
                if (x==goal && k==0 && !makes32(g)) out.push_back(g);
                return;
            }
            if (!first) {
                for (Bits z=base.adj[x]&~used; z; z&=z-1) {
                    int v=countr_zero(z);
                    walk(g,v,used|bit(v),k-1);
                }
            }
            if (popcount(g.adj[x]) == 3 || out.size()>=stop) return;
            Bits options=open&~used;
            if (k==1) options &= bit(goal);
            if (!options) return;

            // In the original graph several pivot tests can reuse
            // the exclusions from x. After any new ear recompute them.
            Row temp{};
            Row &ban=(&g==&base) ? cache[x] : temp;
            if (&g!=&base || !(cached&bit(x))) {
                ban.fill(0);
                solver.paths(g,x,bit(x),solver.bad,ban);
                if (&g==&base) cached|=bit(x);
            }
            for (Bits z=options; z; z&=z-1) {
                int v=countr_zero(z);
                for (int a=(v==goal ? k : 1); a <= (v==goal ? k : k-1); ++a) {
                    if (out.size()>=stop) return;
                    if ((ban[v]&bit(a)) || (a==1 && (g.adj[x]&bit(v)))) continue;
                    Graph h=g;
                    h.ear(x,v,a);
                    ears.push_back({x,v,a});
                    walk(h,v,used|bit(v),k-a);
                    ears.pop_back();
                }
            }
        }
        void grow(int x, size_t cap) {
            stop=cap;
            out.clear();
            for (Bits z=base.adj[x]; z; z&=z-1) {
                goal=countr_zero(z);
                // At a neighbor of 0 prescribe the turn avoiding 0.
                if (goal==0) continue;
                for (int n : {3,5,9})
                    walk(base,x,bit(x),n-1,true);
            }
        }
    };
    void run(const Graph &g, int depth=0) {
        ++nodes;
        largest=max(largest,g.n);
        deepest=max(deepest,depth);
        Bits open=0;
        for (int i=0; i<g.n; ++i) {
            if (popcount(g.adj[i])<2) throw logic_error("internal degree");
            if (popcount(g.adj[i])==2) open|=bit(i);
        }
        auto dist=g.distances();
        open &= ~bit(0); // The bivalent root never receives a new edge.
        Step step{*this,g,open};
        vector<Graph> best;
        // Keep a complete smallest list, stopping a later list
        // as soon as it can no longer improve on the current choice.
        int pivot=-1;
        // A prescribed turn is available while either neighbor needs
        // its third edge. Other pivots need only short edge coverage.
        Bits priority = open & g.adj[0];
        for (Bits z=priority?priority:open; z; z&=z-1) {
            int v=countr_zero(z);
            if (dist[v]>6) continue;
            step.grow(v,pivot<0 ? SIZE_MAX : best.size());
            if (pivot<0 || step.out.size()<best.size()) {
                pivot=v;
                best.swap(step.out);
                if (best.empty()) break;
            }
        }
        if (pivot<0) throw logic_error("saturated ball");
        furthest=max(furthest,dist[pivot]);
        if (best.empty()) ++leaves;
        for (auto &h: best) run(h,depth+1);
    }
    void test(int cycle) {
        Graph h;
        for (int i=0; i<cycle; ++i) h.add(i,(i+1)%cycle);
        run(h);
        cout << cycle << " " << nodes << " " << leaves << " " << largest
             << " " << deepest << " " << furthest << endl;
    }
};

int main() {
    cout << "seed nodes leaves max_vertices max_depth max_pivot_distance" << endl;
    for (int n : {3,5,9}) Search{}.test(n);
}
