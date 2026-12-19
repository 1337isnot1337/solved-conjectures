// Check a bounded positive-subgraph obstruction for short odd edge covers.
// g++ -O3 -std=c++20 check_odd_edge_covers.cpp && ./a.out
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using Bits = uint64_t;
constexpr Bits bit(int i) {return Bits{1} << i;}
struct Graph {
    int n = 0;
    array<Bits,64> adj{};
    void add(int x, int y) {
        if (x == y || (adj[x] & bit(y)) || popcount(adj[x]) >= 3 || popcount(adj[y]) >= 3)
            throw logic_error("invalid edge");
        n = max(n, max(x,y)+1);
        adj[x] |= bit(y);
        adj[y] |= bit(x);
    }
    void ear(int x, int y, int k) {
        if (n + k - 1 > 63) throw logic_error("size cap");
        while (--k > 0) {
            add(x,n);
            x = n-1;
        }
        add(x,y);
    }
    bool path(int u, int end, int length, Bits seen) const {
        if (length==1) return adj[u] & bit(end);
        for (Bits z=adj[u]&~seen; z; z&=z-1) {
            int v = countr_zero(z);
            if (path(v,end,length-1,seen|bit(v))) return true;
        }
        return false;
    }
    array<int,64> distances() const {
        array<int,64> d, q{};
        d.fill(64);
        d[0] = 0;
        int end = 1;
        for (int i=0; i<end; ++i) {
            int u = q[i];
            for (Bits z=adj[u]; z; z&=z-1) {
                int v = countr_zero(z);
                if (d[v] == 64) {
                    d[v] = d[u]+1;
                    q[end++] = v;
                }
            }
        }
        return d;
    }
};

using Row = array<unsigned,64>;
struct Search {
    int girth, radius;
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
        array<Row,64> cache{};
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
                if (g.path(x,y,32-len,bit(x)|bit(y))) return true;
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
                for (int n : {3,5,9})
                    if (n>=solver.girth) walk(base,x,bit(x),n-1,true);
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
        Step step{*this,g,open};
        vector<Graph> best;
        // Keep a complete smallest list, stopping a later list
        // as soon as it can no longer improve on the current choice.
        int pivot=-1;
        for (Bits z=open; z; z&=z-1) {
            int v=countr_zero(z);
            if (dist[v]>radius) continue;
            step.grow(v,pivot<0 ? SIZE_MAX : best.size());
            if (pivot<0 || step.out.size()<best.size()) {
                pivot=v;
                best.swap(step.out);
                if (best.empty()) break;
            }
        }
        if (pivot<0) throw logic_error("saturated positive graph");
        furthest=max(furthest,dist[pivot]);
        if (best.empty()) ++leaves;
        for (auto &h: best) run(h,depth+1);
    }
    void test(int cycle) {
        Graph h;
        for (int i=0; i<cycle; ++i) h.add(i,(i+1)%cycle);
        for (int i=3; i<girth; ++i) bad|=bit(i);
        run(h);
        cout << cycle << " " << nodes << " " << leaves << " " << largest
             << " " << deepest << " " << furthest << endl;
    }
};
int main() {
    Search{3,5}.test(3);
    Search{5,8}.test(5);
    Search{6,4}.test(9);
}
