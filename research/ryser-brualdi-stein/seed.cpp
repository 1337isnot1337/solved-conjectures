// Test a hypothetical maximum of size M with one or two six-symbol subarrays.
// A failed attempt, an input error and an exhaustive exclusion have distinct exit codes.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <exception>
#include <stdexcept>
#include <string>

using Bits = uint16_t;
using Selection = __uint128_t;
using Edge = std::array<int, 3>;
using Holes = std::array<Bits, 3>;
constexpr int width = 16;
constexpr int capacity = 1 << 18;
constexpr int hashlength = 4 * capacity;
constexpr int next(int p) { return (p + 1) % 3; }
constexpr int prev(int p) { return (p + 2) % 3; }
constexpr Bits bit(int i) { return Bits(1u << i); }
constexpr Selection mark(int i) { return Selection(1) << i; }
constexpr int first(Bits s) { return std::countr_zero(s); }

struct Board {
    // A pair in classes next(p), prev(p) determines a label in class p.
    uint8_t point[3][width][width] = {};  // edge ID + 1, zero for unassigned
    Bits avoid[3][width][width] = {};
    Bits left[3][width] = {}, right[3][width] = {};
    Selection incident[3][width] = {};
    unsigned paired[3][width][width] = {};
    void put(int id, const Edge& e) {
        for (int p = 0; p < 3; ++p) {
            const int a = e[next(p)], b = e[prev(p)];
            point[p][a][b] = id + 1;
            left[p][a] |= bit(e[p]);
            right[p][b] |= bit(e[p]);
            incident[p][e[p]] |= mark(id);
        }
    }
    Bits ban(int p, int a, int b) const {
        return left[p][a] | right[p][b] | avoid[p][a][b];
    }
};

struct Witness {
    Selection cells;
    Holes free;
    unsigned slot;
};

struct Search {
    int n, m, size = 0, largest = 0, deepest = 0;
    Bits full;
    uint64_t limit, nodes = 0, produced = 0, roots = 0;
    Edge entry[128];
    Witness list[capacity];
    Selection seen[hashlength] = {};

    Search(int order, uint64_t budget) : n(order), m(n-2), full(bit(n)-1), limit(budget) {}
    void add(Selection cells, Holes holes) {
        uint64_t key = uint64_t(cells) ^ (uint64_t(cells >> 64) * 0xbf58476d1ce4e5b9ULL);
        unsigned h = unsigned((key * 0x9e3779b97f4a7c15ULL) >> 44);
        while (seen[h]) {
            if (seen[h] == cells) return;
            h = (h + 1) & (hashlength - 1);
        }
        if (size == capacity) throw std::runtime_error("matching storage limit");
        seen[h] = cells;
        list[size++] = {cells, holes, h};
        largest = std::max(largest, size);
        ++produced;
    }
    void rollback(int start) {
        while (size > start) seen[list[--size].slot] = 0;
    }
    void exchange(const Witness& w, int in, Selection out) {
        const int gone = std::countr_zero(out);
        Holes holes;
        for (int p = 0; p < 3; ++p)
            holes[p] = (w.free[p] | bit(entry[gone][p])) & ~bit(entry[in][p]);
        add((w.cells ^ out) | mark(in), holes);
    }
    // Process all newly reached matchings. A known edge meeting just one
    // matched edge can replace it. A disjoint known edge ends the branch.
    bool close(Board& b, int start) {
        for (int k = start; k < size; ++k) {
            const auto& w = list[k];
            for (int p = 0; p < 3; ++p) {
                for (Bits x = w.free[next(p)]; x; x &= x-1) {
                    for (Bits y = w.free[prev(p)]; y; y &= y-1) {
                        int i = first(x), j = first(y);
                        int in = int(b.point[p][i][j]) - 1;
                        if (in < 0) {
                            ++b.paired[p][i][j];
                            b.avoid[p][i][j] |= w.free[p];
                            if (b.ban(p, i, j) == full) return false;
                        } else {
                            Selection out = w.cells & b.incident[p][entry[in][p]];
                            if (!out) return false;
                            exchange(w, in, out);
                        }
                    }
                }
            }
        }
        return true;
    }
    bool extend(Board& b, int id) {
        const Edge& e = entry[id];
        int start = size;
        b.put(id, e);
        Selection overlap = 0;
        for (int p = 0; p < 3; ++p) overlap |= b.incident[p][e[p]];
        for (int k = 0; k < start; ++k) {
            const auto& w = list[k];
            Selection hits = overlap & w.cells;
            if (!hits) return false;
            if (std::has_single_bit(hits)) {
                exchange(w, id, hits);
            }
        }
        return close(b, start);
    }

    void visit(const Board& b, int id, int fresh) {
        if (nodes == limit) throw std::runtime_error("node limit");
        ++nodes;
        deepest = std::max(deepest, id);
        int p = -1, a = 0, c = 0;
        uint64_t bestCost = 1, bestWeight = 0;
        Bits choices = 0;
        Bits active = (bit(fresh) - 1) | bit(m) | bit(m+1);
        Bits options = active | (fresh < m ? bit(fresh) : 0);
        {
            // Only the named labels and the first unnamed label are needed.
            for (int q = 0; q < 3; ++q) {
                for (Bits x = active; x; x &= x-1) {
                    for (Bits y = active; y; y &= y-1) {
                        int i = first(x), j = first(y);
                        if (b.point[q][i][j] || !b.paired[q][i][j]) continue;
                        Bits allowed = options & ~b.ban(q, i, j);
                        if (!allowed) return;
                        int count = std::popcount(allowed);
                        uint64_t t = count-1;
                        uint64_t cost = t*t*t;
                        uint64_t weight = uint64_t(b.paired[q][i][j])+1;
                        if (p < 0 || cost * bestWeight < bestCost * weight) {
                            bestCost = cost;
                            bestWeight = weight;
                            choices = allowed;
                            p = q;
                            a = i;
                            c = j;
                        }
                    }
                }
            }
        }
        if (p < 0) throw std::runtime_error("unresolved partial square");
        if (id == 128) throw std::runtime_error("cell storage limit");
        for (; choices; choices &= choices-1) {
            int z = first(choices);
            entry[id][p] = z;
            entry[id][next(p)] = a;
            entry[id][prev(p)] = c;
            Board child = b;
            int start = size;
            if (extend(child, id)) visit(child, id+1, fresh + (fresh < m && z == fresh));
            rollback(start);
        }
    }
    void run(int a, int b) {
        Board board;
        const char* pattern[] = {
            "A......BCB..A..D.DC..E...FED.......CE.F.....CFD.F.B...AE",
            "A......BCB..A..E.DC...F...EDF......CED...C...FE.D..B..AF",
            "A.....DBCB..D....ACF..B...FD..CE...CEB....E..F.C.EB...AD"
        };
        int id = 0;
        auto fix = [&](Edge e) {
            for (int p = 0; p < 3; ++p) {
                int i = e[next(p)], j = e[prev(p)];
                if (board.point[p][i][j] || (board.ban(p,i,j)&bit(e[p])))
                    throw std::runtime_error("bad input subarray");
            }
            if (id == 128) throw std::runtime_error("cell storage limit");
            entry[id] = e;
            board.put(id,e);
            ++id;
        };
        for (int k = 0; k < m; ++k) fix({k,k,k});
        for (int side = 0; side < (b == -1 ? 1 : 2); ++side) {
            int base = 6*side;
            std::string word = pattern[side == 0 ? a : b];
            if (word.size() != 56) throw std::runtime_error("bad word length");
            for (int i = 0; i < 7; ++i)
                for (int j = 0; j < 8; ++j) {
                    char x = word[8*i+j];
                    if (i < 6 && i == j) {
                        if (x != 'A'+i) throw std::runtime_error("diagonal absent");
                        continue;
                    }
                    if (x == '.') continue;
                    if (x < 'A' || x > 'F') throw std::runtime_error("bad symbol");
                    int row = i < 6 ? base+i : m+side;
                    int col = j < 6 ? base+j : m+j-6;
                    int sym = base + x-'A';
                    fix(side == 0 ? Edge{col,row,sym} : Edge{sym,row,col});
                }
        }
        Bits free = bit(m) | bit(m+1);
        add(mark(m)-1,{free,free,free});
        if (close(board,0)) {
            roots = size;
            visit(board,id,b == -1 ? 6 : 12);
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 5) {
        std::fprintf(stderr,"usage: seed M FIRST SECOND NODE_LIMIT\n");
        return 1;
    }
    int m = std::atoi(argv[1]), a = std::atoi(argv[2]), b = std::atoi(argv[3]);
    uint64_t budget = std::strtoull(argv[4],nullptr,10);
    if (m < 12 || m+2 >= width || a < 0 || a > 2 || b < -1 || b > 2 || !budget) return 1;
    static Search s(m+2,budget);
    auto t = std::chrono::steady_clock::now();
    int code = 0;
    try { s.run(a,b); }
    catch (const std::exception& err) {
        code = 2;
        std::printf("Stopped at %s.\n",err.what());
    }
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count();
    std::printf("size %d subarrays %d %d %s nodes %llu initial %llu generated %llu peak %d depth %d %.3fs\n",
                m,a,b,code ? "UNFINISHED" : "EXCLUDED",(unsigned long long)s.nodes,
                (unsigned long long)s.roots,(unsigned long long)s.produced,s.largest,s.deepest,dt);
    return code;
}
