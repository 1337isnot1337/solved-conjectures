// Closure search in partial Latin arrays with h+1 rows, h+2 columns, h symbols.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <exception>
#include <stdexcept>

using Bits = std::uint32_t;
constexpr int L = 24;
constexpr Bits flag(int x) { return Bits(1) << x; }
constexpr int first(Bits s) { return std::countr_zero(s); }

struct Board {
    int cell[L][L] = {};   // symbol + 1
    Bits row[L] = {}, col[L] = {}, used[L] = {}, required[L] = {};
    Bits rows[L] = {};     // rows where a symbol is known
    int where[L][L] = {}; // column of (symbol, row)

    void set(int r, int c, int s) {
        cell[r][c] = s+1;
        row[r] |= flag(s);
        col[c] |= flag(s);
        used[r] |= flag(c);
        rows[s] |= flag(r);
        where[s][r] = c;
    }
};

struct Search {
    int h;
    Bits symbols, allrows, allcols;
    std::uint64_t cap, nodes = 0, matched = 0;
    int longest = 0;
    unsigned long long solutions = 0;
    Search(int h, std::uint64_t n) :
        h(h), symbols(flag(h)-1), allrows(flag(h+1)-1), allcols(flag(h+2)-1), cap(n) {}

    // Enumerate matches using all remaining symbols, disjoint from our choices.
    bool complete(Board& b, Bits todo, Bits rs, Bits cs) {
        if (!todo) {
            ++matched;
            int r = first(rs);
            b.required[r] |= cs;
            return std::popcount(b.used[r] | b.required[r]) <= h;
        }
        int s = -1, smallest = h+2;
        for (Bits t = todo; t; t &= t-1) {
            int k = first(t);
            int count = std::popcount(b.rows[k] & rs);
            if (count < smallest) {
                s = k;
                smallest = count;
                if (count <= 1) break;
            }
        }
        for (Bits x = b.rows[s] & rs; x; x &= x-1) {
            int r = first(x), c = b.where[s][r];
            if ((cs & flag(c)) &&
                !complete(b,todo ^ flag(s), rs ^ flag(r), cs ^ flag(c))) return false;
        }
        return true;
    }

    void visit(const Board& b, int fresh, int filled) {
        if (nodes == cap) throw std::runtime_error("node limit");
        ++nodes;
        longest = std::max(longest,filled);
        int r = -1, c = -1, best = h+1;
        Bits answers = 0;
        for (int i = 0; i <= h; ++i) {
            for (Bits y = b.required[i] & ~b.used[i]; y; y &= y-1) {
                int j = first(y);
                Bits possible = symbols & ~(b.row[i] | b.col[j]);
                // Unused names permute simultaneously on the original diagonal.
                possible &= flag(fresh+1)-1;
                if (!possible) return;
                if (std::popcount(possible) < best) {
                    r = i;
                    c = j;
                    best = std::popcount(possible);
                    answers = possible;
                }
            }
        }
        if (r < 0) {
            if (fresh == h) {
                ++solutions;
                for (int a = 0; a < h+1; ++a)
                    for (int d = 0; d < h+2; ++d)
                        std::putchar(b.cell[a][d] ? 'A'+b.cell[a][d]-1 : '.');
                std::putchar('\n');
            }
            return;
        }
        for (Bits z = answers; z; z &= z-1) {
            int s = first(z);
            Board child = b;
            child.set(r,c,s);
            if (complete(child, symbols ^ flag(s), allrows ^ flag(r), allcols ^ flag(c)))
                visit(child,fresh+(s==fresh),filled+1);
        }
    }
    void run() {
        Board b;
        for (int s = 0; s < h; ++s) b.set(s,s,s);
        b.required[h] = flag(h)|flag(h+1);
        visit(b,0,h);
    }
};

int main(int argc, char** argv) {
    if (argc != 3) return 1;
    int h = std::atoi(argv[1]);
    auto limit = std::strtoull(argv[2],nullptr,10);
    if (h < 0 || h > L-2 || !limit) return 1;
    Search test(h,limit);
    int code = 0;
    try {
        test.run();
    } catch (const std::exception& err) {
        std::printf("Stopped at %s.\n",err.what());
        code = 2;
    }
    std::fprintf(stderr,"solutions %llu h %d %s nodes %llu new_matchings %llu depth %d\n",test.solutions,h,
                code ? "UNFINISHED" : "ENUMERATED", (unsigned long long)test.nodes,
                (unsigned long long)test.matched,test.longest);
    return code;
}
