// Seven-symbol right arrays that satisfy the joint omission bounds.
// Usage: ./cross7 7 NODE_LIMIT >words7.txt
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <exception>
#include <stdexcept>

using Bits = std::uint32_t;
constexpr int L = 9;
constexpr Bits flag(int x) { return Bits(1) << x; }
constexpr int first(Bits s) { return std::countr_zero(s); }


// For each number of occupied cells in one external symbol class, list
// simultaneous upper envelopes for other columns and rows from genbounds.py.
constexpr int slots[8][5][2] = {
    {{34,26}},
    {{26,19}},
    {{22,16}},
    {{14,14},{15,11},{16,6},{17,5},{18,2}},
    {{11,12},{12,5},{14,4}},
    {{5,10},{7,9},{8,3},{9,1}},
    {{4,5},{5,3},{6,2},{8,0}},
    {{2,3},{3,2},{4,1}}
};

int sideLimit[8][65];
void init(){
    for (int i=0;i<=7;i++)
        for (int j=0;j<=64;j++) {
            int b = -1;
            for(auto &f:slots[i]) if(f[0]>=j) b=std::max(b,f[1]);
            sideLimit[i][j]=b;
        }
}

struct Board {
    Bits friends[L] = {};  // columns jointly omitted with a given column
    Bits cofree[L] = {};   // rows jointly omitted with a given column
    Bits occupied[L] = {}; // rows already filled in a given column
    int cell[L][L] = {};   // symbol + 1
    Bits row[L] = {}, col[L] = {}, used[L] = {}, required[L] = {};
    Bits rows[L] = {};     // rows where a symbol is known
    int where[L][L] = {}; // column of (symbol, row)

    void set(int r, int c, int s) {
        cell[r][c] = s+1;
        occupied[c] |= flag(r);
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
            for(Bits x=cs;x;x&=x-1) {
                int j=first(x);
                b.cofree[j] |= flag(r);
                b.friends[j] |= cs ^ flag(j);
            }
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

    // Required cells will be filled in any closed extension. All rows and
    // columns in the intended array are omittable, so have degree at least 2.
    bool possible(const Board& b) {
        int d[9], weight[8];
        for(int r=0;r<8;++r) weight[r] = std::max(1, std::popcount(b.used[r]|b.required[r])-1);
        for(int c=0;c<9;++c) {
            d[c] = std::max(2, std::popcount(b.cofree[c]|b.occupied[c]));
            if(d[c]>7) return false;
        }
        for(int c=0;c<9;++c){
            int need = 0, side = 0;
            for(Bits x=b.friends[c];x;x&=x-1) need+=d[first(x)];
            for(Bits x=b.cofree[c];x;x&=x-1) side+=weight[first(x)];
            if(need>64 || sideLimit[d[c]][need]<side) return false;
        }
        return true;
    }

    void visit(const Board& b, int fresh, int filled) {
        if (nodes == cap) throw std::runtime_error("node limit");
        ++nodes;
        if (!possible(b)) return;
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
                if (solutions > 2500) throw std::runtime_error("output limit");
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
        b.cofree[h]=b.cofree[h+1]=flag(h);
        b.friends[h]=flag(h+1);
        b.friends[h+1]=flag(h);
        visit(b,0,h);
    }
};

int main(int argc, char** argv) {
    if (argc != 3) return 1;
    int h = std::atoi(argv[1]);
    auto limit = std::strtoull(argv[2],nullptr,10);
    if (h != 7 || !limit) return 1;
    init();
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
