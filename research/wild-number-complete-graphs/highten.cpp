// Nine ordinary vertices. Each ordinary six-set has weight at least four,
// and each seven-set with one exception has weight at least seven.
// This check uses only the matching and weight constraints.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>

#ifdef NDEBUG
#error "This checker needs assertions."
#endif

using Mask = unsigned;
using Num = std::uint64_t;
constexpr Mask bit(int i) { return 1u << i; }
int count(Mask x) { return std::popcount(x); }
int first(Mask x) { return std::countr_zero(x); }
constexpr Mask single = bit(15);

struct Search {
    // a colours of frequency two, b of frequency three, h of frequency four.
    // Number the repeated colours consecutively in this order.
    int a, b, h, n, w;
    Mask two, three, at[9]{}, high[9]{};
    int miss[9]{}, lose[9]{}, left[6]{}, both[9][9]{}, need[9][9]{};
    Num patterns = 0, supports = 0, nodes = 0, leaves = 0, tested = 0, stars = 0;

    Search(int a, int b, int h) : a(a), b(b), h(h), n(a+b), w(42-n) {
        two = bit(a)-1;
        three = (bit(n)-1) ^ two;
        for (int i = 0; i < n; ++i) left[i] = i < a ? 4 : 6;
        omissions(0,h,0);
    }

    // Each frequency-four colour misses exactly one vertex.
    void omissions(int i, int rest, int low) {
        if (i == 9) {
            assert(rest == 0);
            ++patterns;
            int z = n;
            for (int j = 0; j < 9; ++j) {
                high[j] = (bit(n+h)-bit(n)) ^ (bit(z+miss[j])-bit(z));
                z += miss[j];
            }
            rows(0,0);
            return;
        }
        for (int k = low; k*(9-i) <= rest; ++k) {
            if (i == 8 && k != rest) continue;
            miss[i] = k;
            omissions(i+1,rest-k,k);
        }
    }

    // Fill the incidence matrix of the remaining repeated colours.
    // split records adjacent columns already distinguished by earlier rows.
    void rows(int i, Mask split) {
        if (i == 9) {
            ++supports;
            startEdges();
            return;
        }
        Mask must = 0, zero = 0;
        for (int j = 0; j < n; ++j) {
            if (left[j] == 9-i) must |= bit(j);
            if (left[j] == 0) zero |= bit(j);
        }
        Mask maybe = (bit(n)-1) & ~(must | zero);
        Mask cap = i && miss[i-1] == miss[i] ? at[i-1] & (bit(n)-1) : bit(n)-1;
        Mask last = (two & ~(two >> 1)) | (three & ~(three >> 1));
        for (Mask s = maybe;; s = (s-1) & maybe) {
            Mask m = s | must;
            Mask reversed = m & ~(m >> 1);
            if (m <= cap && !(reversed & ~(split | last)) && addRow(i,m)) {
                for (Mask v = m; v; v &= v-1) --left[first(v)];
                rows(i+1,split | (m ^ (m >> 1)));
                for (Mask v = m; v; v &= v-1) ++left[first(v)];
            }
            if (!s) break;
        }
    }

    // Pair and triple restrictions before the edges are assigned.
    bool addRow(int i, Mask m) {
        at[i] = high[i] | m;
        if (count(at[i]) > 8) return false;
        lose[i] = 3*count(high[i]) + count(m) + count(m & three);
        if (lose[i] > w-20) return false;
        for (int j = 0; j < i; ++j) {
            both[j][i] = both[i][j] = count(at[i] & at[j]);
            int d = 10-w+lose[i]+lose[j]-both[i][j];
            if (d > 2) return false;
            if (d >= 2 && !(high[i] & high[j])) return false;
            if (d >= 1 && !(at[i] & at[j] & ~two)) return false;
            need[i][j] = need[j][i] = std::max(0,d);
            for (int k = 0; k < j; ++k) {
                int q = w-lose[i]-lose[j]-lose[k]+both[i][j]+both[i][k]+both[j][k];
                int upper = 3 + int(miss[i]>0) + int(miss[j]>0) + int(miss[k]>0);
                if (q+upper < 4) return false;
            }
        }
        for (int j = 0; j <= i; ++j) {
            int n1 = 0, n2 = 0;
            for (int k = 0; k <= i; ++k) {
                n1 += need[j][k] >= 1;
                n2 += need[j][k] >= 2;
            }
            if (n1 > count(at[j] & ~two) || n2 > count(high[j])) return false;
        }
        return true;
    }

    struct Pair { int i,j; } edge[36]{};
    struct Choice { Mask domain[36]{}; };

    // For each of the three edges and each positive threshold k,
    // above holds the colours for which 1 + g is at least k.
    struct Triple {
        int bound, pair[3];
        Mask above[3][4]{};

        int maximum(const Choice& x, int i) const {
            Mask d = x.domain[pair[i]];
            for (int k = 3; k > 0; --k) if (d & above[i][k]) return k;
            return 0;
        }
    } triples[84]{};

    void startEdges() {
        int k = 0, id[9][9]{};
        Choice x;
        for (int i = 0; i < 9; ++i) for (int j = 0; j < i; ++j) {
            Mask m = (at[i] & at[j]) | single;
            if (need[i][j] >= 1) m &= ~(two | single);
            if (need[i][j] >= 2) m &= ~three;
            if (!m) return;
            id[i][j] = id[j][i] = k;
            x.domain[k] = m;
            edge[k++] = {i,j};
        }
        int q = 0;
        for (int i = 0; i < 9; ++i) for (int j = 0; j < i; ++j)
        for (int l = 0; l < j; ++l) {
            Triple& t = triples[q++];
            t.bound = 7-w+lose[i]+lose[j]+lose[l]-both[i][j]-both[i][l]-both[j][l];
            int r = 0;
            for (int z : {i,j,l}) {
                t.pair[r] = z == i ? id[j][l] : z == j ? id[i][l] : id[i][j];
                t.above[r][1] = ~(at[z] & two);
                t.above[r][2] = ~(two | single | (at[z] & three));
                t.above[r][3] = ~(two | single | three | at[z]);
                ++r;
            }
        }
        solve(x);
    }

    void solve(Choice x) {
        ++nodes;
        bool changed;
        do {
            changed = false;
            Mask assigned[9]{}, once[9]{}, multi[9]{};
            int fresh[9]{};
            for (int p = 0; p < 36; ++p) {
                Mask m = x.domain[p];
                if (!m) return;
                for (int v : {edge[p].i,edge[p].j}) {
                    multi[v] |= once[v] & m;
                    once[v] |= m;
                    if (count(m) == 1) {
                        if (m == single) ++fresh[v];
                        else {
                            if (assigned[v] & m) return;
                            assigned[v] |= m;
                        }
                    }
                }
            }
            for (int i = 0; i < 9; ++i) {
                if (at[i] & ~once[i]) return;
                if (count(at[i])+fresh[i] > 8) return;
                if (count(at[i])+fresh[i] == 8) assigned[i] |= single;
            }
            // A repeated colour with a unique incident option forces that edge.
            for (int p = 0; p < 36; ++p) if (count(x.domain[p]) >= 2) {
                int i = edge[p].i, j = edge[p].j;
                Mask m = x.domain[p], forced = m & ~(multi[i] & multi[j]) & ~single;
                if (count(forced) >= 2) return;
                if (forced) m = forced;
                m &= ~(assigned[i] | assigned[j]);
                if (!m) return;
                if (x.domain[p] != m) {
                    x.domain[p] = m;
                    changed = true;
                }
            }
            // Each contribution can fall short of its maximum by at most slack.
            for (const auto& t : triples) {
                int v[3] = {t.maximum(x,0),t.maximum(x,1),t.maximum(x,2)};
                int slack = v[0]+v[1]+v[2]-t.bound;
                if (slack < 0) return;
                for (int q = 0; q < 3; ++q) if (v[q] > slack) {
                    Mask& m = x.domain[t.pair[q]];
                    Mask allowed = t.above[q][v[q]-slack];
                    if (m & ~allowed) {
                        m &= allowed;
                        changed = true;
                    }
                }
            }
        } while (changed);
        int p = -1, best = 100;
        for (int i = 0; i < 36; ++i) {
            int k = count(x.domain[i]);
            if (k > 1 && k < best) {
                best = k;
                p = i;
            }
        }
        if (p == -1) {
            ++leaves;
            verify(x);
            return;
        }
        for (Mask d = x.domain[p]; d; d &= d-1) {
            x.domain[p] = d & -d;
            solve(x);
        }
    }

    // Record the edge sequence after renaming colours by first appearance.
    using Key = std::array<std::uint8_t,36>;
    std::set<Key> seen;
    using Order = std::array<int,9>;
    Order identity{0,1,2,3,4,5,6,7,8};
    int colour[9][9]{};
    Mask incident[9]{};

    Key key(const Order& perm) const {
        Key result{};
        int rename[15]{}, next = 0;
        for (int k = 0; k < 36; ++k) {
            int c = colour[perm[edge[k].i]][perm[edge[k].j]];
            if (!rename[c]) rename[c] = ++next;
            result[k] = rename[c];
        }
        return result;
    }

    void orbit(Order& perm, int depth) {
        if (depth == 9) {
            seen.insert(key(perm));
            return;
        }
        for (int j = depth; j < 9; ++j) {
            int x = perm[j];
            if (miss[x] != miss[depth] || lose[x] != lose[depth]) continue;
            bool ok = true;
            for (int k = 0; k < depth; ++k)
                if (both[depth][k] != both[x][perm[k]]) ok = false;
            if (!ok) continue;
            std::swap(perm[j],perm[depth]);
            orbit(perm,depth+1);
            std::swap(perm[j],perm[depth]);
        }
    }

    // At the exceptional centre, avoid all colours of frequency four.
    // Every colour of frequency one must occur on a spoke.
    void verify(const Choice& x) {
        int fresh = n+h;
        for (int p = 0; p < 36; ++p) {
            int c = first(x.domain[p]);
            if (c == 15) c = fresh++;
            colour[edge[p].i][edge[p].j] = colour[edge[p].j][edge[p].i] = c;
        }
        assert(fresh == 15);
        if (seen.count(key(identity))) return;
        orbit(identity,0);
        ++tested;
        assert(h <= 6);
        for (int i = 0; i < 9; ++i) {
            incident[i] = 0;
            for (int j = 0; j < 9; ++j) if (i != j) incident[i] |= bit(colour[i][j]);
            assert(count(incident[i]) == 8);
        }
        Mask rare = bit(15)-bit(n+h);
        for (Mask u = 0; u < bit(n); ++u) if (count(rare | u) == 9)
            tryLow(rare | u);
    }

    struct Test {
        int j, k;
        int value[15]{}, bound = -7;
    };
    std::vector<Test> tests[9];
    int spoke[9]{};

    void tryLow(Mask low) {
        assert(count(low) == 9);
        for (auto& row : tests) row.clear();
        for (int i = 0; i < 9; ++i) for (int j = 0; j < i; ++j)
        for (int k = 0; k < j; ++k) {
            Test t{j,k};
            Mask retained = 511 ^ bit(i) ^ bit(j) ^ bit(k);
            for (Mask u = retained; u; u &= u-1)
                for (Mask v = u & (u-1); v; v &= v-1)
                    ++t.value[colour[first(u)][first(v)]];
            int weight = 0;
            for (int c = 0; c < 15; ++c) {
                weight += t.value[c]*(t.value[c]-1)/2;
                if (low & bit(c)) t.bound += t.value[c];
            }
            assert(weight >= 4);
            t.bound += weight;
            if (t.bound < 0) return;
            tests[i].push_back(t);
        }
        star(0,low);
    }

    // For the six-set omitting i,j,k, subtract the contributions of
    // exactly those three spokes from the putative full increment.
    void star(int i, Mask left) {
        if (i == 9) {
            ++stars;
            return;
        }
        for (Mask u = left & ~incident[i]; u; u &= u-1) {
            int c = first(u);
            spoke[i] = c;
            bool ok = true;
            for (const Test& t : tests[i]) {
                if (t.value[c]+t.value[spoke[t.j]]+t.value[spoke[t.k]] > t.bound) {
                    ok = false;
                    break;
                }
            }
            if (ok) star(i+1,left ^ bit(c));
        }
    }
};

int main() {
    for (int a = 0; a <= 6; ++a) for (int b = 0; b <= 6-a; ++b) {
        if ((21-a-2*b) % 3) continue;
        int h = (21-a-2*b)/3;
        Search s(a,b,h);
        std::cout << a << ' ' << b << ' ' << h << " patterns " << s.patterns
                  << " supports " << s.supports << " nodes " << s.nodes
                  << " assignments " << s.leaves << " tested " << s.tested
                  << " stars " << s.stars << std::endl;
        if (s.stars) return EXIT_FAILURE;
    }
}
