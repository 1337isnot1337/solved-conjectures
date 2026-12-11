// Replay the upper bound from CONSTANT.md. No input files or external solvers.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <vector>

using namespace std;
using List = vector<int>;
using Coloring = array<int, 4>;
using Clauses = vector<List>;
constexpr int z = 1 << 11;

void require(bool condition) {
    if (!condition) throw runtime_error("unverified case");
}

int size_of(int x) { return popcount(unsigned(x)); }

List groetzsch() {
    List h(11);
    for (int i = 0; i < 5; ++i) {
        int neighbors = (1 << ((i+1)%5)) | (1 << ((i+4)%5));
        h[i] = neighbors | (neighbors << 5);
        h[i+5] = neighbors | (1 << 10);
    }
    h[10] = 31 << 5;
    return h;
}

List independent(const List& g) {
    List sets;
    for (int t = 1; t < (1 << g.size()); ++t) {
        bool ok = true;
        for (int v = 0; v < int(g.size()); ++v)
            if ((t >> v & 1) && (g[v] & t)) ok = false;
        if (ok) sets.push_back(t);
    }
    return sets;
}

vector<Coloring> colorings(const List& g) {
    vector<Coloring> result;
    Coloring c{};
    auto extend = [&](auto& self, int i) -> void {
        if (i == int(g.size())) {
            result.push_back(c);
            return;
        }
        for (int& color : c) {
            if (color & g[i]) continue;
            color |= 1 << i;
            self(self, i+1);
            color ^= 1 << i;
            if (!color) break;
        }
    };
    extend(extend, 0);
    return result;
}

// The input lists are sorted. A hit on a smaller clause hits every superset.
Clauses minimal(Clauses rows) {
    sort(rows.begin(), rows.end(), [](const List& a, const List& b) {
        return a.size() != b.size() ? a.size() < b.size() : a < b;
    });
    rows.erase(unique(rows.begin(), rows.end()), rows.end());
    Clauses kept;
    for (const auto& row : rows) {
        bool redundant = false;
        for (const auto& s : kept) {
            if (includes(row.begin(), row.end(), s.begin(), s.end())) {
                redundant = true;
                break;
            }
        }
        if (!redundant) kept.push_back(row);
    }
    return kept;
}

int hits(const List& a, int x) {
    return count_if(a.begin(), a.end(), [=](int y) { return x & y; });
}

bool contains(const List& a, int x) {
    return find(a.begin(), a.end(), x) != a.end();
}

const List h = groetzsch();
const List types = independent(h);
const int m = int(types.size());
const int n = 2*m;
int mask(int x) { return types[x % m]; }
bool opposite(int x, int y) { return (x < m) != (y < m); }

// A comparison family of eleven z-types for each deletion graph.
// Entries are the masks on H, before inserting z.
const array<List, 3> reference = {{
    h,
    {133, 265, 330, 385, 594, 660, 960, 1029, 1033, 1034, 1044},
    {133, 265, 266, 385, 530, 660, 770, 896, 1033, 1034, 1044}
}};

Clauses bases(int d) {
    List g = h;
    int neighbors = ((1 << d)-1) << 5;
    g.push_back(neighbors);
    for (int i = 0; i < 11; ++i) if (neighbors >> i & 1) g[i] |= z;
    auto sets = independent(g);
    Clauses rows;
    for (const auto& c : colorings(g)) {
        List row;
        for (int s : sets)
            if ((s & c[0]) && (s & c[1]) && (s & c[2]) && (s & c[3]))
                row.push_back(s);
        rows.push_back(row);
    }
    rows = minimal(rows);
    // Put singleton clauses first, then the ones requiring z-types alone.
    auto rank = [](const List& row) {
        if (row.size() == 1) return 0;
        return all_of(row.begin(), row.end(), [](int s) {return s & z;}) ? 1 : 2;
    };
    stable_sort(rows.begin(), rows.end(), [&](const List& a, const List& b) {
        return rank(a) < rank(b);
    });

    List standard;
    require(reference[d].size() == 11);
    for (int s : reference[d]) {
        require(contains(sets, s | z) && !contains(standard, s | z));
        standard.push_back(s | z);
    }
    for (const auto& row : rows)
        if (row.size() == 1 && !(row[0] & z)) standard.push_back(row[0]);

    auto penalty = [](const List& a) {
        int value = 0;
        for (int s : a) if (s & z) value += 11 - size_of(s);
        return value;
    };
    List reference_hits;
    for (int x : types) reference_hits.push_back(hits(reference[d], x));
    const int reference_penalty = penalty(standard);

    Clauses result{standard};
    List chosen, with_z;
    vector<bool> excluded(2*z);
    auto search = [&](auto& self, int r) -> void {
        if (with_z.size() >= 11) {
            int spare = penalty(with_z) - reference_penalty;
            for (int i = 0; i < m && spare >= 0; ++i)
                spare -= max(0, reference_hits[i] - hits(with_z, types[i]));
            if (spare >= 0) return;
        }
        auto met = [&](const List& row) {
            return any_of(row.begin(), row.end(), [&](int x) {return contains(chosen, x);});
        };
        while (r < int(rows.size()) && met(rows[r])) ++r;
        if (r == int(rows.size())) {
            require(with_z.size() >= 11);
            // Only inclusion-minimal covers are needed.
            for (int x : chosen) {
                bool private_row = false;
                for (const auto& row : rows) if (contains(row, x)) {
                    int count = 0;
                    for (int s : chosen) count += contains(row, s);
                    if (count == 1) { private_row = true; break; }
                }
                if (!private_row) return;
            }
            result.push_back(chosen);
            return;
        }
        List tried;
        for (int x : rows[r]) if (!excluded[x]) {
            chosen.push_back(x);
            if (x & z) with_z.push_back(x);
            self(self, r+1);
            if (x & z) with_z.pop_back();
            chosen.pop_back();
            tried.push_back(x);
            excluded[x] = true;
        }
        for (int x : tried) excluded[x] = false;
    };
    search(search, 0);
    cout << "d=" << d << ", rainbow clauses " << rows.size()
         << ", retained bases " << result.size() << endl;
    return result;
}

// Work only with the two families avoiding z. Include both empty types.
// Each pattern specifies distinct colors for those two vertices.
struct Pattern {
    List choices;
    int blockers = 0;

    Pattern(const Coloring& c, int left, int right) {
        for (int i = 0; i < n; ++i) {
            int home = i < m ? left : right;
            int options = 0;
            if (!(mask(i) & c[home])) options = 1 << home;
            else for (int a = 0; a < 4; ++a)
                if (a != left && a != right && !(mask(i) & c[a])) options |= 1 << a;
            choices.push_back(options);
            blockers += !options;
        }
    }
};

struct Search {
    Clauses rows, covers, intersections;
    vector<Pattern> patterns;
    List price, met, selected;
    vector<bool> unavailable;
    long long nodes = 0, greedy = 0;

    Search() : covers(n), intersections(n), price(n), unavailable(n) {
        for (int x = 0; x < n; ++x)
            for (int y = 0; y < n; ++y)
                if (opposite(x,y) && (mask(x) & mask(y))) intersections[x].push_back(y);

        for (const auto& c : colorings(h)) {
            // First try assigning disjoint palettes to the two sides.
            for (int palette = 1; palette < 15; ++palette) {
                List row;
                for (int x = 0; x < n; ++x) {
                    bool ok = false;
                    for (int a = 0; a < 4; ++a)
                        if ((palette >> a & 1) == (x < m) && !(mask(x) & c[a])) ok = true;
                    if (!ok) row.push_back(x);
                }
                rows.push_back(row);
            }
            for (int a = 0; a < 4; ++a)
                for (int b = 0; b < 4; ++b)
                    if (a != b) patterns.emplace_back(c, a, b);
        }
        rows = minimal(rows);
        for (int i = 0; i < int(rows.size()); ++i)
            for (int x : rows[i]) covers[x].push_back(i);
        for (const auto& c : covers) require(!c.empty());
        sort(patterns.begin(), patterns.end(), [](const auto& a, const auto& b) {
            return a.blockers < b.blockers;
        });
        cout << "Palette clauses " << rows.size() << ", patterns " << patterns.size() << endl;
    }

    // Find a 4-colorable superset of the selected types. Any successful
    // extension to chromatic number five must add at least one omitted type.
    List omitted(int budget) {
        ++greedy;
        for (const auto& p : patterns) {
            if (any_of(selected.begin(), selected.end(), [&](int x) {
                    return !p.choices[x];
                })) continue;
            array<List, 4> by_color;
            auto paint = [&](int x) {
                for (int option = p.choices[x]; option; option &= option-1) {
                    auto& group = by_color[countr_zero(unsigned(option))];
                    bool ok = true;
                    for (int y : group)
                        if (opposite(x,y) && !(mask(x) & mask(y))) { ok = false; break; }
                    if (ok) { group.push_back(x); return true; }
                }
                return false;
            };
            if (!all_of(selected.begin(), selected.end(), paint)) continue;
            List missing;
            for (int i = 0; i < n; ++i)
                if (!unavailable[i] && price[i] <= budget && !paint(i)) missing.push_back(i);
            return missing;
        }
        throw runtime_error("could not exhibit a coloring");
    }

    void change(int x, int delta) {
        for (int i : covers[x]) met[i] += delta;
        for (int y : intersections[x]) price[y] += delta;
    }

    // Check all extensions of a node. Allocate the remaining price of a
    // type at most once across the unhit clauses (a packing lower bound).
    void search(int budget) {
        ++nodes;
        constexpr int absent = 1000;
        array<int, 204> unused;
        for (int i = 0; i < n; ++i)
            unused[i] = unavailable[i] || price[i] > budget ? absent : price[i];
        int best = n+1, row = -1, bound = 0;
        for (int i = 0; i < int(rows.size()); ++i) if (!met[i]) {
            int low = absent, count = 0;
            for (int x : rows[i]) {
                count += unused[x] != absent;
                low = min(low, unused[x]);
            }
            if (!count) return;
            if (low) {
                bound += low;
                if (bound > budget) return;
                for (int x : rows[i]) if (unused[x] != absent) unused[x] -= low;
            }
            if (count < best) { best = count; row = i; }
        }
        List options;
        if (row == -1) options = omitted(budget);
        else for (int x : rows[row]) if (unused[x] != absent) options.push_back(x);
        sort(options.begin(), options.end(), [&](int a, int b) {
            return price[a]*int(covers[b].size()) < price[b]*int(covers[a].size());
        });
        for (int x : options) {
            unavailable[x] = true;
            selected.push_back(x);
            change(x, 1);
            search(budget-price[x]);
            change(x, -1);
            selected.pop_back();
        }
        for (int x : options) unavailable[x] = false;
    }

    // With d=0 and the standard pair, reflect or rotate the pentagon,
    // and optionally swap sides. Earlier excluded orbits are invariant.
    void symmetric(int budget) {
        List order;
        for (int i = 0; i < n; ++i) order.push_back(i);
        sort(order.begin(), order.end(), [&](int a, int b) {
            return covers[a].size() > covers[b].size();
        });
        for (int x : order) if (!unavailable[x]) {
            List orbit;
            for (int shift = 0; shift < 5; ++shift) for (int sign : {-1, 1}) {
                int t = mask(x) & (1 << 10);
                for (int i = 0; i < 10; ++i) if (mask(x) >> i & 1)
                    t |= 1 << ((shift + sign*(i%5) + 5)%5 + (i/5)*5);
                int j = int(find(types.begin(), types.end(), t) - types.begin());
                require(j < m);
                if (!contains(orbit, j)) { orbit.push_back(j); orbit.push_back(j+m); }
            }
            if (orbit.size() < 10) continue;
            require(contains(orbit, x));
            unavailable[x] = true;
            selected.push_back(x);
            change(x, 1);
            search(budget-price[x]);
            change(x, -1);
            selected.pop_back();
            for (int y : orbit) unavailable[y] = true;
        }
        search(budget);
    }

    bool check(int d, const List& a, const List& b, bool use_symmetry) {
        int budget = 20 + d + 35;
        for (int x : a) budget += size_of(x) - hits(b, x);
        for (int y : b) budget += size_of(y);
        fill(unavailable.begin(), unavailable.end(), false);
        met.assign(rows.size(), 0);
        selected.clear();
        for (int i = 0; i < n; ++i) {
            price[i] = hits(i < m ? b : a, mask(i)) - size_of(mask(i));
            require(price[i] >= 0);
            if (contains(i < m ? a : b, mask(i))) {
                unavailable[i] = true;
                selected.push_back(i);
                for (int r : covers[i]) ++met[r];
            }
        }
        if (budget < 0) return false;
        if (use_symmetry) {
            require(selected.empty() && a == b && a.size() == 11);
            symmetric(budget);
        }
        else search(budget);
        return true;
    }
};

int main(int argc, char** argv) {
    require(argc == 1 || (argc == 2 && string_view(argv[1]) == "--no-symmetry"));
    require(m == 102);
    Search solver;
    for (int d = 0; d <= 2; ++d) {
        auto families = bases(d);
        int pairs = 0;
        solver.nodes = solver.greedy = 0;
        for (int i = 0; i < int(families.size()); ++i)
            for (int j = 0; j <= i; ++j)
                pairs += solver.check(d, families[i], families[j], !d && !i && argc == 1);
        cout << "Within budget: " << pairs << " pairs, " << solver.nodes
             << " nodes, " << solver.greedy << " coloring extensions" << endl;
    }
    cout << "All corrections above -36 excluded." << endl;
}
