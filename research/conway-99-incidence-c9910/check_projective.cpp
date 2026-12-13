// Eliminate the degree-nine projective semilinear group. See projective.md.
#ifdef NDEBUG
#error Enable assertions.
#endif
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <vector>

using namespace std;

constexpr int order = 1512, grids = 5040;
using Perm = array<int, 9>;
using Grid = array<int, 81>;
using Mask = bitset<order>;
using Packet = array<int, 9>;

vector<Perm> group;
vector<Grid> boards;
int inverse_id[order], complement_id[grids], root[grids], normalize[grids];
unsigned short act[order][grids], conjugate_id[order][order];
vector<int> roots, stabilizer[grids];
Perm occupied[order];
Mask covers[81];
vector<int> through[81];

Perm compose(const Perm &g, const Perm &h) {
    Perm p;
    for (int i = 0; i < 9; ++i) p[i] = g[h[i]];
    return p;
}

void setup_group() {
    // GAP 9T32 in zero-based image notation. The first three generate 9T27.
    Perm generators[] = {{8,2,1,4,3,6,5,7,0}, {1,3,5,2,0,6,4,7,8},
                         {0,4,5,6,1,2,3,8,7}, {0,3,4,5,6,1,2,7,8}};
    map<Perm, int> id;
    for (int n : {3, 4}) {
        group = {{0,1,2,3,4,5,6,7,8}};
        id = {{group[0], 0}};
        for (size_t i = 0; i < group.size(); ++i) {
            for (int j = 0; j < n; ++j) {
                Perm p = compose(group[i], generators[j]);
                if (id.emplace(p, group.size()).second) group.push_back(p);
            }
        }
        assert(group.size() == (n == 3 ? 504 : order));
    }
    for (int g = 0; g < order; ++g) {
        Perm inv;
        for (int x = 0; x < 9; ++x) {
            inv[group[g][x]] = x;
            int cell = 9 * x + group[g][x];
            occupied[g][x] = cell;
            covers[cell].set(g);
            through[cell].push_back(g);
        }
        inverse_id[g] = id.at(inv);
        for (int h = 0; h < order; ++h)
            conjugate_id[g][h] = id.at(compose(group[g], compose(group[h], inv)));
    }
}

void setup_grids() {
    map<Grid, int> id;
    Perm p = {0,1,2,3,4,5,6,7,8};
    do {
        if (p[0] || p[1] > p[2] || p[3] > p[6] || p[1] > p[3]) continue;
        Grid r;
        for (int i = 0; i < 9; ++i)
            for (int j = 0; j < 9; ++j)
                r[9 * p[i] + p[j]] = i != j && (i / 3 == j / 3 || i % 3 == j % 3);
        id.emplace(r, boards.size());
        boards.push_back(r);
    } while (next_permutation(p.begin(), p.end()));
    assert(id.size() == grids && boards.size() == grids);
    for (int r = 0; r < grids; ++r) {
        Grid image;
        for (int i = 0; i < 81; ++i) image[i] = (i % 10 != 0) - boards[r][i];
        complement_id[r] = id.at(image);
        root[r] = grids;
        for (int g = 0; g < order; ++g) {
            for (int i = 0; i < 81; ++i)
                image[9 * group[g][i / 9] + group[g][i % 9]] = boards[r][i];
            int s = act[g][r] = id.at(image);
            if (s == r) stabilizer[r].push_back(g);
            if (s < root[r]) {
                root[r] = s;
                normalize[r] = g;
            }
        }
        if (root[r] == r) roots.push_back(r);
    }
    assert(roots.size() == 6);
}

void fill_paths(Grid &left, Mask live, Packet &path, int depth, vector<Packet> &out) {
    if (depth == 9) {
        assert(left == Grid{});
        out.push_back(path);
        return;
    }
    size_t least = order + 1;
    int pivot = -1;
    for (int i = 0; i < 81; ++i) if (left[i]) {
        size_t count = (live & covers[i]).count();
        if (!count) return;
        if (count < least) {
            least = count;
            pivot = i;
        }
    }
    assert(pivot >= 0);
    for (int g : through[pivot]) if (live[g]) {
        path[depth] = g;
        Mask next = live;
        for (int i : occupied[g]) if (--left[i] == 0) next &= ~covers[i];
        fill_paths(left, next, path, depth + 1, out);
        for (int i : occupied[g]) ++left[i];
        live.reset(g); // Repetitions allowed above, omit g in later siblings.
    }
}

struct Entry {
    int r, s;
    Packet path;
};

vector<Entry> collect() {
    vector<Entry> entries;
    int pairs = 0, feasible = 0, packets = 0;
    for (int r : roots) for (int s = 0; s < grids; ++s) {
        if (s == complement_id[r]) continue;
        bool first = true;
        for (int g : stabilizer[r]) if (act[g][s] < s) first = false;
        if (!first) continue;
        ++pairs;
        Mask live;
        live.set();
        Grid left;
        for (int i = 0; i < 81; ++i) {
            left[i] = 2 - (i % 10 == 0) - boards[r][i] - boards[s][i];
            if (!left[i]) live &= ~covers[i];
        }
        Packet path;
        vector<Packet> out;
        fill_paths(left, live, path, 0, out);
        feasible += !out.empty();
        packets += out.size();
        // Restore every second board with first board r. One transporter suffices.
        set<int> seen;
        for (int g : stabilizer[r]) if (seen.insert(act[g][s]).second) {
            for (auto &word : out) {
                Entry e{r, act[g][s], {}};
                for (int i = 0; i < 9; ++i) e.path[i] = conjugate_id[g][word[i]];
                entries.push_back(e);
            }
        }
    }
    cout << "Pair orbits, feasible, packets, expanded: " << pairs << ' '
         << feasible << ' ' << packets << ' ' << entries.size() << endl;
    return entries;
}

vector<Entry> prune(const vector<Entry> &entries) {
    // S(r,g) consists of second boards with g allowed on the pair.
    map<pair<int, int>, set<int>> support;
    for (int r : roots) for (int g = 0; g < order; ++g)
        support[{r,g}].insert(complement_id[r]);
    for (const auto &e : entries)
        for (int g : e.path) support[{e.r,g}].insert(e.s);
    vector<Entry> kept;
    for (const auto &e : entries) {
        int p = normalize[e.s];
        bool valid = true;
        for (int g : e.path) {
            const auto &right = support.at({root[e.s], conjugate_id[p][g]});
            bool found = false;
            for (int t : support.at({e.r, inverse_id[g]}))
                if (right.count(act[p][act[inverse_id[g]][t]])) found = true;
            if (!found) valid = false;
        }
        if (valid) kept.push_back(e);
    }
    cout << "Surviving entries: " << kept.size() << endl;
    return kept;
}

int main() {
    setup_group();
    setup_grids();
    auto entries = collect();
    assert(entries.size() == 3278);
    entries = prune(entries);
    assert(entries.size() == 35);
    entries = prune(entries);
    assert(entries.empty());
}
