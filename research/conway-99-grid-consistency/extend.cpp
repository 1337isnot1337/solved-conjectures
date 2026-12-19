// Outside-neighborhood test for the two agreements on one line.
// Read the output of charts.py. The chart has N sites and R exterior sites.
// Bits index the chart and optionally one pivot. Large masks index its exterior.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error "assertions required"
#endif
using Bits = uint32_t;
using Large = __uint128_t;
constexpr Bits flag(int i) { return Bits(1) << i; }
constexpr Large node(int i) { return Large(1) << i; }
constexpr int N = 29, R = 99 - N;
constexpr Large all = node(R) - 1;
int first(Large m) {
    return uint64_t(m) ? countr_zero(uint64_t(m)) : 64 + countr_zero(uint64_t(m >> 64));
}
int weight(Large x) { return popcount(uint64_t(x)) + popcount(uint64_t(x >> 64)); }
Bits a[N], sig[R]; // Includes chart loops in a for demand evaluation
int nt;
long long complete, expansions, primary, joins;
struct Row {
    Bits once = 0, twice = 0;
    Large adj = 0, empty = 0, open = 0;
};
Row possible[R];
Large column[N + 1], selected;
int pivot;
vector<Large> rows[R];
vector<int> order;
Large earlier[R];

// Choose one row per neighbor of the pivot, checking adjacency in both
// directions and the exact common-neighbor count as each row is chosen.
bool combine(int k) {
    if (k == (int)order.size()) return true;
    int u = order[k];
    for (auto s : rows[u]) {
        ++joins;
        int j = 0;
        for (; j < k; ++j) {
            int v = order[j];
            int link = bool(s & node(v));
            if (link != bool(earlier[v] & node(u))) break;
            if (link + popcount(sig[u] & sig[v]) + weight(s & earlier[v]) != 1) break;
        }
        // The pivot itself is always an additional common neighbor.
        if (j == k) {
            earlier[u] = s;
            if (combine(k + 1)) return true;
        }
    }
    return false;
}
bool extend(Large);
// For the primary row, test every completion immediately. For a secondary
// row, store all completions with the known pivot omitted.
template <bool second>
bool subsets(int u, int left, Large cand, Large chosen, Bits once, Bits twice) {
    if (!once) {
        if (left) return false;
        if (!second) return extend(chosen);
        rows[u].push_back(chosen);
        return false;
    }
    if (left <= 0 || weight(cand) < left) return false;
    int count = 99;
    Large options = 0;
    for (Bits scan = once; scan; scan &= scan - 1) {
        int r = countr_zero(scan);
        Large incident = cand & column[r];
        int slack = weight(incident) - 1 - bool(twice & flag(r));
        if (slack < 0) return false;
        if (slack < count) count = slack, options = incident;
    }
    // Split on the least member of the unknown set covering this column.
    while (options) {
        int v = first(options);
        options ^= node(v);
        cand ^= node(v);
        Bits features = sig[v];
        Large p = cand & possible[v].adj;
        if (second && (selected & node(v))) {
            features |= flag(N);
            p &= ~selected | possible[v].empty;
        }
        assert(!(features & ~once));
        Bits close = features & ~twice;
        for (Bits z = close; z; z &= z - 1) p &= ~column[countr_zero(z)];
        if (subsets<second>(u, left - 1, p, chosen | node(v), once & ~close, twice & ~features))
            return true;
    }
    return false;
}
// Add the pivot to the chart. Its exterior neighbors are exactly s.
// Each u in s already uses one edge to the pivot. The new chart column
// requires 1 - |sig[u] intersection sig[pivot]| more common neighbors.
bool extend(Large s) {
    ++primary;
    selected = column[N] = s;
    order.clear();
    for (Large z = s; z; z &= z - 1) {
        int u = first(z);
        rows[u].clear();
        Bits known = sig[pivot];
        auto r = possible[u];
        if (known & ~r.once) return false;
        Large c = r.open & possible[pivot].adj & (~s | r.empty);
        Bits one = r.once & (~known | r.twice), two = r.twice & ~known;
        for (Bits q = known & ~r.twice; q; q &= q - 1) c &= ~column[countr_zero(q)];
        if (known & sig[u])
            c &= ~s;
        else
            one |= flag(N);
        subsets<true>(u, 13 - popcount(sig[u]), c, 0, one, two);
        if (rows[u].empty()) return false;
        order.push_back(u);
    }
    sort(order.begin(), order.end(), [](int x, int y) { return rows[x].size() < rows[y].size(); });
    return combine(0);
}
// For every exterior site, compute chart quotas of at least one (once)
// and exactly two (twice), then select one pivot by a search heuristic.
bool star() {
    // Different pivot and a different neighbor row enumeration.
    fill(column, column + N, 0);
    for (int i = 0; i < R; i++)
        for (Bits b = sig[i]; b; b &= b - 1) column[countr_zero(b)] |= node(i);
    int best = 200;
    for (int i = R - 1; i >= 0; i--) {
        Row r;
        Large few = 0, many = 0;
        for (Bits b = sig[i]; b; b &= b - 1) {
            Large c = column[countr_zero(b)];
            many |= few & c;
            few |= c;
        }
        r.empty = all & ~few;
        r.adj = all & ~(many | node(i));
        Large cand = r.adj;
        for (int k = 0; k < N; k++) {
            int h = 2 - popcount(a[k] & sig[i]);
            assert(h >= 0);
            if (h)
                r.once |= flag(k);
            else
                cand &= ~column[k];
            if (h == 2) r.twice |= flag(k);
        }
        r.open = cand;
        possible[i] = r;
        int v = weight(cand) - 5 * popcount(sig[i]);
        if (v < best) best = v, pivot = i;
    }
    auto w = possible[pivot];
    Large cand = w.adj;
    for (int i = 0; i < N; i++)
        if (!(w.once & flag(i))) cand &= ~column[i];
    return subsets<false>(pivot, 14 - popcount(sig[pivot]), cand, 0, w.once, w.twice);
}
constexpr int Q = N * N;
// Each trace uses one unit of every diagonal and pair that it contains.
// Copy labels distinguish the two possible occurrences of a two-site trace.
struct Trace {
    Bits s;
    vector<int> tag, conflict;
};
vector<Trace> lookup;
vector<int> dom[Q], stacked;
int quota[Q], available[Q];
bool removed[512];
void remove_choice(int i) {
    if (removed[i]) return;
    removed[i] = true;
    stacked.push_back(i);
    for (int j : lookup[i].tag) --available[j];
}
void undo(int start) {
    while ((int)stacked.size() > start) {
        int i = stacked.back();
        stacked.pop_back();
        removed[i] = false;
        for (int j : lookup[i].tag) ++available[j];
    }
}
// Choose a pair with minimum slack. Try each remaining trace as the
// first chosen one covering this pair and remove it for later siblings.
bool search(int depth) {
    ++expansions;
    if (depth == R) {
        for (int q : quota) assert(q == 0);
        ++complete;
        return star();
    }
    int p = -1, m = 100000;
    for (int u = 0; u < N; ++u)
        for (int v = 0; v < u; ++v) {
            int j = u * N + v;
            if (!quota[j]) continue;
            int x = available[j] - quota[j];
            if (x < 0) return false;
            if (x < m) {
                p = j;
                m = x;
            }
        }
    assert(p >= 0);
    int start = stacked.size();
    for (int i : dom[p]) {
        if (removed[i]) continue;
        remove_choice(i);
        int keep = stacked.size();
        auto &t = lookup[i];
        sig[depth] = t.s;
        for (int j : t.tag) {
            assert(quota[j]);
            if (!--quota[j])
                for (int k : dom[j]) remove_choice(k);
        }
        for (int k : t.conflict) remove_choice(k);
        if (search(depth + 1)) return true;
        for (int j : t.tag) ++quota[j];
        undo(keep);
        if (available[p] < quota[p]) break;
    }
    undo(start);
    return false;
}
int main() {
    int num = 0;
    while (cin >> a[0]) {
        for (int i = 1; i < N; i++) cin >> a[i];
        cin >> nt;
        assert(cin && nt > 0 && nt <= 512);
        for (int k = 0; k < N; ++k) {
            assert(a[k] < flag(N) && !(a[k] & flag(k)));
            for (int j = 0; j < k; ++j) assert(bool(a[k] & flag(j)) == bool(a[j] & flag(k)));
        }
        lookup.clear();
        for (int i = 0; i < nt; ++i) {
            Bits b;
            cin >> b;
            assert(cin && b < flag(N) && popcount(b) >= 2 && popcount(b) <= 5);
            lookup.push_back({b, {}, {}});
        }
        reverse(lookup.begin(), lookup.end());
        for (int x = 0; x < N; ++x)
            for (int y = 0; y <= x; ++y) {
                int j = x * N + y;
                quota[j] =
                    x == y ? 14 - popcount(a[x]) : 2 - popcount(a[x] & a[y]) - bool(a[x] & flag(y));
                assert(quota[j] >= 0);
                dom[j].clear();
                for (int i = 0; i < nt; i++)
                    if ((lookup[i].s & flag(x)) && (lookup[i].s & flag(y))) {
                        assert(quota[j] > 0);
                        lookup[i].tag.push_back(j);
                        dom[j].push_back(i);
                    }
                available[j] = dom[j].size();
            }
        for (int i = 0; i < nt; i++)
            for (int j = 0; j < nt; j++)
                if (popcount(lookup[i].s & lookup[j].s) > 2) lookup[i].conflict.push_back(j);
        for (int i = 0; i < N; i++) a[i] |= flag(i);
        if (search(0)) {
            cerr << "unexcluded " << num << endl;
            return 2;
        }
        ++num;
        if (num % 20 == 0) cerr << "tested " << num << endl;
    }
    assert(cin.eof() && num == 339);
    cout << "charts " << num << " covers " << complete << " calls " << expansions << " pivot rows "
         << primary << " join trials " << joins << " survivors 0" << endl;
}
