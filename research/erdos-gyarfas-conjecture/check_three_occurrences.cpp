// Finite checks for VARIABLE-EXPANSION-ARMS.md. C++17, one thread.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

namespace {
using namespace std;
constexpr int limit = 16;
using Counts = array<int, limit>;
struct Word {
    int m;
    int n;
    array<int, 3 * limit> w{};
    Counts omit{}, freq{};

    explicit Word(int size) : m(size), n(3 * size) {}
    explicit Word(const string& letters) : Word(letters.size() / 3) {
        int k = 0;
        array<int, 26> name{};
        for (int i = 0; i < n; ++i) {
            int& label = name.at(letters.at(i) - 'A');
            if (!label) label = ++k;
            w[i] = label - 1;
            ++freq.at(w[i]);
        }
        assert(k == m && n == int(letters.size()));
        for (int i = 0; i < m; ++i) assert(freq[i] == 3);
    }

    // A proper full interval has 3s positions using s distinct letters.
    // If it wraps, its complement is another such interval.
    bool full_interval() const {
        for (int i = 0; i < n; ++i) {
            Counts seen{};
            int distinct = 0;
            for (int j = i; j < n; ++j) {
                if (!seen[w[j]]++) ++distinct;
                if (distinct < m && j - i + 1 == 3 * distinct) return true;
            }
        }
        return false;
    }

    // Phase 1 pairs the last live site with the first. The first m-1
    // pairs must give a tree. The final pair then closes a single cycle.
    bool connected(int phase) const {
        if (m == 1) return true;
        Counts parent, occurrence{};
        iota(parent.begin(), parent.begin() + m, 0);
        int previous = -1, left = m - 1;
        for (int i = 0; i < n; ++i) {
            int v = w[i];
            if (occurrence[v]++ == omit[v]) continue;
            if (phase) { phase = 0; continue; }
            while (parent[v] != v) v = parent[v];
            if (previous < 0) {
                previous = v;
            } else {
                if (previous == v) return false;
                parent[previous] = v;
                previous = -1;
                if (--left == 0) return true;
            }
        }
        return false;
    }

    bool cycle(int i = 0) {
        if (i == m) return connected(0) || connected(1);
        for (int j : {1, 2, 0}) {
            omit[i] = j;
            if (cycle(i + 1)) return true;
        }
        return false;
    }

    // Check connectivity directly for every pair of removed vertices.
    void check_connectivity() const {
        vector<vector<int>> g(n + m);
        for (int i = 0; i < n; ++i) {
            for (int j : {(i + 1) % n, n + w[i]}) {
                g[i].push_back(j);
                g[j].push_back(i);
            }
        }
        for (int i = 0; i < n + m; ++i) for (int j = 0; j < i; ++j) {
            vector<bool> seen(n + m);
            seen[i] = seen[j] = true;
            vector<int> q{int(find(seen.begin(), seen.end(), false) - seen.begin())};
            seen[q[0]] = true;
            for (size_t k = 0; k < q.size(); ++k) for (int u : g[q[k]]) {
                if (seen[u]) continue;
                seen[u] = true;
                q.push_back(u);
            }
            assert(int(q.size()) == n + m - 2);
        }
    }

    // Lexicographically least representative after relabelling in
    // order of first appearance at each start in each direction.
    bool canonical() const {
        for (int j = 0; j < n; ++j) for (int d : {1, -1}) {
            if (!w[1] && w[j] != w[(j + d + n) % n]) continue;
            Counts name{};
            int k = 0;
            for (int i = 0; i < n; ++i) {
                int& a = name[w[(j + d * i + n) % n]];
                if (!a) a = ++k;
                if (a - 1 < w[i]) return false;
                if (a - 1 > w[i]) break;
            }
        }
        return true;
    }

    int words[2]{}, failures[2]{};
    void enumerate(int i = 0, int used = 0) {
        if (i == n) {
            if (!canonical()) return;
            int reducible = full_interval();
            ++words[reducible];
            if (!cycle()) ++failures[reducible];
            return;
        }
        for (int v = 0; v < min(used + 1, m); ++v) if (freq[v] < 3) {
            // If any run of length 2 (or 3) exists, a least word
            // must begin with a run of length at least 2 (or 3).
            if (i >= 2 && w[1] && v == w[i - 1]) continue;
            if (i >= 3 && w[2] && v == w[i - 1] && v == w[i - 2]) continue;
            w[i] = v;
            ++freq[v];
            enumerate(i + 1, max(used, v + 1));
            --freq[v];
        }
    }
};
} // namespace

int main() {
    using namespace std;
    Word core("ABBCADDBACCD");
    array<int, 4> counts{};
    for (int code = 0; code < 81; ++code) {
        int d = code;
        for (int i = 0; i < 4; ++i) {
            core.omit[i] = d % 3;
            d /= 3;
        }
        Counts seen{};
        int first = 0;
        for (int i = 0; i < 4; ++i) {
            int v = core.w[i];
            if (seen[v]++ != core.omit[v]) ++first;
        }
        for (int phase : {0, 1}) if (core.connected(phase)) {
            int middle = phase ^ (first % 2);
            ++counts[2 * phase + middle];
        }
    }
    for (int x : counts) cout << x << ' ';
    cout << endl;
    assert((counts == array<int, 4>{30, 18, 18, 0}));

    string s = "ABBCEEZEADDBACCDFGGHJJZJFIIGFHHIKLLMOOZOKNNLKMMN";
    Word example(s);
    example.check_connectivity();
    assert(!example.full_interval());
    assert(!example.cycle());
    s.erase(remove(s.begin(), s.end(), 'E'), s.end());
    assert(Word(s).cycle());
    cout << "3-connected 16-centre example, maximum 15" << endl;

    cout << "m   irreducible   misses   reducible   misses" << endl;
    for (int m = 1; m <= 6; ++m) {
        Word w(m);
        w.enumerate();
        cout << m << ' ' << w.words[0] << ' ' << w.failures[0] << ' '
             << w.words[1] << ' ' << w.failures[1] << endl;
        assert(!w.failures[0]);
    }
}
