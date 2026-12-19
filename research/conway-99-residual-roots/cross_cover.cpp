// Enumerate bijections between two lists of singleton and nonmate pairs.
// Use the driver edge_rank.py. No solver, symmetry cuts or search limit.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>

using std::array;
using std::vector;
using Pair = array<int, 2>;
using Labels = array<int, 12>;

static vector<Pair> pairs(const Labels& mate) {
    vector<Pair> result;
    for (int i = 0; i < 12; ++i)
        for (int j = i; j < 12; ++j)
            if (mate[i] != j) result.push_back({i, j}); // i == j is a singleton
    assert(result.size() == 72);
    return result;
}

struct Choice {
    int length;
    int rows[6];
};

struct Cover {
    // Rows 0..71 use every X label once, 72..143 use every Y label once,
    // and 144..287 demand the cross incidences with multiplicities 0, 1 or 2.
    array<vector<int>, 288> members;
    array<int, 288> need, left;
    vector<Choice> choices;
    vector<int> state, trail;
    long long nodes = 0, solutions = 0;

    Cover(int p, const Labels& x, const Labels& y, const Labels& m, const Labels& n) {
        const auto px = pairs(m), py = pairs(n);
        need.fill(1);
        for (int i = 0; i < 12; ++i)
            for (int j = 0; j < 12; ++j)
                need[144 + 12*i + j] = 2 - (i == j) - (m[i] == j) - (n[i] == j);
        for (int i = 0; i < 72; ++i) {
            auto [a,b] = px[i];
            for (int j = 0; j < 72; ++j) {
                auto [c,d] = py[j];
                if ((a == b) != (c == d)) continue;
                if ((x[a] + y[c] + (a == b ? 0 : x[b] + y[d])) % p) continue;
                Choice opt{a == b ? 3 : 6, {i, 72+j, 144+12*a+c, 144+12*a+d,
                                             144+12*b+c, 144+12*b+d}};
                for (int k = 0; k < opt.length; ++k)
                    members[opt.rows[k]].push_back(choices.size());
                choices.push_back(opt);
            }
        }
        state.resize(choices.size());
        for (int i = 0; i < 288; ++i) left[i] = members[i].size();
    }

    // State +1 chooses the item, -1 forbids it. Changes stay on the trail
    // even on failure, and the caller restores all counts in reverse order.
    bool assign(int item, int sign) {
        if (state[item]) return state[item] == sign;
        state[item] = sign;
        trail.push_back(item);
        auto& opt = choices[item];
        for (int k = 0; k < opt.length; ++k) {
            int r = opt.rows[k];
            --left[r];
            if (sign == 1) --need[r];
        }
        for (int k = 0; k < opt.length; ++k) {
            int r = opt.rows[k];
            if (need[r] < 0 || left[r] < need[r]) return false;
            if (left[r] && (!need[r] || left[r] == need[r])) {
                int forced = need[r] ? 1 : -1;
                for (int next : members[r])
                    if (!state[next] && !assign(next, forced)) return false;
            }
        }
        return true;
    }

    void restore(size_t size) {
        while (trail.size() > size) {
            int item = trail.back();
            trail.pop_back();
            auto& opt = choices[item];
            for (int k = 0; k < opt.length; ++k) {
                int r = opt.rows[k];
                ++left[r];
                if (state[item] == 1) ++need[r];
            }
            state[item] = 0;
        }
    }

    void search() {
        ++nodes;
        int best = 1000000, row = -1;
        for (int i = 0; i < 288; ++i) if (need[i]) {
            if (left[i] < need[i]) return;
            int n = left[i];
            int cost = need[i] == 1 ? n : n*(n-1)/2;
            if (cost < best) {
                row = i;
                best = cost;
                if (cost == 2) break;
            }
        }
        if (row < 0) {
            ++solutions;
            array<int, 72> match;
            match.fill(-1);
            for (size_t k = 0; k < state.size(); ++k) if (state[k] == 1) {
                auto& r = choices[k].rows;
                assert(match[r[0]] < 0);
                match[r[0]] = r[1] - 72;
            }
            for (int x : match) std::cout << x << ' ';
            std::cout << '\n';
            return;
        }
        // Partition by the first available member taken. Propagating an
        // exclusion can itself finish this row and leave other rows open.
        auto before = trail.size();
        for (int item : members[row]) if (!state[item]) {
            auto branch = trail.size();
            if (assign(item, 1)) search();
            restore(branch);
            if (!assign(item, -1)) break;
            if (!need[row]) {
                search();
                break;
            }
        }
        restore(before);
    }

    void run() {
        for (int r = 0; r < 288; ++r) if (!need[r])
            for (int item : members[r]) if (!assign(item, -1)) return;
        search();
    }
};

int main() {
    int p;
    Labels x, y, m, n;
    std::cin >> p;
    for (auto data : {&x, &y, &m, &n})
        for (int& value : *data) std::cin >> value;
    if (!std::cin) return 1;
    Cover cover(p, x, y, m, n);
    cover.run();
    std::cerr << cover.nodes << " nodes, " << cover.solutions << " designs\n";
}
