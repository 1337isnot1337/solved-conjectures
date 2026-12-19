// Repair lemma in TOURNAMENT.md. Compile with g++ -O3 -std=c++17.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

constexpr int M = 8; // up to seven initial vertices, plus a possible witness
using Row = array<int, M>;
using Triple = array<int, 3>;
using Limits = array<Triple, M>;
int bit(int i) { return 1 << i; }
int pop[1 << M];
enum Kind { Serious, Unit, Tight, Flag, Witness };
constexpr int slack[] = {-2, -1, 0, 1, 1}; // serious rows must move

struct Action {
    Row color{};
    Triple group{};
    int twice = -1, changes = 0;
};
struct Split {
    int vertex = -1, color = -1;
    bool present = false;
};
struct Run {
    int n = 0;
    Row kind{};
    Action original;
    vector<Action> singles, doubles;
    array<vector<Action>, 3> replies;
    uint64_t layouts = 0, tournaments = 0, second = 0, splits = 0, responses = 0;

    vector<Action> moves(int size, const Action &old, bool want_double) const {
        vector<Action> result;
        int total = 1;
        for (int x = 0; x < size; ++x)
            total *= 3;
        for (int code = 0; code < total; ++code) {
            Action a;
            Triple arrivals{};
            bool ok = true;
            int digits = code;
            for (int x = 0; x < size; ++x) {
                int c = digits % 3;
                digits /= 3;
                a.color[x] = c;
                a.group[c] |= bit(x);
                if (c != old.color[x]) {
                    ++a.changes;
                    ++arrivals[c];
                } else if (kind[x] == Serious || kind[x] == Witness)
                    ok = false;
            }
            for (int c = 0; c < 3; ++c) {
                if (arrivals[c] > 2) ok = false;
                if (arrivals[c] == 2) {
                    if (a.twice != -1) ok = false;
                    a.twice = c;
                }
            }
            if (ok && (a.twice != -1) == want_double) result.push_back(a);
        }
        stable_sort(result.begin(), result.end(),
                    [](const Action &a, const Action &b) { return a.changes < b.changes; });
        return result;
    }

    // For each final color, an upper limit on same-colored wins
    // inside the displayed set that suffices for the full tournament.
    Limits bounds(int size, const Action &old, const Row &out, Split s,
                  int safe = -1) const {
        Limits lim{};
        for (int x = 0; x < size; ++x) {
            int i = old.color[x], t = slack[kind[x]];
            lim[x][i] = pop[out[x] & old.group[i]] + t;
            for (int j = 0; j < 3; ++j)
                if (i != j) {
                    int h = 3 - i - j;
                    int wins_j = pop[out[x] & old.group[j]];
                    int wins_h = pop[out[x] & old.group[h]];
                    if (s.vertex == x && s.color == h && s.present) wins_h = max(wins_h, 1);
                    lim[x][j] = wins_j + wins_h - 1 - t;
                    if (kind[x] == Witness) lim[x][j] = max(lim[x][j], wins_j - (j != safe));
                }
        }
        return lim;
    }

    bool works(const Action &a, int size, const Row &out, const Limits &lim) const {
        for (int x = 0; x < size; ++x) {
            int j = a.color[x];
            if (pop[out[x] & a.group[j]] > lim[x][j]) return false;
        }
        return true;
    }

    Action with_witness(int j) const {
        Action old = original;
        old.group[j] |= bit(n);
        old.color[n] = j;
        return old;
    }

    // If a double assignment fails outside the displayed set, choose
    // one witness. Every reply starts with the original colors.
    bool all_responses(const Action &a, const Row &out, Split s) {
        int j = a.twice;
        int in = a.group[j] & ~original.group[j];
        int gone = original.group[j] & ~a.group[j];
        Action old = with_witness(j);
        for (int p = 0; p < bit(n); ++p) {
            if ((p & in) != in || (p & gone)) continue;
            Row ext = out;
            ext[n] = p;
            for (int x = 0; x < n; ++x)
                if (!(p & bit(x))) ext[x] |= bit(n);
            if (!s.present && s.vertex >= 0 && (ext[s.vertex] & old.group[s.color]))
                continue;
            for (int safe = 0; safe < 3; ++safe)
                if (safe != j) {
                    ++responses;
                    Limits lim = bounds(n + 1, old, ext, s, safe);
                    bool found = false;
                    for (const Action &r : replies[j])
                        if (works(r, n + 1, ext, lim)) {
                            found = true;
                            break;
                        }
                    if (!found) return false;
                }
        }
        return true;
    }

    bool repair(const Row &out, Split s = {}) {
        Limits lim = bounds(n, original, out, s);
        for (const Action &a : singles)
            if (works(a, n, out, lim)) return true;
        if (s.vertex == -1) ++second;
        for (const Action &a : doubles)
            if (works(a, n, out, lim) && all_responses(a, out, s)) return true;
        return false;
    }

    // Split on whether a tight vertex has a win of color h anywhere.
    // Success is required for both answers to the same question.
    bool check(const Row &out) {
        if (repair(out)) return true;
        ++splits;
        for (int x = 0; x < n; ++x)
            if (kind[x] == Tight)
                for (int h = 0; h < 3; ++h)
                    if (h != original.color[x] && !(out[x] & original.group[h]) &&
                        repair(out, {x, h, false}) && repair(out, {x, h, true}))
                        return true;
        return false;
    }

    bool orientations() {
        ++layouts;
        original.group.fill(0);
        for (int x = 0; x < n; ++x)
            original.group[original.color[x]] |= bit(x);
        singles = moves(n, original, false);
        doubles = moves(n, original, true);
        for (int j = 0; j < 3; ++j)
            replies[j] = moves(n + 1, with_witness(j), false);
        for (int z = 0; z < bit(n * (n - 1) / 2); ++z) {
            ++tournaments;
            int k = 0;
            Row out{};
            for (int x = 0; x < n; ++x)
                for (int y = x + 1; y < n; ++y) {
                    if (z & bit(k++))
                        out[x] |= bit(y);
                    else
                        out[y] |= bit(x);
                }
            if (!check(out)) return false;
        }
        return true;
    }

    bool enumerate(int x = 0) {
        if (x == n) {
            array<array<int, 4>, 3> counts{};
            for (int y = 0; y < n; ++y)
                ++counts[original.color[y]][kind[y]];
            // Remove only symmetries of the three original color names.
            if (counts[0] < counts[1] || counts[1] < counts[2]) return true;
            return orientations();
        }
        int start = x > 0 && kind[x] == kind[x - 1] ? original.color[x - 1] : 0;
        for (int c = start; c < 3; ++c) {
            original.color[x] = c;
            if (!enumerate(x + 1)) return false;
        }
        return true;
    }
};

int main() {
    for (int i = 1; i < bit(M); ++i)
        pop[i] = pop[i / 2] + i % 2;
    uint64_t rows = 0, layouts = 0, tournaments = 0, second = 0, splits = 0, responses = 0;
    cout << "B T F I   layouts tournaments second splits responses" << endl;
    for (int b = 1; 5 * b <= 18; ++b)
        for (int f = 0; f <= b; ++f)
            for (int t = 0; 5 * b + 3 * f + 2 * t <= 18; ++t)
                for (int i = 0; 5 * b + 3 * f + 2 * t + 2 * i <= 18; ++i) {
                    Run run;
                    if (b + t + i >= M) return 2;
                    for (int k = 0; k < f; ++k)
                        run.kind[run.n++] = Serious;
                    for (int k = f; k < b; ++k)
                        run.kind[run.n++] = Unit;
                    for (int k = 0; k < t; ++k)
                        run.kind[run.n++] = Tight;
                    for (int k = 0; k < i; ++k)
                        run.kind[run.n++] = Flag;
                    run.kind[run.n] = Witness;
                    if (!run.enumerate()) {
                        cerr << "Failed at " << b << " " << t << " " << f << " " << i
                             << endl;
                        return 1;
                    }
                    cout << b << " " << t << " " << f << " " << i << "   " << run.layouts
                         << " " << run.tournaments << " " << run.second << " " << run.splits
                         << " " << run.responses << endl;
                    ++rows;
                    layouts += run.layouts;
                    tournaments += run.tournaments;
                    second += run.second;
                    splits += run.splits;
                    responses += run.responses;
                    // Successful singles on just the bad and tight rows cover every flag
                    // count.
                    if (i == 0 && run.second == 0) break;
                }
    cout << "PASS " << rows << "   " << layouts << " " << tournaments << " " << second << " "
         << splits << " " << responses << endl;
}
