// Enumerate 23-vertex deletion types for the seven-color threshold.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using namespace std;
using Set = uint32_t;
constexpr int n = 23;
constexpr Set all = (Set{1} << n) - 1;
constexpr int words = 3;
using Mask = array<uint64_t, words>;

Set edge[n];
vector<Set> maximal;
Mask through[n];
int alpha, independent_count;

// Subsets are visited in increasing vertex order. Only maximal ones need
// testing, because a rainbow subset stays rainbow when enlarged.
void independent(Set chosen, Set options, Set extendible) {
    ++independent_count;
    if (!extendible) {
        int size = popcount(chosen);
        alpha = max(alpha, size);
        if (size >= 5) maximal.push_back(chosen);
    }
    while (options) {
        int v = countr_zero(options);
        Set bit = Set{1} << v;
        options ^= bit;
        independent(chosen | bit, options & ~edge[v], extendible & ~(edge[v] | bit));
    }
}

struct State {
    Set banned[5];
    Mask seen[5];
};

template<int colors>
bool colorable(Set left, const State &state = {}, int used = 0) {
    if (!left) return true;
    int best = -1, score = -1;
    Set available = 0;
    for (Set todo = left; todo; todo &= todo - 1) {
        int v = countr_zero(todo);
        Set choices = 0;
        for (int c = 0; c < colors; ++c)
            if (!(state.banned[c] & (Set{1} << v))) choices |= Set{1} << c;
        if (!choices) return false;
        int priority = 32 * (colors - popcount(choices)) + popcount(edge[v] & left);
        if (priority > score) {
            score = priority;
            best = v;
            available = choices;
        }
    }

    // Introduce colors in order of first use.
    available &= (Set{2} << used) - 1;
    while (available) {
        int c = countr_zero(available);
        available &= available - 1;
        State next = state;
        next.banned[c] |= edge[best];
        int count = max(used, c + 1);
        if constexpr (colors == 5) {
            for (int w = 0; w < words; ++w) {
                uint64_t fresh = through[best][w] & ~state.seen[c][w];
                next.seen[c][w] |= fresh;
                if (!fresh || count < 4) continue;
                // Every set hit by four colors forbids its last color on all
                // its remaining vertices. Only new four-color sets matter.
                for (int t = 0; t < 5; ++t) if (t != c) {
                    auto complete = fresh;
                    for (int j = 0; j < 5; ++j)
                        if (j != c && j != t) complete &= state.seen[j][w];
                    while (complete) {
                        next.banned[t] |= maximal[64 * w + countr_zero(complete)];
                        complete &= complete - 1;
                    }
                }
            }
        }
        if (colorable<colors>(left ^ (Set{1} << best), next, count)) return true;
    }
    return false;
}

int main() {
    string graph;
    int row = 0, survivors = 0, largest = 0, max_alpha = 0, max_edges = 0;
    int upper = 0;
    int types[n + 1]{};
    while (cin >> graph) {
        ++row;
        if (graph.size() != 44 || graph[0] != 63 + n) return 2;
        fill(edge, edge + n, 0);
        int edges = 0;
        for (int j = 0, bit = 0; j < n; ++j) for (int i = 0; i < j; ++i, ++bit) {
            if (((graph[1 + bit/6] - 63) >> (5 - bit%6)) & 1) {
                edge[i] |= Set{1} << j;
                edge[j] |= Set{1} << i;
                ++edges;
            }
        }
        alpha = independent_count = 0;
        maximal.clear();
        independent(0, all, all);
        if (maximal.size() > words * 64) return 3;
        fill(through, through + n, Mask{});
        for (size_t i = 0; i < maximal.size(); ++i)
            for (Set z = maximal[i]; z; z &= z - 1)
                through[countr_zero(z)][i/64] |= uint64_t{1} << (i%64);
        if (colorable<5>(all)) continue;

        ++survivors;
        int extras = 0;
        for (int v = 0; v < n; ++v)
            extras += !colorable<4>(all ^ (Set{1} << v));
        ++types[extras];
        largest = max(largest, independent_count);
        max_alpha = max(max_alpha, alpha);
        max_edges = max(max_edges, edges);
        upper = max(upper, edges + n * alpha);
        cout << row << ' ' << edges << ' ' << alpha << ' ' << independent_count
             << ' ' << extras << '\n';
    }
    cerr << row << " graphs, " << survivors << " survivors, max independent sets "
         << largest << ", max alpha " << max_alpha << ", max edges " << max_edges
         << ", max correction bound " << upper << '\n';
    for (int i = 0; i <= n; ++i)
        if (types[i]) cerr << i << " removable: " << types[i] << '\n';
}
