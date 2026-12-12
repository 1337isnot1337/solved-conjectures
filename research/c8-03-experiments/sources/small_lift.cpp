// Standalone check for the seven-color construction in SMALL-LIFT.md.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>

using namespace std;
using Mask = uint32_t;
constexpr int n = 22, m = 21;
constexpr array<Mask, n> edge = {
    334400, 206996, 790858, 3277476, 3408674, 71768, 1197093,
    545802, 150548, 581657, 2204096, 2654499, 2138277, 1316354,
    2425792, 1449472, 1590307, 557386, 57365, 199300, 106584,
    23576
};
constexpr array<Mask, m> labels = {
    1590307, 155669, 2236581, 1197093, 581657, 2662689, 790858,
    3932450, 1840130, 206996, 71768, 106584, 545816, 565576,
    333896, 154640, 3539616, 2425792, 2204096, 461440, 1449472
};
constexpr Mask all = (Mask{1} << n) - 1;
Mask touches[n];
uint64_t nodes;

void require(bool ok) {
    if (!ok) throw runtime_error("failed construction check");
}

struct State {
    Mask forbidden[5]; // Vertices of H forbidden to take each color.
    Mask hit[5];       // Labels seeing each color.
};

bool extends(Mask left, State s, int used) {
    ++nodes;
    if (!left) return true;
    int v = -1, high = -1;
    for (Mask todo = left; todo; todo &= todo - 1) {
        int x = countr_zero(todo);
        int score = popcount(edge[x] & left);
        for (auto b : s.forbidden)
            if ((b >> x) & 1) score += n;
        if (score > high) {
            high = score;
            v = x;
        }
    }
    // Color zero is fixed on z. The other four colors are interchangeable.
    for (int c = 0; c <= min(4, used + 1); ++c) {
        if ((s.forbidden[c] >> v) & 1) continue;
        State t = s;
        t.forbidden[c] |= edge[v];
        t.hit[c] |= touches[v];
        if (t.hit[1] & t.hit[2] & t.hit[3] & t.hit[4]) continue;
        if (extends(left ^ (Mask{1} << v), t, max(used, c))) return true;
    }
    return false;
}

int main() {
    int sum = 0;
    for (int x = 0; x < n; ++x) {
        require(!(edge[x] & ~all) && !((edge[x] >> x) & 1));
        for (int y = 0; y < n; ++y) {
            require(((edge[x] >> y) & 1) == ((edge[y] >> x) & 1));
            if ((edge[x] >> y) & 1) require(!(edge[x] & edge[y]));
        }
        sum += popcount(edge[x]);
    }
    require(sum == 144);
    int edges = sum / 2 + m;
    for (int j = 0; j < m; ++j) {
        auto a = labels[j];
        require(!(a & ~all));
        edges += popcount(a);
        for (int v = 0; v < n; ++v) if ((a >> v) & 1) {
            require(!(a & edge[v]));
            touches[v] |= Mask{1} << j;
        }
    }
    int order = n + m + 1;
    require(order == 44 && edges == 231);
    int lifted = 3 * edges + order;
    require(lifted == 737 && lifted - (m + 1) * order == -231);
    require(!extends(all, {}, 0));
    cout << order << " vertices, " << edges << " edges, no five-coloring in "
         << nodes << " nodes\n";
    cout << 2 * order + 1 << " vertices, " << lifted << " edges after lifting\n";
}
