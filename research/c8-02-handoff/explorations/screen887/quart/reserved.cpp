// Sufficient two-color reservation test for quartic graphs, issue 887.
// Input is one graph6 record per line with no header, order 5 through 24.
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Mask = unsigned;
constexpr int capacity = 24;
int n;
Mask vertices, neighbors[capacity];

int count(Mask s) { return __builtin_popcount(s); }
int first(Mask s) { return __builtin_ctz(s); }  // s nonempty
Mask bit(int i) { return 1u << i; }

void read_graph(const std::string &line) {
    n = line.empty() ? 0 : line[0] - 63;
    if (n < 5 || n > capacity || int(line.size()) != 1 + (n*(n-1)/2 + 5)/6)
        throw std::runtime_error("expected a short graph6 record of order 5 through 24");
    vertices = bit(n) - 1;
    std::fill(neighbors, neighbors + n, 0);
    int k = 0;
    for (int j = 1; j < n; ++j) {
        for (int i = 0; i < j; ++i, ++k) {
            int x = line[1 + k/6] - 63;
            if (x < 0 || x > 63) throw std::runtime_error("bad graph6 character");
            if ((x >> (5 - k%6)) & 1) {
                neighbors[i] |= bit(j);
                neighbors[j] |= bit(i);
            }
        }
    }
    for (int i = 0; i < n; ++i)
        if (count(neighbors[i]) != 4) throw std::runtime_error("expected a quartic graph");
}

// Directly check properness and every neighborhood already filled.
bool valid(const int color[]) {
    for (int i = 0; i < n; ++i) {
        int freq[6] = {};
        for (Mask s = neighbors[i]; s; s &= s-1) {
            int c = color[first(s)];
            if (c && c == color[i]) return false;
            ++freq[c];
        }
        if (!freq[0] && std::find(freq+1, freq+6, 1) == freq+6) return false;
    }
    return true;
}

bool complete(Mask a, Mask b) {
    Mask h = vertices ^ (a | b);
    int color[capacity] = {};
    Mask pairs[capacity] = {};
    std::vector<Mask> tests;
    for (int i = 0; i < n; ++i) {
        Mask t = neighbors[i] & h;
        if (h & bit(i)) {
            pairs[i] |= t;
            continue;
        }
        color[i] = a & bit(i) ? 1 : 2;
        if (!t) return false;
        if (count(t) == 2) {
            int x = first(t), y = first(t & (t-1));
            pairs[x] |= bit(y);
            pairs[y] |= bit(x);
        }
        if (count(t) == 4 && std::find(tests.begin(), tests.end(), t) == tests.end())
            tests.push_back(t);
    }
    std::vector<int> order;
    while (h) {
        int chosen = -1;
        for (Mask s = h; s; s &= s-1) {
            int i = first(s);
            int degree = count(pairs[i] & h);
            for (Mask t : tests)
                if ((t & bit(i)) && (t & h) == t) ++degree;
            if (degree <= 2) {
                chosen = i;
                break;
            }
        }
        if (chosen < 0) return false;
        order.push_back(chosen);
        h ^= bit(chosen);
    }
    std::reverse(order.begin(), order.end());
    for (int i : order) {
        int c = 3;
        for (; c <= 5; ++c) {
            color[i] = c;
            if (valid(color)) break;
        }
        if (c > 5) throw std::logic_error("greedy step failed");
    }
    if (!valid(color)) throw std::logic_error("invalid final coloring");
    return true;
}

// Odd is the set of vertices with an odd number of neighbors in a or b,
// respectively. The symmetric differences are updated one vertex at a time.
bool choose_b(Mask a, Mask b, Mask available, Mask odd_b, Mask need) {
    Mask missed = need & ~b & ~odd_b;
    if (!missed && complete(a,b)) return true;
    Mask choices = available;
    if (missed) {
        int v = first(missed);
        choices &= bit(v) | neighbors[v];
    }
    for (; choices; choices &= choices-1) {
        int i = first(choices);
        available ^= bit(i);
        if (choose_b(a, b | bit(i), available & ~neighbors[i], odd_b ^ neighbors[i], need))
            return true;
    }
    return false;
}

bool choose_a(Mask a, Mask available, Mask odd_a) {
    Mask h = vertices ^ a;
    // A whole neighborhood in a cannot satisfy the test for either choice of its center.
    for (int i = 0; i < n; ++i)
        if (!(neighbors[i] & h)) return false;
    if (a && choose_b(a, 0, h, 0, h & ~odd_a)) return true;
    for (; available; available &= available-1) {
        int i = first(available);
        if (choose_a(a | bit(i), (available & (available-1)) & ~neighbors[i],
                     odd_a ^ neighbors[i])) return true;
    }
    return false;
}
}  // namespace

int main() {
    std::string line;
    long long total = 0, failures = 0;
    while (std::getline(std::cin, line)) {
        read_graph(line);
        ++total;
        if (!choose_a(0, vertices, 0)) {
            std::cout << line << '\n';
            ++failures;
        }
    }
    if (std::cin.bad() || !total) throw std::runtime_error("missing input");
    std::cerr << total << " graphs, " << failures << " missed by the criterion\n";
    return failures != 0;
}
