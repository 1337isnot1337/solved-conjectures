// C++17. Read the integer table on standard input.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>

using namespace std;
using Integer = boost::multiprecision::cpp_int;
using Graph = array<array<int, 6>, 6>;
using Weights = array<array<Integer, 6>, 5>;

#define require(c) validate((c), __LINE__)
void validate(bool valid, int line) {
    if (!valid) throw runtime_error("certificate failed at line " + to_string(line));
}

bool allowed(int a, int b, int c) {
    if (a == b || a == c || b == c) return true;
    array<int, 3> s{a, b, c};
    sort(s.begin(), s.end());
    switch (100 * s[0] + 10 * s[1] + s[2]) {
        case 12: case 13: case 14: case 23: case 25: case 45:
        case 124: case 125: case 135: case 234: return true;
        default: return false;
    }
}

struct Relabel {
    array<int, 5> vertex;
    array<int, 6> hue;
};
vector<Relabel> group;
vector<Weights> table;
vector<Graph> roots;
vector<int> orbit_size;
vector<int> lookup(60466176, -1);  // 6^10

void make_group() {
    array<int, 5> p{0, 1, 2, 3, 4};
    do {
        array<int, 3> h{0, 1, 2};
        do {
            Relabel t{p, {h[0], h[1], h[2], h[0]+3, h[1]+3, h[2]+3}};
            for (int a : t.hue) for (int b : t.hue) for (int c : t.hue)
                require(allowed(a,b,c) == allowed(t.hue[a],t.hue[b],t.hue[c]));
            group.push_back(t);
        } while (next_permutation(h.begin(), h.end()));
    } while (next_permutation(p.begin(), p.end()));
}

// A lookup index specifies a table row and a map from the given root to that row.
const Integer& weight(int index, int i, int c) {
    const auto& t = group[index % group.size()];
    return table[index / group.size()][t.vertex[i]][t.hue[c]];
}

void read_table() {
    string word;
    while (cin >> word) {
        require(word.size() == 10);
        Graph a{};
        int pos = 0;
        for (int j = 1; j < 5; ++j) for (int i = 0; i < j; ++i) {
            int c = word[pos++] - '0';
            require(0 <= c && c < 6);
            a[j][i] = a[i][j] = c;
            for (int k = 0; k < i; ++k) require(allowed(c, a[k][i], a[k][j]));
        }
        int row = table.size();
        require(row < 6222);
        roots.push_back(a);
        table.emplace_back();
        for (auto& line : table.back()) {
            Integer sum = 0;
            for (auto& v : line) {
                require(bool(cin >> v));
                sum += v;
            }
            require(sum == 0);
        }
        int size = 0;
        for (int k = 0; k < int(group.size()); ++k) {
            const auto& t = group[k];
            array<int, 6> inv{};
            for (int c : t.hue) inv[t.hue[c]] = c;
            int code = 0;
            for (int j = 1; j < 5; ++j) for (int i = 0; i < j; ++i)
                code = 6 * code + inv[a[t.vertex[i]][t.vertex[j]]];
            int idx = row * int(group.size()) + k;
            int& old = lookup[code];
            if (old < 0) {
                old = idx;
                ++size;
            } else {
                require(old / int(group.size()) == row);
                for (int i = 0; i < 5; ++i) for (int c = 0; c < 6; ++c)
                    require(weight(old, i, c) == weight(idx, i, c));
            }
        }
        orbit_size.push_back(size);
    }
    require(cin.eof() && table.size() == 6222);
}

int index_of(const Graph& a, const array<int, 5>& p) {
    int code = 0;
    for (int j = 1; j < 5; ++j) for (int i = 0; i < j; ++i)
        code = 6 * code + a[p[i]][p[j]];
    require(lookup[code] >= 0);
    return lookup[code];
}

// Directly cover all labeled five-vertex roots, pruning only forbidden triangles.
int check_roots(Graph& a, int i, int j) {
    if (j >= 5) {
        require(j == 5);
        index_of(a, {0, 1, 2, 3, 4});
        return 1;
    }
    int count = 0;
    for (int c = 0; c < 6; ++c) {
        bool ok = true;
        for (int k = 0; k < i; ++k) ok &= allowed(a[k][i], a[k][j], c);
        if (!ok) continue;
        a[i][j] = a[j][i] = c;
        count += i+1 == j ? check_roots(a, 0, j+1) : check_roots(a, i+1, j);
    }
    return count;
}

Integer score(const Graph& a) {
    Integer total = 0;
    for (int v = 0; v < 6; ++v) {
        array<int, 5> p{};
        int j = 0;
        for (int u = 0; u < 6; ++u) if (u != v) p[j++] = u;
        int idx = index_of(a, p);
        for (int i = 0; i < 5; ++i) total += weight(idx, i, a[p[i]][v]);
    }
    return total;
}

int tested = 0, zero = 0;
int64_t labeled = 0, labeled_zero = 0;
Integer least = 0, largest = 0;

void check_stars(Graph& a, int i, int multiplicity) {
    if (i >= 5) {
        require(i == 5);
        Integer s = score(a);
        require(s >= 0);
        ++tested;
        labeled += multiplicity;
        if (s == 0) {
            ++zero;
            labeled_zero += multiplicity;
        } else if (least == 0 || s < least) least = s;
        if (s > largest) largest = s;
        return;
    }
    for (int c = 0; c < 6; ++c) {
        bool ok = true;
        for (int k = 0; k < i; ++k) ok &= allowed(a[k][i], a[k][5], c);
        if (!ok) continue;
        a[i][5] = a[5][i] = c;
        check_stars(a, i+1, multiplicity);
    }
}

int main() {
    make_group();
    read_table();
    Graph a{};
    int count = check_roots(a, 0, 1);
    require(count == 3329856);
    cout << "roots " << count << ", representatives " << roots.size() << endl;
    for (size_t k = 0; k < roots.size(); ++k) check_stars(roots[k], 0, orbit_size[k]);
    require(tested == 3901025);
    Integer mono = score(Graph{});
    require(mono > 0);
    cout << "extensions " << tested << ", zero " << zero << endl
         << "labeled " << labeled << ", zero " << labeled_zero << endl
         << "least positive " << least << ", maximum " << largest << endl
         << "all color 0 " << mono << endl;
}

