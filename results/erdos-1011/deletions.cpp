// Upper bounds for the seven-color deletion problem, see DELETIONS.md.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>

using namespace std;
using Set = uint32_t;
constexpr int n = 23;
constexpr Set all = (Set{1} << n) - 1;
Set edge[n];
int counts[n+1];
array<Set, 5> classes;

void require(bool ok) {
    if (!ok) throw runtime_error("invalid data or bound");
}

// Every independent subset occurs once, in increasing order of its vertices.
void list_sets(Set candidates, int size) {
    ++counts[size];
    while (candidates) {
        int x = countr_zero(candidates);
        candidates &= candidates - 1;
        list_sets(candidates & ~edge[x], size + 1);
    }
}

// Pick one vertex from each class, skipping neighbors of earlier choices.
bool transversal(int c, Set allowed) {
    if (c == 5) return true;
    for (Set choices = classes[c] & allowed; choices; choices &= choices - 1) {
        int v = countr_zero(choices);
        if (transversal(c + 1, allowed & ~edge[v])) return true;
    }
    return false;
}

int main(int argc, char **argv) {
    require(argc == 3);
    ifstream graphs(argv[1]), certificates(argv[2]);
    require(graphs.good() && certificates.good());
    string g;
    int row = 0, excluded = 0, support = 0, correction = 0;
    while (graphs >> g) {
        ++row;
        require(g.size() == 44 && g[0] == 63 + n);
        fill(edge, edge + n, 0);
        int edges = 0;
        for (int v = 0, b = 0; v < n; ++v) for (int u = 0; u < v; ++u, ++b) {
            if (((g[1 + b/6] - 63) >> (5 - b%6)) & 1) {
                edge[u] |= Set{1} << v;
                edge[v] |= Set{1} << u;
                ++edges;
            }
        }

        fill(counts, counts + n + 1, 0);
        list_sets(all, 0);
        int total = 0, bound = edges, need = n;
        for (int k = n; k >= 0; --k) {
            total += counts[k];
            int take = min(need, counts[k]);
            bound += k * take;
            need -= take;
        }
        if (total <= 6326 && bound <= 276) {
            support = max(support, total);
            correction = max(correction, bound);
            continue;
        }

        int id;
        require(bool(certificates >> id) && id == row);
        Set used = 0;
        for (auto &a : classes) {
            require(bool(certificates >> a) && a && !(used & a));
            used |= a;
            require(!(a & ~all));
            for (Set z = a; z; z &= z - 1) require(!(edge[countr_zero(z)] & a));
        }
        require(used == all && !transversal(0, all));
        ++excluded;
    }
    string extra;
    require(graphs.eof() && !(certificates >> extra) && certificates.eof());
    require(row == 315457 && excluded == 88);
    cout << row << " graphs, " << excluded << " exclusions, bounds "
         << support << " and " << correction << '\n';
}
