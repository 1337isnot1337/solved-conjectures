// Enumerate the even subgraphs of a connected simple cubic graph.
// Input uses one short-form graph6 line per graph. No input filter here
// tests girth, isomorphism classes or cyclic connectivity.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;

static void check(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

static Word bit(int i) { return Word{1} << i; }
static int first(Word s) { return std::countr_zero(s); }

struct Vector {
    Word edges = 0, low = 0, high = 0;
};

struct Cubic {
    int n, m;
    Word vertices;
    std::array<Word, 40> incident{}, adjacent{};
    std::array<Word, 60> ends{}, compatible{};
    std::vector<Vector> basis;

    explicit Cubic(const std::string &g) {
        n = g.at(0) - 63;
        check(4 <= n && n <= 40 && n % 2 == 0, "unsupported order");
        vertices = bit(n) - 1;
        const int entries = n * (n - 1) / 2;
        check(g.size() == 1 + static_cast<size_t>((entries + 5) / 6), "invalid length");
        for (auto c : g) check(c >= 63 && c <= 126, "invalid graph6 character");
        if (entries % 6) check(((g.back() - 63) & ((1 << (6 - entries % 6)) - 1)) == 0, "padding");
        m = 0;
        int index = 0;
        for (int j = 1; j < n; ++j) for (int i = 0; i < j; ++i, ++index) {
            if (!((g[1 + index / 6] - 63) & (32 >> (index % 6)))) continue;
            check(m < 3 * n / 2, "too many edges");
            incident[i] |= bit(m);
            incident[j] |= bit(m);
            adjacent[i] |= bit(j);
            adjacent[j] |= bit(i);
            ends[m++] = bit(i) | bit(j);
        }
        for (int i = 0; i < n; ++i) check(std::popcount(incident[i]) == 3, "not cubic");
        for (int e = 0; e < m; ++e) {
            for (int f = 0; f < m; ++f) if (!(ends[e] & ends[f])) compatible[e] |= bit(f);
        }
        make_basis();
    }

    void make_basis() {
        std::array<Word, 40> route{};
        Word seen = 1, pending = 1, tree = 0;
        while (pending) {
            int v = first(pending);
            pending &= pending - 1;
            for (Word q = incident[v]; q; q &= q - 1) {
                const int e = first(q), w = first(ends[e] ^ bit(v));
                if (seen & bit(w)) continue;
                tree |= bit(e);
                seen |= bit(w);
                pending |= bit(w);
                route[w] = route[v] | bit(e);
            }
        }
        check(seen == vertices, "not connected");
        for (int e = 0; e < m; ++e) if (!(tree & bit(e))) {
            int a = first(ends[e]), b = first(ends[e] ^ bit(a));
            Vector x;
            x.edges = route[a] ^ route[b] ^ bit(e);
            // At an even vertex of a cubic graph the first two incidences
            // determine the third. It is isolated iff both bits are zero.
            for (int v = 0; v < n; ++v) {
                Word t = incident[v];
                if (x.edges & bit(first(t))) x.low |= bit(v);
                if (x.edges & bit(first(t & (t - 1)))) x.high |= bit(v);
            }
            basis.push_back(x);
        }
        check(static_cast<int>(basis.size()) == 1 + n / 2, "cycle rank");
    }

    bool independent(Word omitted) const {
        while (omitted) {
            int v = first(omitted);
            omitted &= omitted - 1;
            if (omitted & adjacent[v]) return false;
        }
        return true;
    }

    bool single_cycle(Word edges, Word support) const {
        // Walk in the degree-two subgraph until the first circuit closes.
        int start = first(support), v = start;
        Word previous = 0;
        do {
            if (!(support & bit(v))) return false;
            support ^= bit(v);
            Word out = incident[v] & edges & ~previous;
            check(out != 0, "invalid even subgraph");
            int e = first(out);
            previous = bit(e);
            v = first(ends[e] ^ bit(v));
        } while (v != start);
        return support == 0;
    }

    template<class Visit> void enumerate(bool stop_early, Visit visit) const {
        Vector current;
        Word wanted = vertices;
        for (Word i = 1; i < bit(basis.size()); ++i) {
            // Binary reflected Gray code changes coordinate ctz(i) at step i.
            const Vector &x = basis[first(i)];
            current.edges ^= x.edges;
            current.low ^= x.low;
            current.high ^= x.high;
            Word support = current.low | current.high;
            Word omitted = vertices ^ support;
            if (stop_early && !(omitted & wanted)) continue;
            if (!independent(omitted) || !single_cycle(current.edges, support)) continue;
            visit(current.edges, support);
            wanted &= support;
            if (!wanted && stop_early) break;
        }
    }

    Word required_vertices() const {
        Word result = vertices;
        enumerate(true, [&](Word, Word support) { result &= support; });
        return result;
    }

    // Return the number of three-edge matchings absent from every
    // dominating cycle, with the first one in witness if there is any.
    long long missing_triples(Word &witness, long long &tested) const {
        std::array<std::array<Word,60>,60> third{};
        enumerate(false, [&](Word edges, Word) {
            for (Word a = edges; a; a &= a - 1) {
                int e = first(a);
                for (Word b = a & compatible[e]; b; b &= b - 1)
                    third[e][first(b)] |= edges;
            }
        });
        long long count = 0;
        for (int e = 0; e < m; ++e) {
            for (Word q = compatible[e] & ~(bit(e + 1) - 1); q; q &= q - 1) {
                int f = first(q);
                Word choices = compatible[e] & compatible[f] & ~(bit(f + 1) - 1);
                Word missing = choices & ~third[e][f];
                tested += std::popcount(choices);
                count += std::popcount(missing);
                if (!witness && missing) witness = bit(e) | bit(f) | bit(first(missing));
            }
        }
        return count;
    }
};

int main(int argc, char **argv) try {
    check(argc == 2, "use roots or triples");
    const std::string mode = argv[1];
    check(mode == "roots" || mode == "triples", "use roots or triples");
    std::string g;
    long long graphs = 0, bad = 0, missing = 0, tested = 0;
    while (std::cin >> g) {
        Cubic h(g);
        Word witness = 0;
        if (mode == "roots") {
            witness = h.required_vertices();
            tested += h.n;
            missing += std::popcount(witness);
        } else {
            missing += h.missing_triples(witness, tested);
        }
        if (witness && ++bad <= 20) {
            std::cout << "exception " << g << " mask " << std::hex << witness << std::dec << '\n';
        }
        if (++graphs % 10000 == 0) std::cerr << "checked " << graphs << '\n';
    }
    check(graphs > 0 && std::cin.eof(), "input error");
    std::cout << graphs << " graphs, " << tested << " " << mode << ", "
              << missing << " missing witnesses in " << bad << " graphs\n";
    return 0;
} catch (const std::exception &e) {
    std::cerr << "error: " << e.what() << '\n';
    return 2;
}
