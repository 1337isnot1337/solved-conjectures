// Induced 2-regular subgraphs. See CUTWIDTH-SIX.md.
// C++20. No input, depth truncation, or external data.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <deque>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Word = std::vector<int>;
using Byte = std::uint8_t;
using Key = std::uint64_t;
constexpr int impossible = -100;
constexpr int slots = 122; // Number of even words at 5 single ports.
using Values = std::array<std::int8_t, slots>;
using Index = std::array<Byte, slots>;

void require(bool b) {
    if (!b) throw std::logic_error("failed certificate check");
}

struct Shape;
struct Term { Byte from, to; int shift; };
struct Rule {
    Shape* target;
    int count; // 1 vertex, or 2 for a peak
    std::vector<Term> terms;
};
struct Row {
    Values v;
    Index test, sorted;
    Key key;
    int n;
    bool live;
};
struct Shape {
    Word p;
    std::vector<Word> words;
    std::map<int,int> index;
    std::vector<Index> permutations;
    std::vector<Word> orbits;
    std::vector<Rule> rules;
    std::vector<Row*> family;
    std::vector<Key> keys;

    explicit Shape(Word a) : p(std::move(a)) {
        const int m = int(p.size());
        int limit = 1;
        for (int j = 0; j < m; ++j) limit *= 3;
        for (int code = 0; code < limit; ++code) {
            Word y(m);
            bool ok = true;
            int need = 0;
            for (int i = m-1, t = code; i >= 0; --i, t /= 3) {
                y[i] = t % 3;
                if (p[i] == 3 && y[i] == 1) ok = false;
                need += p[i] == 1 ? int(y[i] == 2) : y[i];
            }
            if (ok && need%2 == 0) {
                index[code] = int(words.size());
                words.push_back(y);
            }
        }
        require(words.size() <= slots);
        Word order(m);
        std::iota(order.begin(), order.end(), 0);
        do {
            bool valid = true;
            for (int i = 0; i < m; ++i) if (p[order[i]] != p[i]) valid = false;
            if (!valid) continue;
            Index perm{};
            for (int j = 0; j < size(); ++j) {
                int t = 0;
                for (int i : order) t = 3*t + words[j][i];
                perm[j] = Byte(index.at(t));
            }
            permutations.push_back(perm);
        } while (std::next_permutation(order.begin(), order.end()));
        Word seen(size());
        for (int i = 0; i < size(); ++i) if (!seen[i]) {
            Word orbit;
            for (const auto& perm : permutations) {
                int j = perm[i];
                if (!seen[j]) {
                    seen[j] = 1;
                    orbit.push_back(j);
                }
            }
            orbits.push_back(orbit);
        }
    }
    int size() const { return int(words.size()); }
    int cut() const { return std::accumulate(p.begin(), p.end(), 0); }
};

std::map<Word, Shape> shapes;
Shape& shape(const Word& p) { return shapes.try_emplace(p,p).first->second; }

// An ordinary step has old neighbors back[0]. A peak has back[0]={i},
// back[1]={j} plus an edge between the two new vertices.
void add_rule(Shape& a, const std::vector<Word>& back) {
    const int m = int(a.p.size()), k = int(back.size());
    Word residual = a.p;
    for (const auto& neighbors : back) {
        for (int i : neighbors) --residual[i];
        residual.push_back(3-int(neighbors.size())-(k-1));
    }
    Word order;
    for (int i = 0; i < m+k; ++i) {
        require(residual[i] >= 0);
        if (residual[i]) order.push_back(i);
    }
    std::stable_sort(order.begin(), order.end(), [&](int i,int j) {
        return residual[i] < residual[j];
    });
    Word q;
    for (int i : order) q.push_back(residual[i]);
    Shape& b = shape(q);
    Rule rule{&b,k,{}};
    for (int t = 0; t < a.size(); ++t) {
        const Word& y = a.words[t];
        for (int bits = 0; bits < (1<<k); ++bits) {
            Word z(m+k), hits(m), optional;
            bool ok = true;
            // "need" is the remaining number of selected neighbors.
            auto emit = [&](int i, bool selected, int need) {
                int d = residual[i];
                if (need < 0 || need > d) { ok = false; return; }
                if (!selected) {
                    if (d == 1) optional.push_back(i);
                } else if (d == 1) z[i] = 1+need;
                else {
                    if (d >= 2 && !need) ok = false;
                    z[i] = need;
                }
            };
            for (int j = 0; j < k; ++j) {
                bool x = (bits>>j)&1;
                int linked = (k == 2 && bits == 3);
                for (int i : back[j]) {
                    hits[i] += x;
                    if (x && y[i] != 0) ++linked;
                }
                emit(m+j,x,2*int(x)-linked);
            }
            for (int i = 0; i < m; ++i) {
                if (residual[i] == a.p[i]) z[i] = y[i];
                else if (a.p[i] == 1) {
                    // With a selected neighbor, old 1 is ambiguous.
                    // Its unselected possibility is covered by old 0.
                    if (hits[i] ? y[i] == 1 : y[i] == 2) ok = false;
                } else emit(i,y[i] != 0, y[i] ? y[i]-hits[i] : 0);
            }
            if (!ok) continue;
            for (int u = 0; u < (1<<int(optional.size())); ++u) {
                for (int i = 0; i < int(optional.size()); ++i)
                    z[optional[i]] = (u>>i)&1;
                int code = 0;
                for (int i : order) code = 3*code+z[i];
                int shift = 2*std::popcount(unsigned(bits))-k;
                rule.terms.push_back({Byte(t),Byte(b.index.at(code)),shift});
            }
        }
    }
    a.rules.push_back(std::move(rule));
}

void build_rules(Shape& a) {
    int m = int(a.p.size());
    for (int mask = 0; mask < (1<<m); ++mask) {
        int h = std::popcount(unsigned(mask));
        if (h > 3 || a.cut()+3-2*h > 5) continue;
        Word neighbors;
        for (int i = 0; i < m; ++i) if ((mask>>i)&1) neighbors.push_back(i);
        add_rule(a,{neighbors});
    }
    if (a.cut() == 5) {
        for (int i = 0; i < m; ++i)
            for (int j = i; j < m; ++j)
                if (i != j || a.p[i] >= 2) add_rule(a,{{i},{j}});
    }
}

Row transfer(const Row& r, const Rule& rule) {
    Row s{};
    s.v.fill(impossible);
    s.n = r.n + rule.count;
    require(s.n < 90); // Abort before a finite value could meet the sentinel.
    s.live = true;
    for (auto [i,j,shift] : rule.terms) if (r.v[i] != impossible) {
        int x = r.v[i]+shift;
        if (x > s.v[j]) s.v[j] = std::int8_t(x);
    }
    return s;
}

// Speed only. A positive comparison always checks every actual coordinate.
void prepare(const Shape& a, Row& r) {
    int n = 0;
    for (const auto& orbit : a.orbits) {
        const int start = n;
        for (int i : orbit) r.sorted[n++] = Byte(r.v[i]+100);
        std::sort(r.sorted.begin()+start,r.sorted.begin()+n);
    }
    // Eight monotone samples packed in bytes, all in [0,127].
    r.key = 0;
    for (int j = 0; j < 8; ++j) {
        int pos = (j*(n-1))/7;
        r.key |= Key(std::min<int>(127,r.sorted[pos])) << (8*j);
    }
    // Try large entries first in the coordinate comparisons.
    std::array<int,201> offset{};
    for (int i = 0; i < n; ++i) ++offset[100+r.v[i]];
    int total = 0;
    for (int j = 200; j >= 0; --j) {
        int old = offset[j];
        offset[j] = total;
        total += old;
    }
    for (int i = 0; i < n; ++i) r.test[offset[100+r.v[i]]++] = Byte(i);
}

bool below(const Shape& a, const Row& x, const Row& y) {
    int n = a.size();
    for (int i = 0; i < n; ++i) if (x.sorted[i] > y.sorted[i]) return false;
    for (const auto& p : a.permutations) {
        int i = 0;
        for (; i < n; ++i) {
            int u = x.test[i];
            if (x.v[u] > y.v[p[u]]) break;
        }
        if (i == n) {
            for (int j = 0; j < n; ++j) require(x.v[j] <= y.v[p[j]]);
            return true;
        }
    }
    return false;
}

bool covered(const Shape& a, const Row& r) {
    for (size_t j = 0; j < a.family.size(); ++j) {
        if ((r.key-a.keys[j]) & 0x8080808080808080ULL) continue;
        if (below(a,*a.family[j],r)) return true;
    }
    return false;
}

std::deque<Row> pool;
std::deque<std::pair<Shape*,Row*>> pending;

void insert(Shape& a, Row r) {
    prepare(a,r);
    if (covered(a,r)) return;
    size_t kept = 0;
    for (size_t j = 0; j < a.family.size(); ++j) {
        Row* f = a.family[j];
        if (!((a.keys[j]-r.key) & 0x8080808080808080ULL) && below(a,r,*f))
            f->live = false;
        else {
            a.family[kept] = f;
            a.keys[kept++] = f->key;
        }
    }
    pool.push_back(r);
    a.family.resize(kept);
    a.keys.resize(kept);
    a.family.push_back(&pool.back());
    a.keys.push_back(r.key);
    if (!a.p.empty()) pending.push_back({&a,&pool.back()});
}

// Emit the finite rule table for the separate local-state test.
void dump_rules(Shape& a) {
    if (!a.rules.empty()) return;
    build_rules(a);
    for (const Rule& rule : a.rules) {
        std::cout << "p";
        for (int d : a.p) std::cout << d;
        std::cout << " q";
        for (int d : rule.target->p) std::cout << d;
        std::cout << " " << rule.count;
        for (auto [i,j,shift] : rule.terms)
            std::cout << " " << int(i) << "," << int(j) << "," << shift;
        std::cout << "\n";
    }
    for (const Rule& rule : a.rules) dump_rules(*rule.target);
}

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "--rules") {
        dump_rules(shape({}));
        return 0;
    }
    require(argc == 1);
    Shape& empty = shape({});
    build_rules(empty);
    require(empty.rules.size() == 1);
    Row start{};
    start.live = true;
    pending.push_back({&empty,&start});
    int processed = 0, generated = 0, depth = 0;
    while (!pending.empty()) {
        auto [a,r] = pending.front();
        pending.pop_front();
        if (!r->live) continue;
        ++processed;
        if (a->rules.empty()) build_rules(*a);
        for (const auto& rule : a->rules) {
            ++generated;
            depth = std::max(depth,r->n+rule.count);
            insert(*rule.target,transfer(*r,rule));
        }
    }
    // Recheck the inductive invariant on the final families alone.
    int checked = 0, kept = 0;
    auto verify = [&](const Shape& a, const Row& r) {
        require(!a.rules.empty());
        for (const auto& rule : a.rules) {
            Row z = transfer(r,rule);
            prepare(*rule.target,z);
            require(covered(*rule.target,z));
            ++checked;
        }
    };
    verify(empty,start);
    for (const auto& [p,a] : shapes) {
        std::string name;
        for (int d : p) name += char('0'+d);
        if (name.empty()) name = "closed";
        std::cout << name << " " << a.family.size() << "\n";
        for (const Row* r : a.family) {
            ++kept;
            require(r->live);
            if (!p.empty()) verify(a,*r);
            if (a.cut() <= 2) {
                std::cout << "  n=" << r->n;
                for (int i = 0; i < a.size(); ++i) {
                    if (r->v[i] == impossible) std::cout << " -inf";
                    else std::cout << " " << int(r->v[i]);
                }
                std::cout << "\n";
            }
        }
    }
    require(empty.family.size() == 1 && empty.family[0]->v[0] == 0);
    const auto& one = shapes.at({1}).family;
    require(one.size() == 1 && one[0]->v[0] == -1 && one[0]->v[1] == 1);
    std::cout << "generated=" << generated << " processed=" << processed
              << " kept=" << kept << " max_n=" << depth
              << " verified=" << checked << "\n";
}
