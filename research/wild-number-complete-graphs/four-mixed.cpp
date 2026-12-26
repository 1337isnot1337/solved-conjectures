// The remaining 5-internal, 6-crossing case of the two-team argument.
// The 1,800 layouts follow Krystian Boruszewski's two-team construction.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

namespace {
using Mask = std::bitset<1800>;
using Matching = std::array<int,16>;
using Edges = std::array<std::uint64_t,2>;
constexpr int red = 3 + (63<<4);
constexpr Matching F{10,2,1,4,3,11,12,13,14,15,0,5,6,7,8,9};
constexpr int key(int r, int q, int s) { return 256*r + 16*q + s; }
constexpr int internal = key(4,0,0), crossing = key(0,0,15);
Mask closed[65536], first;
void check(bool b) {
    if (!b) throw std::logic_error("four-mixed check failed");
}

void prepare() {
    int n = 0;
    for (int x = 0; x < 64; ++x) if ((x&1) && std::popcount(unsigned(x)) == 2) {
        int rest = 63 ^ x;
        for (int y = 0; y < 64; ++y) {
            if ((x&y) || !(y & (rest & -rest)) || std::popcount(unsigned(y)) != 2) continue;
            for (int i = 1; i < 64; i *= 2)
                for (int j = 1; j < 64; j *= 2)
                    for (int k = 1; k < 64; k *= 2) if (i != j && i != k && j != k) {
                        int blocks[] = {1,14,16*x + 1024*i,16*y + 1024*j,
                                        16*(rest^y) + 1024*k,1024*(63^i^j^k)};
                        for (int a : blocks) for (int b : blocks)
                            if (a < b) closed[a|b].set(n);
                        ++n;
                    }
        }
    }
    check(n == 1800);
}

Mask losses(const Matching& f) {
    int edges[8], n = 0;
    for (int i = 0; i < 16; ++i) if (i < f[i])
        edges[n++] = (1<<i) | (1<<f[i]);
    check(n == 8);
    Mask lost;
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < i; ++j) {
            int pair = edges[i] | edges[j];
            if (pair & 1) lost |= closed[pair];
            else for (int k = 0; k < j; ++k)
                if (!(edges[k]&1)) lost |= closed[pair | edges[k]];
        }
    return lost;
}

Edges edges(const Matching& f) {
    Edges mask{};
    for (int i = 0; i < 16; ++i) if (f[i] < i) {
        int k = i*(i-1)/2 + f[i];
        mask[k/64] |= std::uint64_t(1) << (k%64);
    }
    return mask;
}
bool avoid(Edges a, Edges b) {
    return !((a[0]&b[0]) | (a[1]&b[1]));
}

// The five interchangeable F-edges (5,11),..., (9,15).
bool canonical(const Matching& g) {
    std::array<int,5> p{5,6,7,8,9};
    do {
        Matching relabel{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}, h{};
        for (int i = 0; i < 5; ++i) {
            relabel[5+i] = p[i];
            relabel[11+i] = p[i]+6;
        }
        for (int i = 0; i < 16; ++i) h[relabel[i]] = relabel[g[i]];
        if (h < g) return false;
    } while (std::next_permutation(p.begin(), p.end()));
    return true;
}

struct Option { Matching f; Edges e; Mask loss; };
std::vector<Matching> seconds, thirds;
std::map<int,std::vector<Option>> catalog;
int count = 0;
void record(const Matching& f) {
    ++count;
    int r = 0, q = 0, s = 0;
    for (int i = 0; i < 16; ++i) {
        bool a = red & (1<<i), b = red & (1<<f[i]);
        if (a && b && i < f[i]) ++r;
        if (i < 4 && f[i] < 4) q |= 1<<i;
        if (i < 4 && a != b) s |= 1<<i;
    }
    if (r == 0 && q == 10 && canonical(f)) seconds.push_back(f);
    if (r == 4 && q == 12) thirds.push_back(f);
    if (q == 0 || (r >= 1 && r <= 3 && (q == 3 || q == 5 || q == 9)))
        catalog[key(r,q,s)].push_back({f,edges(f),losses(f)&~first});
    if (r == 0 && (q == 5 || q == 9)) check(losses(f).none());
}
void enumerate(Matching& f, unsigned available) {
    if (!available) return record(f);
    int i = std::countr_zero(available);
    available ^= 1u<<i;
    for (unsigned choices = available; choices; choices &= choices-1) {
        int j = std::countr_zero(choices);
        if (F[i] == j) continue;
        f[i] = j;
        f[j] = i;
        enumerate(f, available ^ (1u<<j));
    }
}

// Each query lists the number of plain crossing colours and four mixed roles.
// Only seven queries need the optional weighted test.
using Query = std::array<int,5>;
constexpr Query special[] = {
    {3,key(1,0,6),key(1,3,12),key(3,0,1),key(3,9,11)},
    {3,key(1,0,6),key(1,3,12),key(3,0,3),key(3,9,9)},
    {3,key(1,0,7),key(2,0,4),key(2,3,8),key(3,9,11)},
    {3,key(1,0,14),key(2,3,0),key(2,5,15),key(3,0,1)},
    {3,key(1,3,12),key(2,0,2),key(2,5,15),key(3,0,1)},
    {2,key(1,0,14),key(2,0,3),key(2,3,12),key(3,0,1)},
    {2,key(1,0,14),key(2,0,7),key(2,3,8),key(3,0,1)}
};
struct Candidate { const Option* opt; int fee; };
struct Weighted { Mask loss; int mate, price, base; };
using Group = std::vector<Weighted>;
struct Role {
    std::vector<Candidate> choices;
    Group pool;
    int limit[5]{}, vertex[5]{};

    void prepare(const std::vector<Option>& options, Edges g, Mask blocked) {
        choices.clear();
        for (auto& v : options) if (avoid(v.e,g))
            choices.push_back({&v,int((v.loss & ~blocked).count())});
        std::sort(choices.begin(),choices.end(),[](Candidate a,Candidate b){
            return a.fee > b.fee;
        });
    }

    // For a repeated role, group by partner of a single vertex. The actual
    // matchings use different partners, hence the sum of the top k bounds.
    void prices(Edges h, const Mask& open, bool repeated) {
        pool.clear();
        int cell[16][16]{};
        limit[1] = 0;
        for (const auto& v : choices) {
            if (!repeated && v.fee <= limit[1]) break;
            if (!avoid(v.opt->e,h)) continue;
            int cost = int((v.opt->loss & open).count());
            limit[1] = std::max(limit[1],cost);
            if (repeated) for (int i = 0; i < 16; ++i) {
                int& x = cell[i][v.opt->f[i]];
                x = std::max(x,cost);
            }
        }
        if (!repeated) return;
        for (int k = 2; k <= 4; ++k) limit[k] = 10000;
        for (int i = 0; i < 16; ++i) {
            std::sort(cell[i],cell[i]+16,std::greater<int>());
            int v = cell[i][0];
            for (int k = 2; k <= 4; ++k) {
                v += cell[i][k-1];
                if (v < limit[k]) { limit[k] = v; vertex[k] = i; }
            }
        }
    }
    void init(int k, Edges h, const Mask& open, int unit) {
        if (k > 1) pool.clear();
        if (pool.empty()) {
            for (auto& v : choices) if (avoid(v.opt->e,h)) {
                Mask m = v.opt->loss & open;
                pool.push_back({m,v.opt->f[vertex[k]],0,int(m.count())});
            }
        }
        for (auto& x : pool) x.price = unit*x.base;
    }
};

std::map<int,Role> roles;
int rounds[7]{}, calls[7]{};
void weighted(int ix, Edges h, const Mask& open) {
    constexpr int unit = 16;
    Query q = special[ix];
    Group* groups[6]{};
    int copies[] = {4,q[0],1,1,1,1};
    for (int i = 0; i < 6; ++i) {
        int id = i == 0 ? internal : i == 1 ? crossing : q[i-1];
        Role& r = roles[id];
        r.init(copies[i],h,open,unit);
        groups[i] = &r.pool;
        for (int j = 0; j < i; ++j) check(groups[j] != groups[i]);
    }
    ++calls[ix];
    int total = unit*int(open.count());
    int weight[1800];
    std::fill(weight,weight+1800,unit);
    Mask positive = open;
    for (int j = 0; j <= 100; ++j) {
        int upper = 0;
        Mask single, twice;
        for (int k = 0; k < 6; ++k) {
            auto& v = *groups[k];
            Weighted* best[16]{};
            for (auto& x : v) {
                int t = copies[k] == 1 ? 0 : x.mate;
                if (!best[t] || best[t]->price < x.price) best[t] = &x;
            }
            for (int n = 0; n < copies[k]; ++n) {
                int t = -1;
                for (int b = 0; b < 16; ++b)
                    if (best[b] && (t < 0 || best[b]->price > best[t]->price)) t = b;
                check(t >= 0);
                upper += best[t]->price;
                twice |= single & best[t]->loss;
                single |= best[t]->loss;
                best[t] = nullptr;
            }
        }
        if (upper < total) {
            rounds[ix] = std::max(rounds[ix],j);
            return;
        }
        // Increase the weight of untouched layouts. Decrease at multiple
        // hits only while the weight stays nonnegative.
        Mask up = open & ~single, down = twice & positive;
        for (int t = 0; t < 1800; ++t) {
            if (up[t]) { ++weight[t]; positive.set(t); }
            else if (down[t] && --weight[t] == 0) positive.reset(t);
        }
        total += int(up.count()) - int(down.count());
        for (Group* v : groups) for (auto& x : *v)
            x.price += int((x.loss&up).count()) - int((x.loss&down).count());
    }
    throw std::logic_error("unresolved weighted bound");
}

void solve(const Matching& g) {
    Edges eg = edges(g);
    Mask blocked = first | losses(g);
    for (auto& [id,r] : roles) r.prepare(catalog.at(id),eg,blocked);
    for (auto& h : thirds) {
        Edges eh = edges(h);
        check(avoid(eg,eh));
        Mask open = ~(blocked | losses(h));
        for (auto& [id,r] : roles)
            r.prices(eh,open,id == internal || id == crossing);
        int cap = int(open.count()) - roles.at(internal).limit[4];
        for (int k = 2; k <= 4; ++k)
            std::cout << cap - roles.at(crossing).limit[k] << ' ';
        for (auto& [id,r] : roles)
            if (id != internal && id != crossing) std::cout << r.limit[1] << ' ';
        std::cout << '\n';
        for (int i = 0; i < 7; ++i) {
            auto& q = special[i];
            int left = cap - roles.at(crossing).limit[q[0]];
            for (int k = 1; k <= 4; ++k) left -= roles.at(q[k]).limit[1];
            if (left <= 0) weighted(i,eh,open);
        }
    }
}
} // namespace

int main() {
    prepare();
    first = losses(F);
    check(first.count() == 300);
    Matching f{};
    enumerate(f,65535);
    check(count == 1190672 && seconds.size() == 24 && thirds.size() == 1350);
    for (auto& [id,options] : catalog) {
        roles[id];
        if (id != internal && id != crossing) std::cout << id << ' ';
    }
    std::cout << '\n';
    int n = 0;
    for (auto& g : seconds) {
        solve(g);
        std::cerr << ++n << " / 24\n";
    }
    for (int i = 0; i < 7; ++i) {
        std::cout << "pass";
        for (int k : special[i]) std::cout << ' ' << k;
        std::cout << '\n';
        std::cerr << "weighted " << i+1 << " calls " << calls[i]
                  << " maximum rounds " << rounds[i] << '\n';
    }
}
