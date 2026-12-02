#include <algorithm>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <vector>

using Bits = uint32_t;

struct Link {
    Bits directions, independent;
    std::vector<Bits> adj;

    Link(Bits directions, int dimension)
        : directions(directions), independent(directions), adj(dimension) {}

    bool find(Bits candidates, int needed, Bits& result) const {
        if (needed == 0) { result = 0; return true; }
        int size = std::popcount(candidates);
        if (size < needed) return false;
        int chosen = -1, degree = 0;
        for (Bits rest = candidates; rest; rest &= rest - 1) {
            int v = std::countr_zero(rest);
            int d = std::popcount(adj[v] & candidates);
            if (d > degree) { degree = d; chosen = v; }
        }
        if (!degree) {
            result = candidates;
            while (size-- > needed) result &= result - 1;
            return true;
        }
        Bits bit = Bits{1} << chosen;
        Bits without = candidates ^ bit;
        if (find(without & ~adj[chosen], needed - 1, result)) {
            result |= bit;
            return true;
        }
        return find(without, needed, result);
    }

    int toggle(int i, int j, bool add) {
        Bits a = Bits{1} << i, b = Bits{1} << j;
        int before = std::popcount(independent);
        adj[i] ^= b;
        adj[j] ^= a;
        Bits fresh;
        if (add && (independent & (a|b)) == (a|b)) {
            if (find(directions, before, fresh)) independent = fresh;
            else independent ^= a;
        } else if (!add && find(directions & ~(a|b|adj[i]|adj[j]), before-1, fresh)) {
            independent = fresh | a | b;
        }
        return before - std::popcount(independent);
    }
};

struct Fork { int partner, link, i, j; };
struct Edge { Bits root; int i; std::vector<Fork> forks; };

int main(int argc, char** argv) {
    int n = argc > 1 ? std::atoi(argv[1]) : 11;
    int iterations = argc > 2 ? std::atoi(argv[2]) : 400000;
    int seed = argc > 3 ? std::atoi(argv[3]) : 86;
    double fixed_density = argc > 4 ? std::atof(argv[4]) : -1;
    if (n < 3 || n > 19 || n % 2 == 0) return 2;
    int k = n/2;
    Bits mask = (Bits{1}<<n)-1;
    std::vector<Edge> edges;
    std::vector<Link> links;
    std::vector<int> edge_at((mask+1)*n,-1), link_at(mask+1,-1);
    for (Bits v=0; v <= mask; ++v) {
        int weight = std::popcount(v);
        if (weight == k) {
            for (Bits free = mask^v; free; free &= free-1) {
                int i = std::countr_zero(free);
                edge_at[v*n+i] = edges.size();
                edges.push_back({v,i,{}});
            }
        }
        if (weight == k-1 || weight == k+2) {
            link_at[v] = links.size();
            links.emplace_back(weight == k-1 ? mask^v : v,n);
        }
    }
    for (Edge& e : edges) {
        Bits i = Bits{1}<<e.i;
        for (Bits rest=mask^i; rest; rest&=rest-1) {
            int j = std::countr_zero(rest);
            Bits b = Bits{1}<<j;
            if (b & e.root) {
                Bits low = e.root ^ b;
                e.forks.push_back({edge_at[(low|i)*n+j], link_at[low],e.i,j});
            } else {
                Bits high = e.root | i | b;
                e.forks.push_back({edge_at[e.root*n+j],link_at[high],e.i,j});
            }
        }
    }
    int e_total = edges.size();
    std::vector<bool> active(e_total);
    std::vector<int> order(e_total);
    std::iota(order.begin(),order.end(),0);
    std::mt19937_64 random(seed);
    std::uniform_real_distribution<double> unit;
    int active_count=0, loss=0;
    auto flip = [&](int id) {
        bool add = !active[id];
        for (const Fork& f : edges[id].forks)
            if (active[f.partner]) loss += links[f.link].toggle(f.i,f.j,add);
        active[id] = add;
        active_count += add ? 1 : -1;
    };
    double factor = (k+1.0)/k;
    auto score = [&] { return active_count - factor*loss; };
    if (fixed_density >= 0) {
        std::shuffle(order.begin(),order.end(),random);
        for (int e : order) {
            if (active_count >= std::round(fixed_density*e_total)) break;
            flip(e);
        }
    }
    double best = score();
    int best_active=active_count,best_loss=loss;
    for (int iteration=0; iteration<iterations; ++iteration) {
        double previous = score();
        int i=random()%e_total, j=-1;
        if (fixed_density>=0) {
            do { j=random()%e_total; } while (active[i]==active[j]);
        }
        flip(i);
        if (j>=0) flip(j);
        double gain=score()-previous;
        double tau=0.04+0.9*std::pow(1.0-iteration/double(iterations),2.0);
        if (gain<0 && unit(random)>=std::exp(gain/tau)) {
            if (j>=0) flip(j);
            flip(i);
        } else if (score()>best) {
            best=score();
            best_active=active_count;
            best_loss=loss;
        }
    }
    int checked_loss=0;
    for (Link& l : links) {
        for (Bits rest=l.independent;rest;rest&=rest-1)
            if (l.adj[std::countr_zero(rest)] & l.independent) return 3;
        Bits fresh;
        if (l.find(l.directions, std::popcount(l.independent)+1, fresh)) return 4;
        checked_loss+=std::popcount(l.directions)-std::popcount(l.independent);
    }
    if (loss!=checked_loss) return 5;
    std::cout << "n=" << n << " t=" << best_active/double(e_total)
              << " loss=" << best_loss*factor/e_total
              << " total=" << 2+best/e_total << " matching=" << 2+1.0/(k+1)
              << " active=" << best_active << " omissions=" << best_loss << "\n";
}
