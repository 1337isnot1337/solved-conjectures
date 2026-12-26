#include <algorithm>
#include <array>
#include <cassert>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <unordered_map>
#include <vector>

#ifndef WEIGHT_COUNT
#define WEIGHT_COUNT 6
#endif
// Replaying five weights gives the same 8,616 chambers as the Python checker.
static_assert(WEIGHT_COUNT == 5 || WEIGHT_COUNT == 6);
constexpr int q = WEIGHT_COUNT;
constexpr int fib(int n) { return n < 2 ? n : fib(n-1)+fib(n-2); }
using Point = std::array<int64_t, q+1>;
using Mask = std::bitset<512>;
using Cell = std::vector<std::pair<Point, Mask>>;
std::vector<Point> planes;
std::unordered_map<Mask, bool> rank_cache;
std::array<int64_t, (1<<q)+1> histogram{};
std::array<int, (1<<q)+1> max_odd{};
int64_t visited = 0, above_fibonacci_parity = 0;
unsigned exception_chambers_seen = 0;
constexpr std::array<std::array<int64_t, 7>, 2> exception_samples = {{
    {18, 35, 73, 96, 143, 192, 402},
    {173, 201, 228, 264, 282, 301, 630},
}};
int best = 0, best_lift = 0;
Point best_sample{}, best_lift_sample{};
int best_lift_pattern = 0;

// A cell is represented by its exact rational vertices and the cuts through them.
// Sum homogeneous vertices to take a strictly positive convex combination.

int smallest = 0;
Point small_sample{};

int64_t dot(const Point& a, const Point& b) {
    int64_t total=0;
    for (int i=0; i<=q; ++i) total+=a[i]*b[i];
    return total;
}

bool rank_enough(const Mask& support) {
    if (support.count()<q-1) return false;
    auto old=rank_cache.find(support);
    if (old!=rank_cache.end()) return old->second;
    std::array<Point,q> basis{};
    std::array<int,q> pivots{};
    int rank=0;
    for (size_t i=0; i<planes.size(); ++i) {
        if (!support[i]) continue;
        auto row=planes[i];
        for (int b=0; b<rank; ++b) {
            int p=pivots[b];
            if (!row[p]) continue;
            auto value=row[p];
            auto coefficient=basis[b][p];
            int64_t divisor=0;
            for (int j=0; j<q; ++j) {
                row[j]=coefficient*row[j]-value*basis[b][j];
                divisor=std::gcd(divisor,row[j]);
            }
            if (divisor>1) for (int j=0; j<q; ++j) row[j]/=divisor;
        }
        for (int j=0; j<q; ++j) {
            if (!row[j]) continue;
            pivots[rank]=j;
            basis[rank++]=row;
            break;
        }
        if (rank==q-1) break;
    }
    bool answer=rank==q-1;
    rank_cache.emplace(support,answer);
    return answer;
}

void score(const Cell& cell) {
    Point sample{};
    for (const auto& entry: cell)
        for (int j=0; j<=q; ++j) sample[j]+=entry.first[j];
    const int64_t scale=sample[q];
    std::array<int64_t, 1<<q> h{};
    std::array<int, 1<<q> order{};
    for (int v=1; v<(1<<q); ++v)
        h[v]=h[v&(v-1)]+sample[__builtin_ctz((unsigned)v)];
    std::iota(order.begin(), order.end(), 0);
    std::sort(order.begin(),order.end(),[&](int a,int b){return h[a]%scale<h[b]%scale;});
    std::array<int,(1<<(2*q))> hits{};
    std::vector<int> keys;
    for (int i=0;i<(1<<q);++i) {
        int a=order[i], b=order[(i+1)%order.size()];
        assert(h[a]%scale!=h[b]%scale);
        int key=((a&~b)<<q)|(b&~a);
        if (!hits[key]++) keys.push_back(key);
    }
    uint64_t initial=0;
    std::array<uint64_t,q> toggles{};
    int count=0;
    for (int key:keys) {
        int a=key>>q,b=key&((1<<q)-1),un=a|b;
        if (hits[key]!=(1<<(q-__builtin_popcount((unsigned)un)))) continue;
        uint64_t bit=uint64_t{1}<<count++;
        int64_t diff=h[b]-h[a], d=diff/scale;
        if (diff<0 && diff%scale) --d;
        if (d%2) initial|=bit;
        for (int k=0;k<q;++k) if (un&(1<<k)) toggles[k]|=bit;
    }
    int odd=0, pattern=0;
    for (unsigned par=0;par<(1<<q);++par) {
        int changed = par ? __builtin_ctz(par) : 0;
        if (par) {initial ^= toggles[changed]; pattern ^= 1 << changed;}
        int bits = __builtin_popcountll(initial);
        if (count+bits>best_lift) {
            best_lift=count+bits;
            best_lift_sample=sample;
            best_lift_pattern=pattern;
        }
        odd=std::max(odd,bits);
    }
    assert(count <= fib(q+2));
    assert(2*count+odd <= fib(q+4));
    assert(3*count+2*odd <= fib(q+5));
    if (count>best) {best=count; best_sample=sample;}
    if (count+odd>fib(q+3)) {
        assert(q == 6 && count == 18 && odd == 17);
        unsigned chamber = 0;
        for (size_t i = 0; i < exception_samples.size(); ++i) {
            Point representative{};
            std::copy_n(exception_samples[i].begin(), q + 1, representative.begin());
            if (std::all_of(planes.begin(), planes.end(), [&](const Point& plane) {
                return (dot(plane, representative) > 0) == (dot(plane, sample) > 0);
            })) {
                chamber |= 1u << i;
            }
        }
        assert(chamber && !(chamber & (chamber - 1)));
        assert(!(exception_chambers_seen & chamber));
        exception_chambers_seen |= chamber;
        ++above_fibonacci_parity;
        std::cout<<"Parity exception at";
        for (auto value:sample) std::cout<<" "<<value;
        std::cout<<"\n";
    }
    ++histogram[count];
    max_odd[count]=std::max(max_odd[count],odd);
    if (std::accumulate(sample.begin(),sample.begin()+q,int64_t{0})<scale && count>smallest){
        smallest=count;
        small_sample=sample;
    }
    if (++visited%1000000==0) std::cerr<<"Chambers checked: "<<visited<<"\n";
}

void walk(Cell& cell, size_t j) {
    for (;j<planes.size();++j) {
        std::vector<std::pair<size_t,int64_t>> positive,negative;
        std::map<Point,Mask> zero;
        for (size_t i=0;i<cell.size();++i) {
            auto val=dot(planes[j],cell[i].first);
            if (val>0) positive.emplace_back(i,val);
            else if (val<0) negative.emplace_back(i,val);
            else {auto support=cell[i].second; support.set(j);zero.emplace(cell[i].first,support);}
        }
        if (positive.empty() || negative.empty()) continue;
        for (const auto& l:positive) for (const auto& r:negative) {
            auto common=cell[l.first].second & cell[r.first].second;
            if (!rank_enough(common)) continue;
            const auto& a=cell[l.first].first;
            const auto& b=cell[r.first].first;
            Point cross{};
            int64_t divisor=0;
            for (int k=0;k<=q;++k) {
                cross[k]=l.second*b[k]-r.second*a[k];
                divisor=std::gcd(divisor,cross[k]);
            }
            for (auto& v:cross) v/=divisor;
            common.set(j);
            zero[cross]|=common;
        }
        Cell left(zero.begin(),zero.end()),right=left;
        for (const auto& l:positive) left.push_back(cell[l.first]);
        for (const auto& r:negative) right.push_back(cell[r.first]);
        walk(left,j+1);
        walk(right,j+1);
        return;
    }
    score(cell);
}

int main() {
    Point first{}; first[0]=1; planes.push_back(first);
    for (int i=0;i<q-1;++i) {Point p{};p[i]=1;p[i+1]=-1;planes.push_back(p);}
    Point last{};last[q-1]=2;last[q]=-1;planes.push_back(last);
    Cell cell;
    for (int i=0;i<=q;++i) {
        Point point{};
        for (int j=i;j<q;++j) point[j]=1;
        point[q]=(i==q)?1:2;
        Mask support;
        for (size_t j=0;j<planes.size();++j) if (!dot(planes[j],point)) support.set(j);
        cell.emplace_back(point,support);
    }
    int words=1;
    for (int i=0;i<q;++i) words*=3;
    for (int id=0;id<words;++id) {
        int n=id,first_nonzero=0;
        Point p{};
        for (int i=0;i<q;++i) {p[i]=n%3-1;n/=3;if (!first_nonzero) first_nonzero=p[i];}
        if (first_nonzero!=1) continue;
        for (int b=-q;b<=q;++b) {
            p[q]=-b;
            bool pos=false,neg=false;
            for (const auto& entry:cell) {
                auto v=dot(p,entry.first);pos|=v>0;neg|=v<0;
            }
            if (pos && neg) planes.push_back(p);
        }
    }
    assert(planes.size()<512);
    std::cerr<<planes.size()<<" planes\n";
    walk(cell,q+1);
    assert(visited == (q == 5 ? 8616 : 10949775));
    assert(above_fibonacci_parity == (q == 5 ? 0 : 2));
    assert(exception_chambers_seen == (q == 5 ? 0u : 3u));
    assert(best == fib(q+2));
    assert(best_lift == (q == 5 ? 21 : 35));
    std::cout<<visited<<" chambers\n";
    std::cout<<above_fibonacci_parity<<" above the parity bound\n";
    std::cout<<"Best circular count "<<best<<" at";
    for (auto v:best_sample) std::cout<<" "<<v;
    std::cout<<"\nBest doubled count "<<best_lift<<" (parity "<<best_lift_pattern<<") at";
    for (auto v:best_lift_sample) std::cout<<" "<<v;
    std::cout<<"\n";
    for (size_t j=0;j<histogram.size();++j)
        if (histogram[j]) std::cout<<j<<": "<<histogram[j]<<", max odd "<<max_odd[j]<<"\n";
    std::cout<<"Smallest block: "<<smallest<<" at";
    for (auto v:small_sample) std::cout<<" "<<v;
    std::cout<<"\n";
}
