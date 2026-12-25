// For each tested prime verify that the only distinct folded sextuples
// without a strict 1/7 witness are modular dilations of {1,2,3,4,5,6}.
// The list modes emit witnessless representatives for their stated threshold.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <stdexcept>
#include <vector>

using Word = std::uint64_t;
constexpr int blocks = 15; // enough for the prime ranges in both verifiers
using Bits = std::array<Word,blocks>;

template<int count>
struct Sieve {
    int p, n, words;
    bool emit;
    std::vector<Bits> witnessed, compatible;
    std::vector<std::vector<int>> ratio;
    std::set<std::array<int,count>> baseline;
    std::array<int,count> prefix{1};
    std::vector<std::array<int,count>> found;

    Sieve(int prime, int denominator, bool list) : p(prime), n(p/2), words(n/64+1), emit(list),
        witnessed(n+1), compatible(n+1), ratio(n+1,std::vector<int>(n+1)) {
        if (p<53 || words>blocks) throw std::runtime_error("unsupported modulus");
        for (int i=2; i*i<=p; ++i)
            if (p%i==0) throw std::runtime_error("modulus is composite");
        std::vector<int> inverse(n+1);
        for (int a=1; a<=n; ++a) {
            std::array<int,count> copy;
            for (int j=0; j<count; ++j) copy[j]=fold(a*(j+1));
            std::sort(copy.begin(),copy.end());
            baseline.insert(copy);
            for (int t=1; t<=n; ++t) {
                int v=fold(a*t);
                if (denominator*v>p) witnessed[a][t/64] |= Word(1)<<(t%64);
                if (v==1) inverse[a]=t;
            }
        }
        for (int a=1; a<=n; ++a)
            for (int b=1; b<=n; ++b)
                ratio[a][b]=std::min(fold(a*inverse[b]),fold(b*inverse[a]));
    }

    int fold(int x) const {
        x%=p;
        return std::min(x,p-x);
    }

    // Collect every pairwise compatible completion of the prefix by eligible
    // speeds that leaves no witness. For each remaining time such a completion
    // contains a speed that is not witnessed then, so take the time with the
    // fewest of those speeds and branch only on them. Dropping each one from
    // later branches finds every set once.
    void visit(int size, Bits eligible, const Bits& times) {
        if (size==count-1) {
            for (int w=0; w<words; ++w) {
                Word ts=times[w];
                while (ts) {
                    int t=64*w+std::countr_zero(ts);
                    ts &= ts-1;
                    Word live=0;
                    for (int h=0; h<words; ++h)
                        live |= (eligible[h] &= ~witnessed[t][h]);
                    if (!live) return;
                }
            }
            for (int w=0; w<words; ++w) {
                Word left=eligible[w];
                while (left) {
                    prefix[count-1]=64*w+std::countr_zero(left);
                    left &= left-1;
                    found.push_back(prefix);
                    std::sort(found.back().begin(),found.back().end());
                }
            }
            return;
        }
        Bits branch=eligible;
        int fewest=n+1;
        for (int w=0; w<words; ++w) {
            Word ts=times[w];
            while (ts) {
                int t=64*w+std::countr_zero(ts), blockers=0;
                ts &= ts-1;
                for (int h=0; h<words; ++h) blockers+=std::popcount(eligible[h]&~witnessed[t][h]);
                if (blockers>=fewest) continue;
                fewest=blockers;
                for (int h=0; h<words; ++h) branch[h]=eligible[h]&~witnessed[t][h];
            }
        }
        for (int w=0; w<words; ++w) {
            while (branch[w]) {
                int a=64*w+std::countr_zero(branch[w]);
                branch[w] &= branch[w]-1;
                eligible[w] &= ~(Word(1)<<(a%64));
                Bits next{}, common{};
                Word live=0;
                for (int h=0; h<words; ++h) {
                    live |= (next[h]=eligible[h]&compatible[a][h]);
                    common[h]=times[h]&witnessed[a][h];
                }
                if (!live) continue;
                prefix[size]=a;
                visit(size+1,next,common);
            }
        }
    }

    bool check() {
        for (int b=2; b<=n-(count-2); ++b) {
            if (ratio[1][b]<b) continue;
            std::vector<int> options;
            Bits eligible{}, times{};
            for (int a=b+1; a<=n; ++a)
                if (ratio[1][a]>=b && ratio[b][a]>=b) {
                    options.push_back(a);
                    eligible[a/64] |= Word(1)<<(a%64);
                }
            if (options.size()<count-2) continue;
            for (int a:options) {
                compatible[a].fill(0);
                for (int e:options)
                    if (ratio[a][e]>=b) compatible[a][e/64] |= Word(1)<<(e%64);
            }
            for (int w=0; w<words; ++w) times[w]=witnessed[1][w]&witnessed[b][w];
            prefix[1]=b;
            found.clear();
            visit(2,eligible,times);
            std::sort(found.begin(),found.end());
            for (const auto& speeds:found) {
                if (emit) {
                    for (int speed : speeds) std::cout << speed << ' ';
                    std::cout << '\n';
                } else if (!baseline.contains(speeds)) return false;
            }
        }
        return true;
    }
};

int main(int argc, char** argv) {
    const std::string mode = argc==2 ? argv[1] : "";
    if (argc>2 || (argc==2 && mode!="--list-sixths" && mode!="--list-eighths" && mode!="--list-ninths" && mode!="--list-tenths" && mode!="--spectrum-eight" && mode!="--list-sevenths")) return 2;
    int p;
    while (std::cin>>p) {
        // For the allowed primes a nonzero folded distance never equals 1/6 or 1/8.
        if (mode=="--spectrum-eight") Sieve<8>(p,8,true).check();
        else if (mode=="--list-sevenths") Sieve<7>(p,7,true).check();
        else if (mode=="--list-tenths") Sieve<9>(p,10,true).check();
        else if (mode=="--list-ninths") Sieve<8>(p,9,true).check();
        else if (mode=="--list-eighths") Sieve<7>(p,8,true).check();
        else if (mode=="--list-sixths") Sieve<6>(p,6,true).check();
        else std::cout<<p<<' '<<Sieve<6>(p,7,false).check()<<std::endl;
    }
}
