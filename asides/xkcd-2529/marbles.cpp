// Exact histogram for the uniform square-lattice walk. C++17 and Boost headers.
// Build with g++ -std=c++17 -O3 marbles.cpp -o marbles
// Run with ./marbles N K
#include <algorithm>
#include <array>
#include <boost/multiprecision/cpp_int.hpp>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = boost::multiprecision::cpp_int;
using Index = std::ptrdiff_t;

struct Walk {
    const int gap, k, n;
    const Index side, origin;
    std::vector<unsigned char> used;
    std::vector<Index> direction;
    std::vector<int> freq;
    std::vector<Index> marble;
    std::vector<Integer> hist;

    Walk(int N, int K) : gap(N), k(K), n(N*K), side(2*n+1),
        origin(n*side+n), used(side*side), direction(side*side),
        freq(side*side), marble(k), hist(k+1) {
        // One code for each undirected primitive lattice displacement.
        for (int y=-n; y<=n; ++y) for (int x=-n; x<=n; ++x) {
            if (!x && !y) continue;
            const int g = std::gcd(x,y) * ((y<0 || (y==0 && x<0)) ? -1 : 1);
            direction[origin + x + y*side] = origin + x/g + (y/g)*side;
        }
    }

    void visit(Index p, int t, int best, bool turned) {
        used[p] = 1;
        if (t % gap == 0) {
            const int j = t/gap-1;
            marble[j] = p;
            best = std::max(best,1);
            // Every newly possible line contains the new marble.
            for (int i=0; i<j; ++i) {
                const Index d = direction[origin + marble[i] - p];
                best = std::max(best,1 + ++freq[d]);
            }
            for (int i=0; i<j; ++i) freq[direction[origin + marble[i] - p]] = 0;
        }
        if (t == n) {
            hist[best] += turned ? 8 : 4;
        } else {
            for (const Index step : std::array<Index,4>{1,-1,side,-side}) {
                if (!turned && step == -side) continue;
                if (!used[p+step])
                    visit(p+step,t+1,best,turned || step==side);
            }
        }
        used[p] = 0;
    }

    void run() {
        // Rotate so step one goes east. Reflect so the first turn goes north.
        used[origin] = 1;
        visit(origin+1,1,0,false);
        Integer count = 0, sum = 0;
        for (int i=1; i<=k; ++i) {
            count += hist[i];
            sum += i*hist[i];
            if (hist[i] != 0) std::cout << i << " " << hist[i] << "\n";
        }
        const Integer g = boost::multiprecision::gcd(count,sum);
        std::cout << "walks " << count << "\nmean " << sum/g << "/" << count/g << "\n";
    }
};

int main(int argc, char** argv) {
    try {
        if (argc!=3) throw std::invalid_argument("Usage: marbles N K");
        auto positive = [](const std::string& s) {
            std::size_t end;
            int v = std::stoi(s,&end);
            if (v<1 || end!=s.size()) throw std::invalid_argument("Use positive integers");
            return v;
        };
        int N = positive(argv[1]), K = positive(argv[2]);
        // Check the table dimensions before multiplying in the constructor.
        if (static_cast<long long>(N)*K > (std::numeric_limits<int>::max()-1)/2)
            throw std::length_error("Walk too long for the lattice table");
        Walk(N,K).run();
    } catch (const std::exception& ex) {
        std::cerr << ex.what() << "\n";
        return 1;
    }
}
