// Exact unsigned derangement totals for the induction through degree 53.
// g++ -std=c++20 -O2 -Wall -Wextra -Werror derangements.cpp -o derangements
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using Word = std::uint64_t;
using Wide = __uint128_t;
constexpr int limit = 53;
constexpr Word scale = 100000;

struct Data {
    Wide dimension;
    size_t offset;
};
std::unordered_map<Word, Data> table;
std::vector<Word> totals;
Word worst[limit + 1] = {};
Word count[limit + 1] = {};

template<class T>
void increase(T& a, T b) {
    if (__builtin_add_overflow(a, b, &a)) throw std::overflow_error("sum");
}

void evaluate(int n, Word shape) {
    ++count[n];
    int height = std::popcount(shape);
    int width = std::bit_width(shape) - height;
    Word values[limit + 2] = {};
    Wide f = 0;
    for (Word v = shape; v; v &= v - 1) {
        int i = std::countr_zero(v);
        Word left = ((Word(1) << i) - 1) & ~shape;
        for (Word z = left; z; z &= z - 1) {
            int j = std::countr_zero(z);
            int k = i - j;
            Word b = shape ^ (Word(1) << i) ^ (Word(1) << j);
            // Remove trailing zero rows and shift all beta numbers down accordingly.
            b >>= std::countr_one(b);
            if (k == 1) {
                increase(f, b ? table.at(b).dimension : Wide(1));
            } else if (b == 0 || k <= n - k) {
                increase(values[k], b ? totals.at(table.at(b).offset + k - 2) : Word(1));
            }
        }
    }
    if (!f) throw std::runtime_error("zero dimension");
    for (int k = n - 1; k >= 2; --k) increase(values[k], values[k+1]);
    if (n < limit) {
        table.emplace(shape, Data{f, totals.size()});
        // A future use at minimum k needs at least k more boxes.
        for (int k = 2; k <= std::min(n, limit - n); ++k) totals.push_back(values[k]);
    }
    if (n >= 22 && n - std::max(height, width) >= 9) {
        Wide a = Wide(values[2]) * scale;
        Wide upper = a / f + (a % f != 0);
        if (upper > scale) throw std::runtime_error("loss");
        worst[n] = std::max(worst[n], Word(upper));
    }
}

void generate(int n, int rest, int start, int length, Word shape) {
    if (!rest) {
        evaluate(n, shape);
        return;
    }
    for (int a = start; a <= rest; ++a)
        generate(n, rest - a, a, length + 1, shape | (Word(1) << (a + length)));
}

int main() {
    int partitions[limit+1] = {1};
    for (int j = 1; j <= limit; ++j)
        for (int n = j; n <= limit; ++n) partitions[n] += partitions[n-j];
    Word loss = 0;
    for (int n = 1; n <= limit; ++n) {
        generate(n, n, 1, 0, 0);
        if (count[n] != Word(partitions[n])) throw std::runtime_error("enumeration");
        loss += worst[n];
        if (n >= 22) std::cout << n << " " << worst[n] << std::endl;
    }
    std::cout << "Total through 53 at most " << loss << "/" << scale << "\n";
    if (loss > 18300) throw std::runtime_error("budget");
}
