// Prescribed-root score 44. Based on exchanges.cpp, with two more
// necessary conditions on the joining edges. Compile as C++17.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error "This checker requires assertions."
#endif

using Mask = unsigned;
using Word = std::uint64_t;
using Ends = std::array<std::uint8_t, 15>;  // vertex mask for each colour
using Row = std::array<Mask, 4>;
using Bits = std::vector<Word>;

constexpr Mask bit(int i) { return 1u << i; }
constexpr Mask all = bit(15) - 1;
int count(Word m) { return int(std::bitset<64>(m).count()); }
int first(Word m) { return count((m & -m) - 1); }

struct Star {
    std::array<int, 6> colour{};
    Mask used = 0;
    int priority = 0;
};

// A direct score test, also used to check the faster pair test.
bool avoids(const Ends& ends, int omit) {
    for (Mask m : ends) if (count(m) == 6) return true;
    Mask six = 254 ^ bit(omit);
    for (Mask a = six; a; a = (a - 1) & six) {
        Mask b = six ^ a;
        if (a > b || count(a) != 3) continue;
        int score = 0;
        bool legal = true;
        for (Mask m : ends) {
            if (count(m) != 4) continue;
            if (m & 1) {
                if ((m ^ 1) == a || (m ^ 1) == b) legal = false;
                ++score;
            } else if (count(m & a) == 2) score += 3;
        }
        if (legal && score <= 8) return false;
    }
    return true;
}

// Each of the ten six-bit fields holds h + 3j for one split. It is at
// most 30, so adding 23 cannot carry. Bit 5 then detects a score >= 9.
constexpr Word ones = ((Word(1) << 60) - 1) / 63;
constexpr Word flags = 32 * ones;
struct Cost {
    Word score = 0, blocked = 0;
    void add(const Cost& c) { score += c.score; blocked |= c.blocked; }
    bool avoids(const Cost& c) const {
        return (((score + c.score + 23 * ones) | blocked | c.blocked) & flags) == flags;
    }
} cost[6][256];

void initCosts() {
    for (int omit = 1; omit <= 5; ++omit) {
        Mask six = 254 ^ bit(omit);
        for (Mask m = 0; m < 256; ++m) {
            Cost& c = cost[omit][m];
            if (count(m) == 6) c.blocked = flags;
            if (count(m) != 4) continue;
            int k = 0;
            for (Mask a = six; a; a = (a - 1) & six) {
                Mask b = six ^ a;
                if (a > b || count(a) != 3) continue;
                Word unit = Word(1) << (6 * k++);
                if (m & 1) {
                    c.score += unit;
                    if ((m ^ 1) == a || (m ^ 1) == b) c.blocked |= 32 * unit;
                } else if (count(m & a) == 2) c.score += 3 * unit;
            }
            assert(k == 10);
        }
    }
}

struct Search {
    int doubles;
    Ends core{}, base[6]{};
    std::vector<Star> stars;
    std::vector<std::vector<std::uint16_t>> join;
    std::vector<Bits> later;
    Bits candidates[7];
    int chosen[6]{}, fives = 0;

    // Doubled colours first, then single colours and finally absent ones.
    explicit Search(const Row& row) {
        doubles = (row[0] != 0) + (row[2] != 0);
        int single = doubles;
        for (int i = 0; i < 6; ++i) {
            for (int j = 0; j < i; ++j) {
                Mask e = bit(i) | bit(j);
                auto it = std::find(row.begin(), row.end(), e);
                int c = it == row.end() ? single++ : int(it - row.begin()) / 2;
                assert(!(core[c] & e));
                core[c] |= e;
                for (int t = 1; t <= 5; ++t)
                    if (!(e & bit(t))) base[t][c] |= e;
            }
        }
        assert(single == 15 - doubles);
    }

    void enumerate(Star s, Ends ends, int i = 0) {
        if (i == 6) {
            if (avoids(ends, 7)) {
                s.priority = 2 * (doubles == 2 && (s.used & bit(13)))
                           + (doubles >= 1 && (s.used & bit(14)));
                stars.push_back(s);
            }
            return;
        }
        for (int c = doubles; c < 15; ++c) {
            if ((s.used & bit(c)) || (core[c] & bit(i))) continue;
            s.colour[i] = c;
            s.used |= bit(c);
            ends[c] |= bit(i) | bit(6);
            enumerate(s, ends, i + 1);
            ends[c] = core[c];
            s.used ^= bit(c);
        }
    }

    // For each omitted ordinary vertex, compute the costs without the
    // joining edge once. Its colour is absent from both stars. Adding
    // it can leave a single, make a double, or disqualify the seven-set.
    Mask options(const Star& a, const Star& b, bool direct) const {
        for (int i = 0; i < 6; ++i) if (a.colour[i] == b.colour[i]) return 0;
        Mask allowed = all ^ (a.used | b.used);
        for (int t = 1; t <= 5 && allowed; ++t) {
            Ends ends = base[t];
            for (int i = 0; i < 6; ++i) if (i != t) {
                ends[a.colour[i]] |= bit(i) | bit(6);
                ends[b.colour[i]] |= bit(i) | bit(7);
            }
            Cost partial;
            if (!direct) {
                for (Mask m : ends) partial.add(cost[t][m]);
                if (partial.avoids({})) continue;
            }
            for (Mask left = allowed; left; left &= left - 1) {
                int c = first(left);
                Mask extended = ends[c] | bit(6) | bit(7);
                if (direct) {
                    Ends full = ends;
                    full[c] = extended;
                    if (!avoids(full, t)) allowed ^= bit(c);
                } else if (!partial.avoids(cost[t][extended])) allowed ^= bit(c);
            }
        }
        return allowed;
    }

    // Test the selected stars. Every incident singleton must be different
    // and at most two incident edges can be confined to colours 0 and 1.
    // The four masks count potential occurrences up to levels 1 through 4.
    bool consistent(int k) const {
        if (k <= 2) return true;
        Mask forced[6]{};
        int confined[6]{};
        Mask one = bit(15 - doubles) - 1, two = bit(doubles) - 1;
        Mask three = 0, four = 0;
        auto add = [&](Mask m) {
            four |= three & m;
            three |= two & m;
            two |= one & m;
            one |= m;
        };
        for (int i = 0; i < k; ++i) {
            add(stars[chosen[i]].used);
            for (int j = 0; j < i; ++j) {
                Mask m = join[chosen[i]][chosen[j]];
                assert(m);
                if (m <= 3 && (++confined[i] > 2 || ++confined[j] > 2)) return false;
                if (!(m & (m - 1))) {
                    if ((forced[i] | forced[j]) & m) return false;
                    forced[i] |= m;
                    forced[j] |= m;
                }
                add(m);
            }
        }
        // Each perfect matching has at least (6+k)-8 edges on these vertices.
        return (k == 3 ? one : k == 4 ? two : k == 5 ? three : four) == all;
    }

    // The stars are sorted by presence of both absent colours, just 13,
    // just 14, neither. The two remaining demands are each initially 2
    // when that colour is absent. A candidate is later than all choices.
    bool possible(int k, int need13, int need14, int start) {
        if (k == 5) ++fives;
        int left = 5 - k;  // places after this choice
        int words = int(candidates[k].size());
        for (int w = start; w < words; ++w) {
            for (Word bits = candidates[k][w]; bits; bits &= bits - 1) {
                int u = 64 * w + first(bits);
                int p = stars[u].priority;
                if ((need13 && p < 2) || (need14 && p == 0)) return false;
                int a = std::max(0, need13 - (p >> 1));
                int b = std::max(0, need14 - (p & 1));
                if (a > left || b > left || (p < 3 && a + b > left)) continue;
                chosen[k] = u;
                if (!consistent(k + 1)) continue;
                if (!left) return true;
                for (int j = w; j < words; ++j)
                    candidates[k+1][j] = candidates[k][j] & later[u][j];
                if (possible(k + 1, a, b, w)) return true;
            }
        }
        return false;
    }

    void check(int id, int expectedStars, int expectedPairs, int expectedFives) {
        enumerate({}, core);
        int n = int(stars.size());
        assert(n == expectedStars);
        std::stable_sort(stars.begin(), stars.end(), [](const Star& a, const Star& b) {
            return a.priority > b.priority;
        });
        int words = (n + 63) / 64, pairs = 0;
        later.assign(n, Bits(words));
        for (auto& v : candidates) v.resize(words);
        for (int i = 0; i < n; ++i) {
            join.emplace_back(i);
            candidates[0][i/64] |= Word(1) << (i%64);
            for (int j = 0; j < i; ++j) {
                Mask m = options(stars[i], stars[j], false);
                if ((i*n+j) % 4093 == 0) assert(m == options(stars[i], stars[j], true));
                if (m) {
                    ++pairs;
                    join[i][j] = m;
                    later[j][i/64] |= Word(1) << (i%64);
                }
            }
        }
        assert(pairs == expectedPairs);
        assert(!possible(0, doubles == 2 ? 2 : 0, doubles >= 1 ? 2 : 0, 0));
        assert(fives == expectedFives);
        std::cout << id << "  " << n << " stars, " << pairs << " pairs, "
                  << fives << " prefixes of five, no compatible six" << std::endl;
    }
};

#ifndef WILD_EXCHANGES44_NO_MAIN
int main() {
    initCosts();
    // First eleven rows as in WildExtensions, then the one-double and
    // rainbow rows. Zero pairs stand for absent doubling conditions.
    Search({3,12,5,10}).check(1, 5544, 3531524, 64);
    Search({3,12,5,18}).check(2, 7438, 6206099, 688);
    Search({3,12,5,24}).check(3, 8184, 8060905, 1223);
    Search({3,12,5,48}).check(4, 6944, 5554493, 364);
    Search({3,12,6,24}).check(5, 12182, 14316431, 44751);
    Search({3,12,6,48}).check(6, 7340, 5817946, 2991);
    Search({3,12,17,36}).check(7, 8870, 9335048, 2481);
    Search({3,12,18,36}).check(8, 8165, 7297678, 14061);
    Search({3,12,20,40}).check(9, 6006, 3833949, 68);
    Search({6,24,10,20}).check(10, 3412, 953384, 0);
    Search({6,24,10,36}).check(11, 15801, 21627237, 172361);
    Search({3,12,0,0}).check(12, 5480, 2849698, 196);
    Search({6,24,0,0}).check(13, 6104, 2627180, 1526);
    Search({0,0,0,0}).check(14, 360, 9480, 0);
}
#endif
