// Is there a finite set of monomials of degree five in five variables whose divisors satisfy
//     h_3 - h_4 >= X   and   h_5 - h_4 >= Y ?
// usage: five_variables X Y [threads]      With X = Y = 1 this asks for a nonunimodal example.
// CODIMENSION.md, Section 3, explains the method. Compile with g++ -O3 -march=native -fopenmp.
//
// Variables a,b,c,d,e. Let A be the set of quartics dividing a member of S. For i+j <= 4 let A_ij be the
// set of monomials m in a,b,c of degree 4-i-j with e^i d^j m in A. Diagonal k consists of the A_ij with
// i+j = k and is stored as one word, with A_ij in block i.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <immintrin.h>
#include <map>
#include <vector>
typedef unsigned u32;
int count(u32 s) { return __builtin_popcount(s); }
using namespace std;

vector<array<int, 3>> mono[6];      // monomials in a,b,c by degree
map<array<int, 3>, int> number[6];
vector<u32> divs[6];                // divs[d][k]: divisors of degree d-1 of monomial k of degree d

u32 shadow(int d, u32 s) { u32 r = 0; for (; s; s &= s - 1) r |= divs[d][__builtin_ctz(s)]; return r; }
u32 closed(int d, u32 s) {          // monomials of degree d+1 all of whose divisors of degree d are in s
    u32 r = 0;
    for (size_t k = 0; k < mono[d + 1].size(); k++) if ((divs[d + 1][k] & ~s) == 0) r |= 1u << k;
    return r;
}

struct Entry { u32 cover; signed char x, y; };   // x, y: contributions to h_3-h_4 and h_5-h_4
typedef vector<Entry> List;
bool beats(const Entry &f, const Entry &e) { return (e.cover & ~f.cover) == 0 && f.x >= e.x && f.y >= e.y; }
void add(List &l, Entry e) {        // keep only entries that no other entry beats
    for (auto &f : l) if (beats(f, e)) return;
    l.erase(remove_if(l.begin(), l.end(), [&](const Entry &f) { return beats(e, f); }), l.end());
    l.push_back(e);
}

// Eight linear bounds w0*x + w1*y >= w0*X + w1*Y, tested at once.
const int NW = 8, W[NW][2] = {{1,1},{5,4},{4,5},{4,3},{3,4},{3,2},{2,3},{2,1}};
struct alignas(16) Row { short v[NW]; };
__m128i get(const Row &r) { return _mm_load_si128((const __m128i *)r.v); }
void put(Row &r, __m128i x) { _mm_store_si128((__m128i *)r.v, x); }

int main(int argc, char **argv) {
    const int X = atoi(argv[1]), Y = atoi(argv[2]), T = argc > 3 ? atoi(argv[3]) : 2;
    for (int d = 0; d <= 5; d++) for (int a = d; a >= 0; a--) for (int b = d - a; b >= 0; b--) {
        array<int, 3> m = {a, b, d - a - b};
        number[d][m] = mono[d].size();
        mono[d].push_back(m);
        u32 r = 0;
        for (int k = 0; k < 3; k++) if (m[k]) { auto n = m; n[k]--; r |= 1u << number[d - 1][n]; }
        divs[d].push_back(r);
    }
    vector<u32> D4(1 << 15), C4(1 << 15), DC4(1 << 15), D3(1024), C3(1024), D2(64), C2(64), C1(8);
    for (u32 s = 0; s < 1u << 15; s++) D4[s] = shadow(4, s), C4[s] = closed(4, s), DC4[s] = shadow(5, C4[s]);
    for (u32 s = 0; s < 1024; s++) D3[s] = shadow(3, s), C3[s] = closed(3, s);
    for (u32 s = 0; s < 64; s++) D2[s] = shadow(2, s), C2[s] = closed(2, s);
    for (u32 s = 0; s < 8; s++) C1[s] = closed(1, s);

    // Symmetries: permutations of a,b,c, and exchange of d,e, which reverses the blocks.
    vector<array<u32, 64>> P2; vector<array<u32, 1024>> P3;
    array<int, 3> pi = {0, 1, 2};
    do {
        array<u32, 64> t2; array<u32, 1024> t3;
        auto act = [&](int d, u32 s) {
            u32 r = 0;
            for (; s; s &= s - 1) { auto m = mono[d][__builtin_ctz(s)]; r |= 1u << number[d][{m[pi[0]], m[pi[1]], m[pi[2]]}]; }
            return r;
        };
        for (u32 s = 0; s < 64; s++) t2[s] = act(2, s);
        for (u32 s = 0; s < 1024; s++) t3[s] = act(3, s);
        P2.push_back(t2); P3.push_back(t3);
    } while (next_permutation(pi.begin(), pi.end()));
    auto move2 = [&](int g, u32 A) {
        auto &t = P2[g >> 1]; u32 p = t[A & 63], q = t[A >> 6 & 63], r = t[A >> 12];
        return g & 1 ? (r | q << 6 | p << 12) : (p | q << 6 | r << 12);
    };

    // right3[A3]: contributions of diagonals 3 and 4 over all A4, with the part of A3 covered by quintics
    // e^i d^(4-i) v. An A4 is allowed only if all its quartics are covered.
    vector<List> right3(4096);
    for (u32 A3 = 0; A3 < 4096; A3++) for (u32 A4 = 0; A4 < 32; A4++) {
        auto b3 = [&](int i) { return A3 >> 3 * i & 7; };
        u32 Q[5], covered = 0, cover = 0; int q = 0, p = 0;
        for (int i = 0; i <= 4; i++) {
            Q[i] = A4 >> i & 1 ? 7 : 0;
            if (i > 0) Q[i] &= b3(i - 1);
            if (i < 4) Q[i] &= b3(i);
            q += count(Q[i]);
            if (Q[i]) covered |= 1u << i;
        }
        for (int i = 0; i <= 5; i++) {       // the quintics e^i d^(5-i)
            u32 below = (i > 0 ? 1u << (i - 1) : 0) | (i < 5 ? 1u << i : 0);
            if ((A4 & below) == below) q++, covered |= below;
        }
        if (A4 & ~covered) continue;
        for (int i = 0; i <= 3; i++) cover |= (Q[i] | Q[i + 1]) << 3 * i, p += b3(i) || (A4 >> i & 3);
        int n = count(A3) + count(A4);
        add(right3[A3], {cover, (signed char)(p - n), (signed char)(q - n)});
    }

    // right2[A2]: the same for diagonals 2, 3, 4, computed for one A2 in each symmetry class.
    vector<List> right2(1 << 18); vector<Row> best(1 << 18);
    vector<u32> reps;
    for (u32 A = 0; A < 1u << 18; A++) {
        bool least = true;
        for (int g = 1; g < 12 && least; g++) least = move2(g, A) >= A;
        if (least) reps.push_back(A);
    }
    #pragma omp parallel num_threads(T)
    {
        vector<List> by(1 << 18); vector<u32> used;
        #pragma omp for schedule(dynamic, 16)
        for (size_t z = 0; z < reps.size(); z++) {
            const u32 A2 = reps[z], B[3] = {A2 & 63, A2 >> 6 & 63, A2 >> 12};
            used.clear();
            for (u32 A3 = 0; A3 < 4096; A3++) {
                u32 Q[4], covered = 0, cover = 0; int q = 0, p = 0;
                for (int i = 0; i <= 3; i++) {
                    Q[i] = C1[A3 >> 3 * i & 7];
                    if (i > 0) Q[i] &= B[i - 1];
                    if (i < 3) Q[i] &= B[i];
                    q += count(Q[i]); covered |= D2[Q[i]] << 3 * i;
                }
                for (int i = 0; i <= 2; i++) {
                    cover |= (Q[i] | Q[i + 1]) << 6 * i;
                    p += count(D2[B[i]] | (A3 >> 3 * i & 7) | (A3 >> 3 * (i + 1) & 7));
                }
                const u32 open = A3 & ~covered; const int n = count(A2);
                List &l = by[cover]; const bool fresh = l.empty();
                for (auto &e : right3[A3]) if ((open & ~e.cover) == 0)
                    add(l, {cover, (signed char)(p - n + e.x), (signed char)(q - n + e.y)});
                if (fresh && !l.empty()) used.push_back(cover);
            }
            sort(used.begin(), used.end(), [](u32 a, u32 b) { int s = count(a), t = count(b); return s != t ? s > t : a < b; });
            List l;
            for (u32 cover : used) {
                for (auto &e : by[cover]) if (none_of(l.begin(), l.end(), [&](const Entry &f) { return beats(f, e); })) l.push_back(e);
                by[cover].clear();
            }
            Row m;
            for (int w = 0; w < NW; w++) { m.v[w] = -9999; for (auto &e : l) m.v[w] = max<short>(m.v[w], W[w][0] * e.x + W[w][1] * e.y); }
            for (int g = 0; g < 12; g++) {
                const u32 A = move2(g, A2); bool seen = false;
                for (int h = 0; h < g; h++) seen |= move2(h, A2) == A;
                if (seen) continue;
                List k = l;
                for (auto &e : k) e.cover = move2(g, e.cover);
                right2[A] = k; best[A] = m;
            }
        }
    }

    // Bounds. up2: best over B2, for given B0, B1 and u1 = shadow(A_10) u B1. up1: best over B0 as well.
    vector<Row> weigh(1600), up2(4096 * 64), up1(4096 * 64);
    for (int p = 0; p < 40; p++) for (int q = 0; q < 40; q++) for (int w = 0; w < NW; w++) weigh[p * 40 + q].v[w] = W[w][0] * p + W[w][1] * q;
    for (u32 x = 0; x < 4096; x++) for (u32 u1 = 0; u1 < 64; u1++) {
        __m128i m = _mm_set1_epi16(-9999);
        for (u32 B2 = 0; B2 < 64; B2++) m = _mm_max_epi16(m, _mm_add_epi16(get(best[x | B2 << 12]), get(weigh[count(u1 | B2) * 40 + count(C2[B2])])));
        put(up2[x * 64 + u1], m);
    }
    for (u32 B1 = 0; B1 < 64; B1++) for (u32 u0 = 0; u0 < 64; u0++) for (u32 u1 = 0; u1 < 64; u1++) {
        __m128i m = _mm_set1_epi16(-9999);
        for (u32 B0 = 0; B0 < 64; B0++) m = _mm_max_epi16(m, _mm_add_epi16(get(up2[(B0 | B1 << 6) * 64 + u1]), get(weigh[count(u0 | B0) * 40 + count(C2[B0])])));
        put(up1[(B1 << 6 | u0) * 64 + u1], m);
    }

    // Diagonal 1 up to symmetry.
    vector<u32> classes;
    for (u32 A = 0; A < 1u << 20; A++) {
        bool least = true;
        for (auto &t : P3) least &= (t[A & 1023] | t[A >> 10] << 10) >= A && (t[A >> 10] | t[A & 1023] << 10) >= A;
        if (least) classes.push_back(A);
    }
    long joined = 0; bool found = false; int fx = 0, fy = 0;
    #pragma omp parallel for schedule(dynamic, 16) num_threads(T) reduction(+ : joined)
    for (size_t z = 0; z < classes.size(); z++) {
        bool stop;
        #pragma omp atomic read
        stop = found;
        if (stop) continue;
        const u32 A01 = classes[z] & 1023, A10 = classes[z] >> 10, both = A01 & A10, c0 = C3[A01], c1 = C3[A10];
        const int n1 = count(A01) + count(A10);
        // Left part: all A_00 whose quartics are covered. top[x+32] is the largest y for this x.
        int top[64]; fill(top, top + 64, -99);
        auto left = [&](auto use) {
            for (u32 S = 0; S < 1u << 15; S++) if ((S & ~(DC4[S] | c0 | c1)) == 0)
                use(S & c0, S & c1, count(D4[S] | A01 | A10) - count(S), count(C4[S]) + count(S & c0) + count(S & c1) - count(S));
        };
        left([&](u32, u32, int x, int y) { top[x + 32] = max(top[x + 32], y); });
        Row limit;
        for (int w = 0; w < NW; w++) {
            int m = -9999;
            for (int x = -32; x < 32; x++) if (top[x + 32] > -99) m = max(m, W[w][0] * x + W[w][1] * top[x + 32]);
            limit.v[w] = W[w][0] * X + W[w][1] * Y - m + (W[w][0] + W[w][1]) * n1;
        }
        auto fails = [&](const Row &r, int p, int q) {
            return _mm_movemask_epi8(_mm_cmpgt_epi16(get(limit), _mm_add_epi16(get(r), get(weigh[p * 40 + q])))) != 0;
        };
        // need[x+48]: least y on the right that some left part can complete, for x on the right.
        int need[96];
        for (int x = -48; x < 48; x++) { int m = -99; for (int t = max(-32, X - x); t < 32; t++) m = max(m, top[t + 32]); need[x + 48] = m > -99 ? Y - m : 99; }
        const u32 d0 = D3[A01], d1 = D3[A10], most0 = D4[c0], most1 = D4[c1];
        map<pair<u32, u32>, List> lefts;
        for (u32 B1 = 0; B1 < 64; B1++) {
            const u32 Q1 = C2[B1] & both, u0 = d0 | B1, u1 = d1 | B1;
            if (fails(up1[(B1 << 6 | u0) * 64 + u1], 0, count(Q1))) continue;
            for (u32 B0 = 0; B0 < 64; B0++) {
                const u32 Q0 = C2[B0] & A01; const int p0 = count(u0 | B0), q0 = count(Q1) + count(Q0);
                if (fails(up2[(B0 | B1 << 6) * 64 + u1], p0, q0)) continue;
                for (u32 B2 = 0; B2 < 64; B2++) {
                    const u32 A2 = B0 | B1 << 6 | B2 << 12, Q2 = C2[B2] & A10; const int p = p0 + count(u1 | B2), q = q0 + count(Q2);
                    if (fails(best[A2], p, q)) continue;
                    if ((A01 & ~(Q0 | Q1 | most0)) || (A10 & ~(Q1 | Q2 | most1))) continue;
                    joined++;
                    const u32 open = (B0 & ~D3[Q0]) | (B1 & ~D3[Q1]) << 6 | (B2 & ~D3[Q2]) << 12;
                    List r;
                    for (auto &e : right2[A2]) if (q - n1 + e.y >= need[p - n1 + e.x + 48] && (open & ~e.cover) == 0)
                        add(r, {0, (signed char)(p - n1 + e.x), (signed char)(q - n1 + e.y)});
                    if (r.empty()) continue;
                    if (lefts.empty()) left([&](u32 q0, u32 q1, int x, int y) { add(lefts[{q0, q1}], {0, (signed char)x, (signed char)y}); });
                    for (auto &l : lefts) {
                        if ((A01 & ~(Q0 | Q1 | D4[l.first.first])) || (A10 & ~(Q1 | Q2 | D4[l.first.second]))) continue;
                        for (auto &f : l.second) for (auto &g : r) if (f.x + g.x >= X && f.y + g.y >= Y) {
                            #pragma omp critical
                            {
                                fx = f.x + g.x; fy = f.y + g.y;
                                #pragma omp atomic write
                                found = true;
                            }
                        }
                    }
                }
            }
        }
    }
    if (found) printf("h3-h4 >= %d, h5-h4 >= %d: possible, for example (%d, %d)\n", X, Y, fx, fy);
    else printf("h3-h4 >= %d, h5-h4 >= %d: impossible, %zu classes, %ld joins\n", X, Y, classes.size(), joined);
}
