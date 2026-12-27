// Fast exhaustive search for perfect B-colorings.
// Preserves the exact row-ordering and column-standardization logic of
// check_degree_six.cpp (see DEGREE-SIX.md), adding sound necessary-condition
// pruning on future row candidates, completed-column forcing for partial
// matchings, and 128-bit exact-cover bitmasks.
// Compile: g++ -std=c++20 -O3 -march=native -Wall -Wextra -Wpedantic check_degree_six_fast.cpp -o check_degree_six_fast
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using namespace std;
using Bits = unsigned;
constexpr int cap = 14;
using Word = array<Bits, cap>;

int n, d, q_half, threshold, deficiency, holes, max_zeros;
Word edges, columns;
array<int, cap> loss;
array<uint64_t, cap + 1> visits, extensions;
vector<Bits> blocks[cap + 1];
chrono::steady_clock::time_point started;

struct Matching {
    uint8_t col[cap];    // column index (0..n-1) chosen in row i
    uint8_t misses[cap]; // double-miss count for row i among placed rows
    uint16_t used;       // bitmask of used columns
};

// Within every group of columns with the same earlier entries put ones first.
// We read from most to least significant bit.
Bits standard(Bits x, int k) {
    if (!k) return ((1u << d) - 1) << (n - d);
    Bits out = 0;
    for (Bits group : blocks[k]) {
        int wt = popcount(group & x);
        out |= ((1u << wt) - 1) << (bit_width(group) - wt);
    }
    return out;
}

void report(const vector<Matching>& ms, const array<int, cap>& chosen) {
    cout << "witness d=" << d << " n=" << n << '\n';
    for (int i = 0; i < n; i++) {
        for (int z = 0; z < d; z++) cout << int(ms[chosen[z]].col[i]) << ' ';
        cout << '\n';
    }
}

struct Mask128 {
    uint64_t lo, hi;
};

vector<int> cover_pool[cap + 1];
vector<Mask128> m_masks;
int cell_cnt_buf[cap * cap];

bool cover_dfs(int k, int num_cells, const vector<Matching>& ms,
               const vector<int>& use, Mask128 rem,
               array<int, cap>& chosen, int depth) {
    if (depth == d) {
        if (k == n) report(ms, chosen);
        return true;
    }
    if (int(use.size()) < d - depth) return false;

    // Count how many available matchings cover each remaining cell.
    // Iterate over remaining cells or iterate over matchings (k bits each).
    for (int c = 0; c < num_cells; c++) cell_cnt_buf[c] = 0;
    for (int id : use) {
        uint64_t x = m_masks[id].lo;
        while (x) {
            cell_cnt_buf[countr_zero(x)]++;
            x &= x - 1;
        }
        uint64_t y = m_masks[id].hi;
        while (y) {
            cell_cnt_buf[64 + countr_zero(y)]++;
            y &= y - 1;
        }
    }

    int least = int(use.size()) + 1;
    int best_cell = -1;
    {
        uint64_t x = rem.lo;
        while (x) {
            int bit = countr_zero(x);
            if (cell_cnt_buf[bit] < least) {
                least = cell_cnt_buf[bit];
                best_cell = bit;
                if (least == 0) return false;
            }
            x &= x - 1;
        }
        uint64_t y = rem.hi;
        while (y) {
            int bit = 64 + countr_zero(y);
            if (cell_cnt_buf[bit] < least) {
                least = cell_cnt_buf[bit];
                best_cell = bit;
                if (least == 0) return false;
            }
            y &= y - 1;
        }
    }
    assert(best_cell >= 0);
    uint64_t b_lo = (best_cell < 64) ? (1ULL << best_cell) : 0ULL;
    uint64_t b_hi = (best_cell >= 64) ? (1ULL << (best_cell - 64)) : 0ULL;

    auto& next = cover_pool[depth];
    for (int id : use) {
        if ((m_masks[id].lo & b_lo) == 0 && (m_masks[id].hi & b_hi) == 0) continue;
        chosen[depth] = id;
        Mask128 nrem{rem.lo ^ m_masks[id].lo, rem.hi ^ m_masks[id].hi};
        next.clear();
        for (int z : use) {
            if ((m_masks[z].lo & nrem.lo) == m_masks[z].lo &&
                (m_masks[z].hi & nrem.hi) == m_masks[z].hi) {
                next.push_back(z);
            }
        }
        if (cover_dfs(k, num_cells, ms, next, nrem, chosen, depth + 1)) return true;
    }
    return false;
}

bool extend_colors(int k, Bits full_cols, const vector<Matching>& before, vector<Matching>& after) {
    Bits x = edges[k];
    int overlaps[cap];
    struct Tight { uint8_t i, j; Bits common; };
    Tight tight[cap * cap];
    int n_tight = 0;

    for (int i = 0; i < k; i++) {
        overlaps[i] = popcount(edges[i] & x);
        for (int j = 0; j < i; j++) {
            Bits common = edges[i] & edges[j] & x;
            int count = popcount(common);
            if (3 * count > d) return false;
            if (3 * count == d) tight[n_tight++] = {uint8_t(i), uint8_t(j), common};
        }
    }

    Word possible{};
    after.clear();
    for (const auto& m : before) {
        Bits allowed = x & ~Bits(m.used);
        // Any column that just reached degree d will not appear in future rows,
        // so every surviving perfect matching must already use it by row k.
        Bits need_now = full_cols & ~Bits(m.used);
        if (need_now) {
            if (need_now & (need_now - 1)) continue; // >= 2 newly completed columns missing
            allowed &= need_now;
        }
        if (!allowed) continue;

        for (int i = 0; i < k && allowed; i++) {
            Bits ti = 1u << m.col[i];
            if (ti & x) allowed &= ~edges[i];
            else if (2 * overlaps[i] == d || m.misses[i] == holes) allowed &= edges[i];
        }
        if (!allowed) continue;

        for (int t = 0; t < n_tight && allowed; t++) {
            Bits ti = 1u << m.col[tight[t].i];
            Bits tj = 1u << m.col[tight[t].j];
            if (!((ti | tj) & tight[t].common)) allowed &= tight[t].common;
        }
        for (; allowed; allowed &= allowed - 1) {
            int cy = countr_zero(allowed);
            Bits y = 1u << cy;
            Matching q = m;
            q.col[k] = uint8_t(cy);
            q.misses[k] = 0;
            q.used = uint16_t(m.used | y);
            int mk = 0;
            for (int i = 0; i < k; i++) {
                if (!((1u << m.col[i]) & x) && !(y & edges[i])) {
                    q.misses[i]++;
                    mk++;
                }
            }
            if (mk > holes) continue;
            q.misses[k] = uint8_t(mk);
            for (int i = 0; i <= k; i++) possible[i] |= (1u << q.col[i]);
            after.push_back(q);
        }
    }

    if (int(after.size()) < d) return false;
    for (int i = 0; i <= k; i++) if (possible[i] != edges[i]) return false;
    if (k + 1 < 5 && k + 1 < n) return true;

    // Map each edge (i, c) in rows 0..k to a bit index in [0, (k+1)*d).
    int cell_id[cap][cap];
    int num_cells = 0;
    for (int i = 0; i <= k; i++) {
        for (Bits mask = edges[i]; mask; mask &= mask - 1) {
            cell_id[i][countr_zero(mask)] = num_cells++;
        }
    }
    assert(num_cells == (k + 1) * d && num_cells <= 128);

    m_masks.resize(after.size());
    vector<int> use(after.size());
    for (size_t idx = 0; idx < after.size(); idx++) {
        uint64_t lo = 0, hi = 0;
        for (int i = 0; i <= k; i++) {
            int cid = cell_id[i][after[idx].col[i]];
            if (cid < 64) lo |= (1ULL << cid);
            else hi |= (1ULL << (cid - 64));
        }
        m_masks[idx] = {lo, hi};
        use[idx] = int(idx);
    }
    Mask128 all_rem{
        (num_cells >= 64) ? ~0ULL : ((1ULL << num_cells) - 1ULL),
        (num_cells > 64) ? ((num_cells == 128) ? ~0ULL : ((1ULL << (num_cells - 64)) - 1ULL)) : 0ULL
    };
    array<int, cap> chosen{};
    return cover_dfs(k + 1, num_cells, after, use, all_rem, chosen, 0);
}

bool columns_feasible(int k_placed, Bits& full_cols, Bits& forced_cols,
                      array<Bits, cap>& forbid_both, array<Bits, cap>& forbid_neither) {
    int left = n - k_placed;
    full_cols = 0;
    forced_cols = 0;
    for (int j = 0; j < n; j++) {
        forbid_both[j] = 0;
        forbid_neither[j] = 0;
    }
    for (int j = 0; j < n; j++) {
        int x = popcount(columns[j]);
        if (x > d || x + left < d) return false;
        if (x == d) full_cols |= (1u << j);
        if (x + left == d) forced_cols |= (1u << j);
        for (int l = 0; l < j; l++) {
            int ones = popcount(columns[l] & columns[j]);
            int zeros = k_placed - popcount(columns[j] | columns[l]);
            if (ones > q_half || zeros > max_zeros) return false;
            if (ones == q_half) forbid_both[j] |= (1u << l);
            if (zeros == max_zeros) forbid_neither[j] |= (1u << l);
        }
    }
    return true;
}

bool enumerate(int k, const vector<Bits>& candidates, const vector<Matching>& ms) {
    visits[k]++;
    vector<Matching> after;
    vector<Bits> next;
    int rem = n - 1 - k;

    for (Bits x : candidates) {
        if (standard(x, k) != x) continue;
        edges[k] = x;
        if (k == 1 && popcount(x & edges[0]) != threshold) continue;

        auto oldloss = loss;
        bool ok = true;
        loss[k] = 0;
        for (int i = 0; i < k; i++) {
            int t = popcount(x & edges[i]);
            int dl = q_half - t;
            loss[k] += dl;
            loss[i] += dl;
            if (loss[i] > deficiency || t < threshold || 2 * t > d) ok = false;
        }
        if (loss[k] > deficiency || !ok) { loss = oldloss; continue; }
        // Each remaining row can add at most (q_half - threshold) to loss[i].
        for (int i = 0; i <= k; i++) {
            if (loss[i] + rem * (q_half - threshold) < deficiency) { ok = false; break; }
        }
        if (!ok) { loss = oldloss; continue; }

        for (Bits y = x; y; y &= y - 1) columns[countr_zero(y)] |= 1u << k;
        Bits full_cols = 0, forced_cols = 0;
        array<Bits, cap> forbid_both{}, forbid_neither{};

        if (columns_feasible(k + 1, full_cols, forced_cols, forbid_both, forbid_neither)) {
            bool can_proceed = true;
            if (k + 1 < n) {
                next.clear();
                // Precompute pairwise intersections edges[i] & x for triple pruning
                Bits pair_ix[cap];
                for (int i = 0; i < k; i++) pair_ix[i] = edges[i] & x;

                int avail_col[cap]{};
                int loss_hist[cap][4]{}; // q_half <= 3 for d <= 6

                for (Bits y : candidates) {
                    if (y & full_cols) continue;
                    if ((y & forced_cols) != forced_cols) continue;
                    int tk = popcount(x & y);
                    if (tk < threshold || 2 * tk > d) continue;
                    if (q_half - tk + loss[k] > deficiency) continue;
                    if (k >= 2 && standard(y, k) < x) continue;

                    // Check saturated column pairs
                    bool col_ok = true;
                    for (int j = 0; j < n; j++) {
                        if (forbid_both[j] && ((y >> j) & 1u) && (y & forbid_both[j])) {
                            col_ok = false; break;
                        }
                        if (forbid_neither[j] && !((y >> j) & 1u) && ((~y) & forbid_neither[j])) {
                            col_ok = false; break;
                        }
                    }
                    if (!col_ok) continue;

                    // Check earlier rows: loss upper bound and triple overlap <= d/3
                    bool row_ok = true;
                    int dls[cap];
                    dls[k] = q_half - tk;
                    for (int i = 0; i < k; i++) {
                        if (3 * popcount(pair_ix[i] & y) > d) { row_ok = false; break; }
                        int ti = popcount(edges[i] & y);
                        int dli = q_half - ti;
                        if (loss[i] + dli > deficiency) { row_ok = false; break; }
                        dls[i] = dli;
                    }
                    if (!row_ok) continue;

                    next.push_back(y);
                    for (Bits m = y; m; m &= m - 1) avail_col[countr_zero(m)]++;
                    for (int i = 0; i <= k; i++) loss_hist[i][dls[i]]++;
                }

                if (int(next.size()) < rem) can_proceed = false;
                if (can_proceed) {
                    for (int j = 0; j < n; j++) {
                        if (popcount(columns[j]) + avail_col[j] < d) { can_proceed = false; break; }
                    }
                }
                if (can_proceed) {
                    // Check exact loss reachability for each placed row i <= k
                    for (int i = 0; i <= k; i++) {
                        int need = deficiency - loss[i];
                        int max_s = 0, take = rem;
                        for (int v = q_half - threshold; v >= 0 && take > 0; v--) {
                            int c = min(take, loss_hist[i][v]);
                            max_s += c * v;
                            take -= c;
                        }
                        if (max_s < need) { can_proceed = false; break; }
                        int min_s = 0; take = rem;
                        for (int v = 0; v <= q_half - threshold && take > 0; v++) {
                            int c = min(take, loss_hist[i][v]);
                            min_s += c * v;
                            take -= c;
                        }
                        if (min_s > need) { can_proceed = false; break; }
                    }
                }
            }

            if (can_proceed && extend_colors(k, full_cols, ms, after)) {
                extensions[k + 1]++;
                if (k + 1 == n) return true;
                auto& finer = blocks[k + 1];
                finer.clear();
                for (Bits b : blocks[k]) {
                    if (b & x) finer.push_back(b & x);
                    if (b & ~x) finer.push_back(b & ~x);
                }
                if (enumerate(k + 1, next, after)) return true;
            }
        }
        loss = oldloss;
        for (Bits y = x; y; y &= y - 1) columns[countr_zero(y)] ^= 1u << k;
    }
    return false;
}

int main(int argc, char** argv) {
    if (argc < 3 || argc > 5) {
        cerr << "usage: check_degree_six_fast d n [min_thr [max_thr]]\n";
        return 2;
    }
    d = atoi(argv[1]);
    n = atoi(argv[2]);
    if (d < 2 || d > 6 || n < 2 * d - 1 || n > cap) return 2;
    q_half = d / 2;
    deficiency = (n - 1) * q_half - d * (d - 1);
    holes = n - 2 * d + 1;
    max_zeros = n - 2 * d + q_half;
    int max_thr = d * (d - 1) / (n - 1);
    int thr_lo = (argc >= 4) ? atoi(argv[3]) : 0;
    int thr_hi = (argc >= 5) ? atoi(argv[4]) : max_thr;

    started = chrono::steady_clock::now();
    blocks[0] = {(1u << n) - 1};
    vector<Bits> all;
    for (Bits x = 0; x < (1u << n); x++) if (popcount(x) == d) all.push_back(x);

    bool found = false;
    for (threshold = thr_lo; threshold <= thr_hi && !found; threshold++) {
        visits.fill(0);
        extensions.fill(0);
        columns.fill(0);
        edges.fill(0);
        loss.fill(0);
        Matching empty_m{};
        found = enumerate(0, all, vector<Matching>{empty_m});
        cout << "d " << d << " n " << n << " min " << threshold << " extend";
        for (int k = 1; k <= n; k++) cout << ' ' << extensions[k];
        cout << " seconds "
             << chrono::duration<double>(chrono::steady_clock::now() - started).count()
             << '\n' << flush;
    }
    cout << (found ? "exists" : "impossible") << endl;
}
