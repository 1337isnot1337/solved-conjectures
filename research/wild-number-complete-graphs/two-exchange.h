// Alternative All tests in the order-33 marked enumeration. See two-exchange.md.
// Include after repair.cpp's table. The normalization is printed alongside the counts.
#ifndef COST_ONE
#error "Compile cost-one.cpp to use the marked enumeration."
#endif

#if TWO_EXCHANGE == 1
// For one protected colour. The last column caps the loss from that colour.
constexpr Row protected_rows[6] = {
    {}, {},
    {{216, 144, 216, 252, 36}, 6408, 20},
    {{360, 84, 252, 324, -24}, 7752, 26},
    {{458, 46, 329, 375, -26}, 8799, 30},
    {{576, 0, 360, 396, -36}, 9036, 32}
};
int extra_hit(int k, int d) {
    return std::max(0, d - protected_rows[k].t);
}
int extra_failed(int, int) { return 0; }
const Row &all_row(int k) { return protected_rows[k]; }
int normalization(int k) { return all_row(k).norm - unit * all_row(k).t; }
#elif TWO_EXCHANGE == 2
// Simultaneous thresholds for a single failure and for one or two protected colours.
constexpr int cap[] = {0, 0, 26, 37, 43, 46};
int extra_hit(int k, int d) {
    return 2 * std::max(0, d - cap[k]);
}
int extra_failed(int k, int repairs) {
    int target = std::max(100 + 2 * cap[k], 36 + 4 * cap[k]);
    return std::max(0, target - 9 - repairs);
}
const Row &all_row(int k) { return table[All][k]; }
int normalization(int k) { return all_row(k).norm; }
#elif TWO_EXCHANGE == 3 || TWO_EXCHANGE == 5
// Protect one or two earlier failures on a walk entirely inside E.
// The last column caps the number of hits that do not isolate a triple.
#if TWO_EXCHANGE == 3
constexpr int protect = 1;
constexpr Row repeated_rows[6] = {
    {}, {},
    {{216, 72, 192, 216, 12}, 8064, 17},
    {{336, 48, 234, 313, -13}, 8928, 23},
    {{456, 24, 312, 360, -24}, 9504, 27},
    {{516, 12, 348, 384, -24}, 9936, 30}
};
#else
constexpr int protect = 2;
constexpr Row repeated_rows[6] = {
    {}, {},
    {{147, 93, 191, 204, -2}, 10944, 13},
    {{282, 48, 219, 288, -21}, 12384, 18},
    {{371, 24, 295, 332, -20}, 13248, 21},
    {{419, 7, 327, 362, -17}, 13824, 23}
};
#endif
int extra_hit(int k, int internal) {
    return 2 * std::max(0, internal - repeated_rows[k].t);
}
int extra_failed(int, int) { return 0; }
const Row &all_row(int k) { return repeated_rows[k]; }
int normalization(int k) { return all_row(k).norm - 2 * unit * protect * all_row(k).t; }
#elif TWO_EXCHANGE == 4
// Charge the excess above four crossings isolating a triple per colour.
int extra_hit(int, int isolated) {
    return std::max(0, isolated - 4);
}
int extra_failed(int, int) { return 0; }
const Row &all_row(int k) { return table[All][k]; }
int normalization(int k) { return all_row(k).norm; }
#elif TWO_EXCHANGE == 6
// Extend any of seven cost-one moves to four. In the one-label
// case, keep at least 51 choices after the second move.
constexpr Row packed_rows[6] = {
    {}, {},
    {{288, 96, 216, 240, 0}, 4584, 25},
    {{384, 96, 264, 336, -24}, 6456, 31},
    {{504, 72, 348, 384, -36}, 6984, 36},
    {{576, 0, 372, 408, -24}, 7020, 38}
};
const Row &all_row(int k) { return packed_rows[k]; }
int extra_hit(int k, int d) { return 2 * std::max(0, d - all_row(k).t); }
int extra_failed(int k, int repairs) {
    const int u = all_row(k).t;
    assert(u >= 25);
    return std::max(0, std::max(100 + 2*u, 1 + 6*u) - 7 - repairs);
}
int normalization(int k) { return all_row(k).norm; }
#elif TWO_EXCHANGE == 7
// Use all three units on a repair. No separate cost-one requirement.
constexpr Row packed_rows[6] = {
    {}, {},
    {{288, 108, 216, 252, 0}, 14868, 15},
    {{360, 72, 288, 360, 0}, 20232, 20},
    {{504, 36, 360, 396, -36}, 23760, 24},
    {{576, 0, 396, 432, -36}, 24768, 25}
};
const Row &all_row(int k) { return packed_rows[k]; }
int extra_hit(int k, int d) { return 2 * std::max(0, d - all_row(k).t); }
int extra_failed(int, int repairs) { return -repairs; }
int normalization(int k) { return all_row(k).norm - 8 * unit * all_row(k).t; }
#else
#error "Expected TWO_EXCHANGE in 1 through 7."
#endif
