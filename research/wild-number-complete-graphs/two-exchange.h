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
#elif TWO_EXCHANGE == 3
// Double the penalty for the most frequent failure. The net threshold
// after subtracting twice the cap is 74 in all four cases.
constexpr Row repeated_rows[6] = {
    {}, {},
    {{214, 144, 216, 216, 0}, 7920, 18},
    {{359, 73, 251, 312, -35}, 8928, 25},
    {{455, 54, 322, 351, -28}, 9648, 30},
    {{540, 12, 340, 393, -29}, 9936, 32}
};
int extra_hit(int k, int d) {
    return 2 * std::max(0, d - repeated_rows[k].t);
}
int extra_failed(int, int) { return 0; }
const Row &all_row(int k) { return repeated_rows[k]; }
int normalization(int k) { return all_row(k).norm - 2 * unit * all_row(k).t; }
#else
#error "Expected TWO_EXCHANGE=1, 2 or 3."
#endif
