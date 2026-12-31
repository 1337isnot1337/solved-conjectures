// Additional restrictions in the avoidance recurrence. See three-colours.md.
struct Event {
    int p; // ordered distinct pairs of triples sharing two points
    I u;   // avoidance upper bound in units of 1/scale
};
std::vector<Event> labels_by_size[34][529];
bool improved = false;

I path_lower(int q, int h, int r, int s) {
    // Upper bounds on the prefix sums of the decreasing vertex degrees.
    int t = min({528 - m, labels(q) - h, 2 * h}), u = max(0, 3 * (q - 17));
    I A = 0;
    int last = 0;
    for (int i = 1; i <= q; ++i) {
        int j = q - i;
        int least = max(r * j, u * j - min({3 * t, t + j * (j - 1), 32 * j}));
        int cap = min({3 * h, i * s, 3 * h - least});
        A += 1LL * (cap - last) * (cap - last);
        last = cap;
    }
    A = min(A, 1LL * (r + s) * 3 * h - q * r * s);
    return h * (h - 1) - down((q - 6) * (q - 1) * A + 18LL * h * h, (q - 2) * (q - 1));
}

void path_store(int q, int h, I lo, I hi, const Hull &f) {
    auto &points = labels_by_size[q][h];
    if (h == 0) {
        points.push_back({0, scale});
        return;
    }
    int d = pairs(q - 1);
    // Lower bound on the sum of squares, accounting for the mandatory mate.
    int w = 3 * h / q, rem = 3 * h - q * w;
    I A = (q - rem) * w * w + rem * (w + 1) * (w + 1);
    if (q % 2 && 3 * h < q * (q / 2)) {
        w = (3 * h - q / 2) / (q - 1);
        rem = 3 * h - q / 2 - w * (q - 1);
        A = (q / 2) * (q / 2) + (q - 1 - rem) * w * w + rem * (w + 1) * (w + 1);
    }
    for (int v = 0; v <= 6 * h; v += 2) {
        I mx = min(hi, h * (h + 2) + v - A);
        if (mx < lo) continue;
        I opt = f.minimum(lo, mx, h);
        if (opt == inf) continue;
        I val = min(scale, up(scale * d - h * opt, d));
        assert(val >= 0);
        // Upper convex envelope of (overlap, avoidance).
        while (points.size() >= 2) {
            auto a = points[points.size() - 2], b = points.back();
            if ((b.u - a.u) * (v - b.p) > (val - b.u) * (b.p - a.p)) break;
            points.pop_back();
        }
        points.push_back({v, val});
        if (mx >= hi) break;
    }
}
