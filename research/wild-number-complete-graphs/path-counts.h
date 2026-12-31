// Compiled from cost-one.cpp with -DPATH_COUNTS.
namespace starting {
struct Moments {
    I n, first, second, overlap;
};

// Total h and upper bounds on the totals of h^2 and v over labelled supports.
Moments stats(int k) {
    int q = 3 * k, b = q / 2;
    I n = 33 * choose(16, b), first = 0;
    for (int u = 0; u <= 1; ++u) for (int i = 0; i <= 1; ++i) {
        int d = 3 - u - i;
        int f = u && i ? 528 : (!u && !i ? 27 * m + 528 : 3 * m - 528);
        if (!u || k % 2) first += f * choose(16 - d, b - d);
    }
    I bound = 0;
    for (int r = 2; r <= 4; ++r) for (int t = 0; r + 2 * t <= 6; ++t) {
        I v = (23 + r + t) * choose(12, b - 4) + (6 - r - 2 * t) * choose(13, b - 3)
              + t * choose(14, b - 2);
        if (k % 2) v += (4 - r) * choose(13, b - 3) + r * choose(14, b - 2);
        bound = max(bound, v);
    }
    return {n, first, second_bound(k, first), (9 * m - 1584) * bound};
}

constexpr I R = 10000000000LL;
I upper_path(int k, const I *w) {
    // Price order x, y, x^2, y^2, v(y), v(x). Prices are in units of 1/R.
    int q = 3 * k, p = 33 - q;
    auto x = stats(k), y = stats(11 - k);
    assert(x.n == y.n && w[2] >= 0 && w[3] >= 0 && w[4] >= 0 && w[5] >= 0);
    assert(q >= 12 || w[5] == 0);
    int hi = labels(q), lo = hi - (528 - m);
    I peak = -inf;
    for (int i = 0; i <= pairs(q); ++i) {
        auto &a = labels_by_size[q][i];
        if (a.empty()) continue;
        for (int j = max(0, lo - i); j <= min(pairs(p), hi - i); ++j) {
            auto &b = labels_by_size[p][j];
            if (b.empty()) continue;
            I rest = i * (w[0] + w[2] * i) + j * (w[1] + w[3] * j);
            for (Event u : a) for (Event v : b)
                peak = max(peak, up(u.u * v.u, 1000000) - rest - u.p * w[5] - v.p * w[4]);
        }
    }
    assert(peak > -inf);
    I add = w[0] * x.first + w[1] * y.first + w[2] * x.second + w[3] * y.second
           + w[4] * y.overlap + w[5] * x.overlap;
    I bound = min(R, peak + up(add, x.n));
    assert(0 <= bound);
    return up(bound * x.n * choose(11, k), 100 * choose(33, q));
}

constexpr I prices[][4][6] = {
    {
        {-241654614, -44879912, 1888012, 64679, 43505, 0},
        {-112392866, -34921586, 919261, 53206, 49123, 0},
        {-113638154, -65147291, 868099, 192717, 93837, 1780756},
        {-84342123, -71119337, 463757, 303345, 220086, 582595},
    },
    {
        {-232433069, -50743006, 1448809, 74325, 38771, 0},
        {-89049811, -29354202, 118840, 32019, 50045, 0},
        {-109839941, -66954176, 792162, 196280, 89161, 1731266},
        {-86762479, -64485268, 488222, 248161, 202908, 564093},
    },
    {
        {-208651640, -34367033, 0, 37879, 37923, 0},
        {-88156172, -28894104, 86737, 30441, 50042, 0},
        {-108522931, -67479867, 763095, 197124, 88616, 1707090},
        {-84013455, -62917957, 455071, 233178, 195722, 563713},
    },
    {
        {-207900897, -32484921, 0, 33917, 37695, 0},
        {-87891034, -28104509, 74695, 28020, 50045, 0},
        {-106117611, -71089319, 721303, 210467, 88615, 1692512},
        {-62508550, -36632948, 134665, 0, 196890, 559832},
    },
    {
        {-205426931, -31648477, 0, 31513, 36666, 0},
        {-89420098, -18200767, 102717, 0, 50042, 0},
        {-96397060, -24478936, 428027, 0, 88615, 1661359},
        {-53889971, -34379285, 59476, 0, 192825, 533109},
    },
    {
        {-205248334, -36608614, 0, 40741, 35963, 0},
        {-89126107, -17906766, 102716, 0, 50042, 0},
        {-92039538, -23958193, 354247, 0, 88615, 1661359},
        {-50512275, -33011764, 34002, 0, 191277, 535355},
    },
    {
        {-203270550, -28960686, 0, 25929, 36073, 0},
        {-88837500, -17618429, 102716, 0, 50045, 0},
        {-87123279, -23866167, 261473, 0, 88615, 1661359},
        {-48747879, -31385146, 32688, 0, 191278, 535337},
    },
    {
        {-203766938, -14689197, 0, 0, 31443, 0},
        {-88571092, -17342016, 101719, 0, 49551, 0},
        {-84003639, -22839532, 221133, 0, 88450, 1661936},
        {-44545068, -30096707, 0, 0, 190637, 509212},
    },
    {
        {-203302062, -13633204, 0, 0, 35402, 0},
        {-88336280, -16866761, 104687, 0, 52803, 0},
        {-80048692, -22499136, 150007, 0, 90990, 1691834},
        {-42649378, -28822749, 0, 0, 193299, 533109},
    },
    {
        {-174335687, 13859587, 0, 0, 35795, 0},
        {-51573052, 19742755, 105005, 0, 52874, 0},
        {-26400695, 29418209, 126312, 0, 98680, 1674299},
        {18249649, 31596557, 0, 0, 196891, 543294},
    },
    {
        {-207648329, -37649452, 0, 43719, 36682, 0},
        {-102603819, -18471401, 608728, 0, 46319, 0},
        {-101604107, -24885543, 520344, 0, 88615, 1661359},
        {-58418848, -35304016, 97895, 0, 193465, 533110}
    },
};

void path_print() {
    for (m = 176; m <= 528; ++m) {
        I lo = disjoint_lower();
        improved = false;
        I old[6] = {};
        for (int k = 2; k <= 5; ++k) old[k] = cuts(k);
        improved = true;
        I z = avoid(33, 0, false, lo).value[m];
        assert(z >= 0 && z <= scale);
        for (int q = 6; q <= 27; q += 3) {
            for (auto &row : labels_by_size[q]) row.clear();
            auto t = avoid(q, 0, true, 0, true);
            if (q >= 12) continue;
            if (q == 6) t.last = min(t.last, 12);
            for (int h = t.first; h <= t.last; ++h)
                if (t.value[h] >= 0) labels_by_size[q][h].push_back({0, t.value[h]});
        }
        I initial = 2 * z;
        std::printf("%d %lld", m, z);
        for (int k = 2; k <= 5; ++k) {
            I best = old[k];
            for (auto &row : prices) best = min(best, upper_path(k, row[k - 2]));
            initial -= best;
            auto y = stats(11 - k);
            std::printf(" %lld %lld %lld %lld %lld", best, y.n, y.first, y.second, y.overlap);
        }
        std::printf(" %lld\n", initial);
    }
}
}

int main() { starting::path_print(); }
