// Direct audit of 4 equally spaced marks, with no symmetry reduction and no calls to the
// original solvers.
#include <array>
#include <cstdint>
#include <cstdio>
#include <numeric>
struct Point {
    int x, y;
};
constexpr Point moves[] = {{1, 0}, {0, 1}, {-1, 0}, {0, -1}};
std::array<Point, 4> mark;
bool seen[33][33]{};
std::uint64_t counts[5]{};
bool on_line(Point a, Point b, Point c) {
    return (b.x - a.x) * (c.y - a.y) - (c.x - a.x) * (b.y - a.y) == 0;
}
void visit(int step, Point p) {
    if (step > 0 && step % 4 == 0)
        mark[step / 4 - 1] = p;
    if (step == 16) {
        const auto [a, b, c, d] = mark;
        const bool abc = on_line(a, b, c), abd = on_line(a, b, d);
        const int score = (abc && abd)                                           ? 4
                          : (abc || abd || on_line(a, c, d) || on_line(b, c, d)) ? 3
                                                                                 : 2;
        ++counts[score];
        return;
    }
    for (Point d : moves) {
        const Point q{p.x + d.x, p.y + d.y};
        bool &used = seen[16 + q.x][16 + q.y];
        if (used)
            continue;
        used = true;
        visit(step + 1, q);
        used = false;
    }
}
int main() {
    seen[16][16] = true;
    visit(0, {0, 0});
    std::uint64_t n = 0, num = 0;
    for (int i = 2; i <= 4; ++i) {
        n += counts[i];
        num += i * counts[i];
        std::printf("%d %llu\n", i, (unsigned long long)counts[i]);
    }
    auto g = std::gcd(num, n);
    std::printf("total %llu, mean %llu/%llu\n", (unsigned long long)n,
                (unsigned long long)(num / g), (unsigned long long)(n / g));
    return !(counts[2] == 11671472 && counts[3] == 5333360 && counts[4] == 240500 &&
             n == 17245332 && num / g == 1119584 && n / g == 479037);
}
