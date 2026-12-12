// The exceptional 4+2 word. Input is supplied by wing_rank.py.
#include <array>
#include <algorithm>
#include <iostream>
#include <vector>
#include "contact_cover.hpp"

int main() {
    int n;
    std::cin >> n;
    std::vector<std::array<int,48>> shapes(n);
    for (auto& s : shapes) for (int& x : s) std::cin >> x;
    int charts = 0;
    long long count = 0;
    // Demands for labels, cross pairs, marked contacts, sign counts,
    // the eight three-site multiplicities and two signed differences.
    using Cover = ContactCover<370, 17, 312>;
    while (std::cin >> n) {
        ++charts;
        Cover c;
        for (int i = 0; i < 312; ++i) std::cin >> c.need[i];
        for (int i = 360; i < 370; ++i) std::cin >> c.need[i];
        for (int i = 0; i < n; ++i) {
            Cover::Option opt{};
            std::cin >> opt.size;
            if (opt.size < 1 || opt.size > 17) return 2;
            for (int k = 0; k < opt.size; ++k) {
                if (!(std::cin >> opt.rows[k]) || opt.rows[k] < 0 || opt.rows[k] >= 370) return 2;
            }
            c.add(opt);
        }
        for (const auto& s : shapes) {
            std::copy(s.begin(), s.end(), c.need.begin()+312);
            if (c.run()) return 1;
            c.undo(0);
            ++count;
        }
    }
    std::cout << charts << " " << count << "\n";
}
