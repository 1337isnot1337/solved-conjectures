// Supply the pinned forest library on the compiler's include path.
#define WILD_NUMBER_GROUPED_REGIONS
#include "forest_bounds.hpp"

static Int incidence(Int m) { return 79*m - 9990; }

int main() {
    const auto tab = readTables(37, 7);
    const auto cycles = census(37);
    for (Int b = 666; b >= 222; b -= 10) {
        const Int a = max(Int(222), b-9);
        const Range dup = {0, 3330};
        const Range loss = {ceilDiv(incidence(a), 2), 33300+incidence(b)};
        const Range near = {loss.lo, ceilDiv(incidence(b), 2)+9600};
        const Range spoiled = {ceilDiv(incidence(a), 10), incidence(b)};
        Model frame(37, {a, b}, dup, loss, spoiled, 48, tab, cycles, 7);
        Model local(37, {a, b}, dup, near, spoiled, 48, tab, cycles, 7);
        for (Int m = b; m >= a; --m) {
            const Int I = incidence(m), start = ceilDiv(I, 2), end = I+33300;
            Int low = unit, at = -1, boxes = 0;
            for (Int lo = start; lo <= end;) {
                const Int step = lo <= near.hi ? 64 : 192;
                const Int hi = min(lo <= near.hi ? near.hi : end, lo+step-1);
                const Int d = min({Int(3330), (hi-ceilDiv(I, 10))/10, (2*hi-I)/11});
                auto &model = lo <= near.hi ? local : frame;
                const Range box = model.shortAvoidance(m, {0, d}, {lo, hi}, true);
                if (box.lo < low) {
                    low = box.lo;
                    at = lo;
                }
                ++boxes;
                lo = hi+1;
            }
            cout << m << " " << low << " " << at << " " << boxes << endl;
        }
    }
}
