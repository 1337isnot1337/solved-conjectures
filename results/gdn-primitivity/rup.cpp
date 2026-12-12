// A forward reverse-unit-propagation checker. No deletions or preprocessing.
// Input: variable count, base clause count, then zero-terminated clauses.
// Every clause after the base must follow by RUP. Accept only on conflict.
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using Clause = vector<int>;

class Clauses {
    vector<int> values, trail;
    vector<vector<size_t>> watched;
    vector<Clause> db;
    int n;
    size_t head = 0;

    // Shift a signed literal by n to index arrays directly.
    int value(int l) const { return values[n+l]; }

    bool assign(int l) {
        if (value(l)) return value(l) == 1;
        values[n+l] = 1;
        values[n-l] = -1;
        trail.push_back(l);
        return true;
    }

    bool propagate() {
        while (head < trail.size()) {
            int l = -trail[head++];  // a newly false literal
            auto &ids = watched[n+l];
            for (size_t j = 0; j < ids.size();) {
                auto &c = db[ids[j]];
                if (c[0] == l) swap(c[0], c[1]);
                if (c[1] != l) throw logic_error("bad watch");
                if (value(c[0]) != 1) {
                    size_t k = 2;
                    while (k < c.size() && value(c[k]) == -1) ++k;
                    if (k == c.size()) {
                        // All except c[0] are false, so c[0] is forced.
                        if (!assign(c[0])) return false;
                    } else {
                        swap(c[1], c[k]);
                        watched[n+c[1]].push_back(ids[j]);
                        ids[j] = ids.back();
                        ids.pop_back();
                        continue;
                    }
                }
                ++j;
            }
        }
        return true;
    }

    bool redundant(const Clause &c) {
        const size_t keep = trail.size();
        bool ok = true;
        for (int l : c) if (!assign(-l)) { ok = false; break; }
        if (ok) ok = propagate();
        while (trail.size() > keep) {
            int l = trail.back();
            values[n+l] = values[n-l] = 0;
            trail.pop_back();
        }
        head = keep;
        return !ok;
    }

public:
    explicit Clauses(int variables)
        : values(2*variables+1), watched(2*variables+1), n(variables) {}

    bool add(Clause c, bool base) {
        if (!base && !redundant(c)) throw runtime_error("failed RUP check");
        // Remove only literals false at the permanent level.
        for (int l : c) if (value(l) == 1) return true;
        c.erase(remove_if(c.begin(), c.end(),
                          [&](int l){ return value(l) == -1; }), c.end());
        sort(c.begin(), c.end());
        c.erase(unique(c.begin(), c.end()), c.end());
        if (c.empty()) return false;
        if (c.size() == 1) return assign(c[0]) && propagate();
        watched[n+c[0]].push_back(db.size());
        watched[n+c[1]].push_back(db.size());
        db.push_back(move(c));
        return true;
    }
};

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int n, base;
    if (!(cin >> n >> base) || n < 1 || n > 10000000 || base < 0) return 1;
    Clauses db(n);
    for (size_t i = 1;; ++i) {
        Clause c;
        int l;
        do {
            if (!(cin >> l) || l < -n || l > n) {
                cerr << "Missing conflict or malformed input at clause " << i << '\n';
                return 1;
            }
            if (l) c.push_back(l);
        } while (l);
        try {
            if (!db.add(move(c), i <= size_t(base))) {
                cout << "Contradiction at clause " << i << '\n';
                return 0;
            }
        } catch (const exception &e) {
            cerr << e.what() << " at clause " << i << '\n';
            return 1;
        }
    }
}
