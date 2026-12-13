// Enumerate cross blocks in a 75-row completion. See ROWS.md for the bounds.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>

using namespace std;
using ll = long long;
constexpr int n = 12;
constexpr ll scale = 65536;

struct Row {
    array<int, n> a{};
    int diagonal;
};
vector<Row> rows;
int gram[250][250], selection[n], used[n];
ll column[n], paired[n], pivot[n][n];

int product(const Row& a, const Row& b) {
    int t = 0;
    for (int j = 0; j < n; ++j)
        t += a.a[j] * (64*b.a[j^1] - 144*b.a[j]);
    return t;
}

// Retain every PSD input. Inflate by 12 I after each rounded Schur complement.
bool possible(int r, int index) {
    ll q = scale * (n*rows[index].diagonal - 125);
    for (int i = 0; i < r; ++i) {
        int entry = gram[index][selection[i]] + ((i^1) == r ? 260 : 0);
        ll t = scale * (n*entry - 125);
        for (int k = 0; k < i; ++k)
            t -= pivot[r][k]*pivot[i][k]/pivot[k][k];
        if (t < -300000000 || t > 300000000)
            return false;
        pivot[r][i] = t;
        q += n - t*t/pivot[i][i];
        if (q <= 0)
            return false;
    }
    pivot[r][r] = q;
    return q > 0;
}

bool ordered() {
    for (int j = 0; j < n; j += 2) {
        if (column[j] < column[j+1]) return false;
        if (j && paired[j-2] < paired[j]) return false;
    }
    return true;
}

void extend(int r) {
    if (r == n) {
        for (int i : selection)
            for (int t : rows[i].a)
                putchar('0' + t);
        putchar('\n');
        return;
    }
    int start = r == 0 ? 0 : selection[(r&1) ? r-1 : r-2];
    for (int i = start; i < int(rows.size()); ++i) {
        if ((r&1) && r >= 3 && selection[r-1] == selection[r-3]
                && i < selection[r-2]) continue;
        const auto& a = rows[i].a;
        int j = 0;
        for (; j < n; ++j) {
            int count = used[j] + a[j];
            if (count > 3 || count + 2*(n-1-r) < 3) break;
        }
        if (j < n) continue;
        for (j = 0; j < n; ++j) column[j] = 4*column[j] + a[j];
        for (j = 0; j < n; j += 2)
            paired[j] = 16*paired[j] + 4*a[j] + a[j+1];
        if (ordered() && possible(r, i)) {
            selection[r] = i;
            for (j = 0; j < n; ++j) used[j] += a[j];
            extend(r+1);
            for (j = 0; j < n; ++j) used[j] -= a[j];
        }
        for (j = 0; j < n; ++j) column[j] /= 4;
        for (j = 0; j < n; j += 2) paired[j] /= 16;
    }
}

int main() {
    for (int i = 0; i < n; ++i)
        for (int j = i; j < n; ++j)
            for (int k = j; k < n; ++k) {
                Row v;
                v.a[i]++;
                v.a[j]++;
                v.a[k]++;
                v.diagonal = 585 + product(v, v);
                if (v.diagonal < 0) continue;
                assert(v.diagonal <= 281 && v.a[i] <= 2);
                rows.push_back(v);
            }
    sort(rows.begin(), rows.end(), [](const Row& a, const Row& b) {
        return a.a > b.a;
    });
    assert(rows.size() <= 250);
    for (int i = 0; i < int(rows.size()); ++i)
        for (int j = 0; j < int(rows.size()); ++j)
            gram[i][j] = product(rows[i], rows[j]);
    extend(0);
    return ferror(stdout);
}
