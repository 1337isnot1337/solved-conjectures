// Search for perfect B-colorings. See DEGREE-SIX.md for the search proof.
// g++ -std=c++20 -O3 -march=native check_degree_six.cpp -o check_degree_six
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
using Word = array<Bits,cap>;
int n, d, threshold, deficiency, holes;
Word edges, columns, loss;
array<uint64_t,cap+1> visits, extensions;
vector<Bits> blocks[cap+1];
chrono::steady_clock::time_point started;

struct Matching {
    Word targets{};
    Bits used = 0;
    array<int,cap> misses{};
};

// Within every group of columns with the same earlier entries put ones first.
// We read from most to least significant bit.
Bits standard(Bits x, int k) {
    if (!k) return ((1u<<d)-1) << (n-d);
    Bits out=0;
    for (Bits group : blocks[k]) {
        int wt = popcount(group & x);
        out |= ((1u << wt)-1) << (bit_width(group)-wt);
    }
    return out;
}

void report(const vector<Matching>& ms, const array<int,cap>& chosen) {
    cout << "witness d=" << d << " n=" << n << '\n';
    for (int i=0;i<n;i++) {
        for (int z=0;z<d;z++) cout << countr_zero(ms[chosen[z]].targets[i]) << ' ';
        cout << '\n';
    }
}

bool cover(int k, const vector<Matching>& ms, const vector<int>& use,
           Word& residual, array<int,cap>& chosen, int depth) {
    if (depth==d) {
        if (k==n) report(ms,chosen);
        return true;
    }
    if (int(use.size())<d-depth) return false;
    // Partition all k*d cells into d partial matchings. Select a rare cell.
    int counts[cap][cap]{};
    for (int id: use)
        for (int i=0;i<k;i++) counts[i][countr_zero(ms[id].targets[i])]++;
    int least=int(use.size())+1, row=0;
    Bits cell=0;
    for (int i=0;i<k;i++) {
        for (Bits mask=residual[i];mask;mask&=mask-1) {
            int cnt=counts[i][countr_zero(mask)];
            if (cnt<least) {
                least=cnt; row=i; cell=mask&-mask;
            }
        }
    }
    if (least==0) return false;
    assert(cell!=0);
    vector<int> next;
    for (int id: use) if (ms[id].targets[row]==cell) {
        chosen[depth]=id;
        Word remaining=residual;
        for (int i=0;i<k;i++) remaining[i] ^= ms[id].targets[i];
        next.clear();
        for (int z: use) {
            int i=0;
            while (i<k && (ms[z].targets[i] & remaining[i])) i++;
            if (i==k) next.push_back(z);
        }
        if (cover(k,ms,next,remaining,chosen,depth+1)) return true;
    }
    return false;
}

bool extend_colors(int k, const vector<Matching>& before, vector<Matching>& after) {
    Bits x=edges[k];
    array<int,cap> overlaps{};
    vector<array<Bits,3>> tight;
    for (int i=0;i<k;i++) {
        overlaps[i]=popcount(edges[i]&x);
        for (int j=0;j<i;j++) {
            Bits common=edges[i]&edges[j]&x;
            int count=popcount(common);
            if (3*count>d) return false;
            if (3*count==d) tight.push_back({unsigned(i),unsigned(j),common});
        }
    }
    Word possible{};
    after.clear();
    for (const auto& m: before) {
        Bits allowed=x & ~m.used;
        for (int i=0;i<k && allowed;i++) {
            if (m.targets[i] & x) allowed &= ~edges[i];
            else if (2*overlaps[i]==d || m.misses[i]==holes) allowed &= edges[i];
        }
        for (auto [i,j,y] : tight)
            if (!((m.targets[i]|m.targets[j])&y)) allowed &= y;
        for (;allowed;allowed&=allowed-1) {
            Bits y=allowed&-allowed;
            Matching q=m;
            q.targets[k]=y;
            q.used|=y;
            for (int i=0;i<k;i++) {
                if (!(m.targets[i]&x) && !(y&edges[i])) {
                    q.misses[i]++;
                    q.misses[k]++;
                }
            }
            if (q.misses[k]>holes) continue;
            for (int i=0;i<=k;i++) possible[i]|=q.targets[i];
            after.push_back(q);
        }
    }
    if (int(after.size()) < d) return false;
    for (int i=0;i<=k;i++) if (possible[i]!=edges[i]) return false;
    if (k+1<5 && k+1<n) return true;
    vector<int> use;
    for (int i=0;i<int(after.size());i++) use.push_back(i);
    array<int,cap> chosen{};
    Word residual=edges;
    return cover(k+1,after,use,residual,chosen,0);
}

bool columns_feasible(int k) {
    int left=n-k;
    for (int j=0;j<n;j++) {
        int x=popcount(columns[j]);
        if (x>d || x+left<d) return false;
        for (int l=0;l<j;l++) {
            int ones=popcount(columns[l]&columns[j]);
            int zeros=k-popcount(columns[j]|columns[l]);
            if (ones>d/2 || zeros>n-2*d+d/2) return false;
        }
    }
    return true;
}

// candidates are not quotiented by column permutations. Keep all legal
// sets so that a later row may split a group left tied by an earlier row.
bool enumerate(int k, const vector<Bits>& candidates, const vector<Matching>& ms) {
    visits[k]++;
    vector<Matching> after;
    vector<Bits> next;
    for (Bits x : candidates) {
        if (standard(x,k)!=x) continue;
        edges[k]=x;
        if (k==1 && popcount(x&edges[0])!=threshold) continue;
        Word oldloss=loss;
        bool ok=true;
        loss[k]=0;
        for (int i=0;i<k;i++) {
            int t=popcount(x&edges[i]);
            loss[k]+=d/2-t;
            loss[i]+=d/2-t;
            if (int(loss[i])>deficiency || t<threshold || 2*t>d) ok=false;
        }
        if (int(loss[k])>deficiency || !ok) {loss=oldloss;continue;}
        for (Bits y=x;y;y&=y-1) columns[countr_zero(y)] |= 1u<<k;
        if (columns_feasible(k+1) && extend_colors(k,ms,after)) {
            extensions[k+1]++;
            if (k+1==n) return true;
            auto& finer=blocks[k+1];
            finer.clear();
            for (Bits b : blocks[k]) {
                if (b&x) finer.push_back(b&x);
                if (b&~x) finer.push_back(b&~x);
            }
            next.clear();
            for (Bits y : candidates) {
                int t=popcount(x&y);
                if (t<threshold || 2*t>d) continue;
                if (d/2-t+int(loss[k])>deficiency) continue;
                // After fixing a pair of minimum intersection, choose the least
                // standardized row among all the rows still to be placed.
                if (k>=2 && standard(y,k)<x) continue;
                next.push_back(y);
            }
            if (int(next.size())>=n-k-1 && enumerate(k+1,next,after)) return true;
        }
        loss=oldloss;
        for (Bits y=x;y;y&=y-1) columns[countr_zero(y)] ^= 1u<<k;
    }
    return false;
}

int main(int argc,char** argv) {
    if (argc!=3) {cerr << "usage: check_degree_six d n\n";return 2;}
    d=atoi(argv[1]); n=atoi(argv[2]);
    if (d<2 || d>6 || n<2*d-1 || n>cap) return 2;
    started=chrono::steady_clock::now();
    deficiency=(n-1)*(d/2)-d*(d-1);
    holes=n-2*d+1;
    blocks[0]={ (1u<<n)-1 };
    vector<Bits> all;
    for (Bits x=0;x<(1u<<n);x++) if (popcount(x)==d) all.push_back(x);
    bool found=false;
    for (threshold=0;threshold<=d*(d-1)/(n-1) && !found;threshold++) {
        visits.fill(0); extensions.fill(0);
        found=enumerate(0,all,vector<Matching>(1));
        cout << "d " << d << " n " << n << " min " << threshold << " extend";
        for (int k=1;k<=n;k++) cout << ' ' << extensions[k];
        cout << " seconds " << chrono::duration<double>(chrono::steady_clock::now()-started).count() << '\n' << flush;
    }
    cout << (found?"exists":"impossible") << endl;
}
