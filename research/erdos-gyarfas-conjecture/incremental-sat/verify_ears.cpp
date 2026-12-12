// Read decompressed proof lines in preorder. Build with c++ -O2 -std=c++17.
#include <algorithm>
#include <charconv>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>

using namespace std;
using Graph = vector<vector<int>>;
using Ear = tuple<int,int,int>;
using Exclusion = tuple<int,int,int,int>;
int D, girth;
long long nodes, leaves, by_sibling;
size_t largest;

void require(bool condition) {
    if (!condition) {
        cerr << "Invalid proof near line " << nodes << '\n';
        exit(1);
    }
}

// Returns a copy with one new path or a fresh leaf at a.
Graph extend(Graph g, int a, int b, int k) {
    int n = int(g.size());
    require(0 <= a && a < n && 1 <= k && k <= D);
    if (b == -1) {
        require(k == 1);
        b = n;
        g.emplace_back();
    } else {
        require(a < b && b < n);
    }
    for (int j = 1; j <= k; ++j) {
        int next = b;
        if (j < k) {
            next = int(g.size());
            g.emplace_back();
        }
        require(a != next && find(g[a].begin(), g[a].end(), next) == g[a].end());
        g[a].push_back(next);
        g[next].push_back(a);
        a = next;
    }
    return g;
}

// Only vertices numbered at least first may be internal. accepted[i] specifies
// whether a path of exactly i edges suffices.
bool path(const Graph& g, int start, int end, int first,
          const vector<bool>& accepted) {
    vector<char> used(g.size(), false);
    auto visit = [&](auto& self, int a, int length) -> bool {
        if (a == end) return accepted[length];
        if (length+1 >= int(accepted.size())) return false;
        used[a] = true;
        for (int b : g[a]) {
            if ((b == end || b >= first) && !used[b] && self(self,b,length+1))
                return true;
        }
        used[a] = false;
        return false;
    };
    return visit(visit,start,0);
}

void prove(const Graph& g, vector<Exclusion>& excluded) {
    ++nodes;
    int n = int(g.size());
    largest = max(largest, g.size());
    string line, tag;
    require(bool(getline(cin,line)));
    istringstream input(line);
    require(bool(input >> tag));
    vector<Ear> children;
    for (string word; input >> word;) {
        istringstream triple(word);
        int a, b, k;
        char c, d;
        require(bool(triple >> a >> c >> b >> d >> k));
        require(c == ',' && d == ',' && triple.eof());
        children.emplace_back(a,b,k);
    }
    if (children.empty()) ++leaves;
    auto listed = [&](Ear e) {
        return find(children.begin(), children.end(), e) != children.end();
    };
    auto covered = [&](int a, int b, int k) {
        if (a > b) swap(a,b);
        if (listed({a,b,k})) return true;
        vector<bool> ok(17-k);
        for (int j=1; j < int(ok.size()); ++j) {
            int c = j+k;
            ok[j] = c >= 3 && (c < girth || c == 4 || c == 8 || c == 16);
        }
        if (path(g,a,b,0,ok)) return true;
        // A previous sibling already excludes a path between x and y with
        // l edges, internal to vertices outside that sibling's parent.
        Graph augmented = extend(g,a,b,k);
        for (auto [x,y,l,first] : excluded) {
            vector<bool> exact(l+1);
            exact[l] = true;
            if (path(augmented,x,y,first,exact)) {
                ++by_sibling;
                return true;
            }
        }
        return false;
    };
    if (tag[0] == 'v') {
        int x = -1;
        const char* end = tag.data() + tag.size();
        auto parsed = from_chars(tag.data()+1, end, x);
        require(parsed.ec == errc{} && parsed.ptr == end);
        require(0 <= x && x < n && g[x].size() < 3);
        require(listed({x,-1,1}));
        for (int y=0; y<n; ++y) {
            if (x!=y && find(g[x].begin(),g[x].end(),y)==g[x].end())
                require(covered(x,y,1));
        }
    } else {
        require(int(tag.size())==n);
        require(*min_element(tag.begin(),tag.end())=='0');
        require(*max_element(tag.begin(),tag.end())=='0'+D+1);
        for (int a=0; a<n; ++a) {
            for (int b : g[a]) require(abs(tag[a]-tag[b])<=1);
            for (int b=0; b<a; ++b)
                for (int k=1; k<abs(tag[a]-tag[b]); ++k) require(covered(a,b,k));
        }
    }
    size_t saved = excluded.size();
    for (auto [a,b,k] : children) {
        prove(extend(g,a,b,k),excluded);
        if (b!=-1) excluded.emplace_back(a,b,k,n);
    }
    excluded.resize(saved);
}

int main(int argc, char** argv) {
    require(argc==3);
    D=stoi(argv[1]); girth=stoi(argv[2]);
    require(D>=2 && D<=8 && girth>=3 && girth<=2*D+1);
    Graph cycle(girth);
    for(int v=0; v<girth; ++v) cycle[v]={(v+girth-1)%girth,(v+1)%girth};
    vector<Exclusion> excluded;
    prove(cycle,excluded);
    require(cin.peek()==EOF && !cin.bad());
    cout << "D=" << D << " g=" << girth << " nodes=" << nodes << " leaves="
         << leaves << " max_order=" << largest << " sibling exclusions="
         << by_sibling << '\n';
}
