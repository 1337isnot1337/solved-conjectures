// Strict 1/7 bound above sum 90, using only integer arithmetic.
#include <algorithm>
#include <array>
#include <bit>
#include <ctime>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <set>
#include <vector>

namespace {
using I = long long;  // Bounds and the enumeration argument are in SIX.md.
using V = std::array<I, 6>;
using Matrix = std::array<V, 6>;

constexpr int scale = 3500;

void check(bool ok) {
    if (!ok) {
        std::fputs("Check failed.\n", stderr);
        std::exit(1);
    }
}

I dot(const V& x, const V& y) {
    return std::inner_product(x.begin(), x.end(), y.begin(), I{0});
}

I minor(const Matrix& h, unsigned rows, unsigned cols) {
    if (!rows) return 1;
    int i = std::countr_zero(rows);
    I det = 0, sign = 1;
    for (unsigned m = cols; m; m &= m-1) {
        int j = std::countr_zero(m);
        det += sign * h[i][j] * minor(h, rows&(rows-1), cols^(1U<<j));
        sign = -sign;
    }
    return det;
}

struct Slab {
    V n{}, w{};
    I length = 0, bound = 0;
};

// Facet normals from all sets of r-1 columns. Coordinates on the target
// torus are doubled, so the period is 2.
struct Zone {
    int r, count = 0;
    I index = 0;
    std::array<Slab, 20> slabs{};

    Zone(const Matrix& h, int rows) : r(rows) {
        for (unsigned s = 0; s < 64; ++s) {
            if (std::popcount(s) != r-1) continue;
            Slab f;
            for (int i = 0; i < r; ++i) {
                f.n[i] = (i%2 ? -1 : 1) * minor(h, ((1U<<r)-1)^(1U<<i), s);
                f.length += std::abs(f.n[i]);
            }
            if (!f.length) continue;
            for (int j = 0; j < 6; ++j) {
                for (int i = 0; i < r; ++i) f.w[j] += f.n[i] * h[i][j];
                f.w[j] = std::abs(f.w[j]);
                index = std::gcd(index, f.w[j]);
            }
            check(count < 20);
            slabs[count++] = f;
        }
    }

    // Test whether a box of radius 1/d with centre y/d fits strictly
    // in one of the indicated translates. Subdivide on an inconclusive test.
    bool cell(const V& y, I d, int depth) const {
        bool centre = false;
        for (int m = 0; m < (1<<r); ++m) {
            V z = y;
            for (int i = 0; i < r; ++i)
                if ((m>>i)&1) z[i] += (y[i] > 0 ? -2*d : 2*d);
            bool point = true, box = true;
            for (int i = 0; i < count; ++i) {
                const Slab& f = slabs[i];
                I margin = f.bound*d - scale*std::abs(dot(z, f.n));
                if (margin <= scale*f.length) box = false;
                if (margin <= 0) {
                    point = false;
                    break;
                }
            }
            if (box) return true;
            if (point) centre = true;
        }
        if (!depth || !centre) return false;
        int children = (1<<r);
        if (d == 1) children /= 2;  // reflection through the origin
        for (int m = 0; m < children; ++m) {
            V child{};
            for (int j = 0; j < r; ++j) child[j] = 2*y[j] + (((m>>j)&1) ? 1 : -1);
            if (!cell(child, 2*d, depth-1)) return false;
        }
        return true;
    }

    // p is the diagonal of the scaled projection onto ker H.
    // lower bounds the next Gram determinant. At rank five there is no loss.
    bool covers(const V& p, I lower, int depth) {
        constexpr I num[] = {0,53,11,2,1,0}, den[] = {1,9,3,1,1,1};
        V width{};
        for (int j = 0; j < 6; ++j) {
            I loss = scale*scale*num[r]*p[j], div = den[r]*lower;
            I lo = 0, hi = 5*scale/7;
            while (lo < hi) {
                I m = (lo+hi)/2;
                if (m*m*div >= loss) hi = m;
                else lo = m+1;
            }
            width[j] = 5*scale/7 - lo;
            if (!width[j]) return false;
        }
        for (int i = 0; i < count; ++i) {
            Slab& f = slabs[i];
            if (r==4) {
                I loss = 0;
                f.bound = 0;
                for (int j=0;j<6;++j) {
                    I cap = 5*scale/7;
                    loss = std::max(loss,2*f.w[j]*(cap-width[j]));
                    f.bound += cap*f.w[j];
                }
                f.bound -= loss;
            } else f.bound = dot(f.w, width);
            if (f.bound <= scale) return false;
        }
        return cell({}, 1, depth);
    }
};

std::array<std::vector<V>, 257> vectors;
void generate(V x, int i, int left, int total) {
    if (i == 6) {
        if (left == 0) vectors[total].push_back(x);
        return;
    }
    for (int a = 0; a*a <= left; ++a) {
        x[i] = a;
        generate(x, i+1, left-a*a, total);
        if (a) {
            x[i] = -a;
            generate(x, i+1, left-a*a, total);
        }
    }
}

// D[k] is the prefix Gram determinant. P[k] is D[k] times the
// orthogonal projection onto the kernel of the first k rows.
// u[k] = P[k] times the proposed next row (written as a column).
struct State {
    Matrix h{}, u{};
    std::array<Matrix, 6> P{};
    V D{1};
    State() {
        for (int i = 0; i < 6; ++i) P[0][i][i] = 1;
    }

    // Flip signs to make the first nonzero entry in each column
    // positive, then put the columns in lexicographic order.
    bool ordered(int k, const V& x) const {
        for (int i = 0; i < 6; ++i) {
            bool zero = true, same = i > 0;
            for (int j = 0; j < k; ++j) {
                if (h[j][i]) zero = false;
                if (same && h[j][i] != h[j][i-1]) same = false;
            }
            if (zero && x[i] < 0) return false;
            if (same && x[i] < x[i-1]) return false;
        }
        return true;
    }

    bool extend(int k, const V& x, I lower, I upper) {
        if (!ordered(k,x)) return false;
        // Size reduction and the shortest-vector tests against earlier rows.
        for (int i = 0; i < k; ++i) {
            if (2*std::abs(dot(u[i], x)) > D[i+1]) return false;
            I z = 0;
            for (int j = 0; j < 6; ++j) z += x[j]*dot(P[i][j], x);
            if (k<3 && z < D[i+1]) return false;
        }
        for (int j = 0; j < 6; ++j) u[k][j] = dot(P[k][j], x);
        I d = dot(x, u[k]);
        if (d < lower || d >= upper) return false;
        D[k+1] = d;
        h[k] = x;
        if (k == 4) return true;
        auto& next = P[k+1];
        for (int i = 0; i < 6; ++i) {
            for (int j = 0; j < 6; ++j) {
                I a = d*P[k][i][j] - u[k][i]*u[k][j];
                check(a % D[k] == 0);
                next[i][j] = a / D[k];
            }
            if (next[i][i] <= 0) return false;
            for (int j = 0; j < i; ++j)
                if (next[i][i]+next[j][j] == 2*std::abs(next[i][j])) return false;
        }
        return true;
    }
};


using Key = std::array<I,22>;
Key canonical(const Matrix& P, I d) {
    V perm{0,1,2,3,4,5};
    auto cmp = [&](int i,int j){return P[i][i]<P[j][j];};
    auto tie = [&](int i,int j){return cmp(i,j)||(!cmp(j,i)&&i<j);};
    std::sort(perm.begin(),perm.end(),tie);
    Key best;
    best.fill(1000000000);
    do {
        V sgn{};
        Key t;
        int k = 0;
        t[k++] = d;
        for (int v : perm) if (!sgn[v]) {
            sgn[v] = 1;
            V todo{v};
            int end = 1;
            for(int l=0;l<end;l++){
                int i = todo[l];
                for(int j:perm) if(P[i][j]&&!sgn[j]){
                    sgn[j] = sgn[i]*(P[i][j]>0 ? 1 : -1);
                    todo[end++] = j;
                }
            }
        }
        for(int i=0;i<6;i++) for(int j=0;j<=i;j++)
            t[k++] = P[perm[i]][perm[j]]*sgn[perm[i]]*sgn[perm[j]];
        best = std::min(t,best);
    } while(std::next_permutation(perm.begin(),perm.end(),tie) && std::is_sorted(perm.begin(),perm.end(),cmp));
    return best;
}
std::set<Key> kernels[5];

// exact trial stats
I hashcode = 710;
I visited = 0;
Key prev{};
I leafcnt=0,est=0;
I bin[32]{};

I min_norm(const Matrix& P, I d) {
    I len=0;
    for (int mask=0; mask<32; ++mask) {
        V a{};
        for (int j=0;j<6;++j) a[j]=(mask&(1<<j)) ? 1:-1;
        I cur=0;
        for (int j=0;j<6;++j) cur+=a[j]*dot(a,P[j]);
        len=std::max(len,cur);
    }
    return (8281*d+len-1)/len;
}

std::set<V> tested;
I prefixes[6]{}, branched[6]{}, largest[6]{}, maxD[6]{}, largestSum = 0;
int failed = 0;
I maxcoefficient = 0, maxh = 0, attempts = 0, novel = 0;
I bezout(I a, I b, I& x, I& y) {
    if (!b) {
        x = 1;
        y = 0;
        return a;
    }
    I g = bezout(b, a%b, y, x);
    y -= (a/b)*x;
    return g;
}

// Let W be the alternating matrix of signed complementary minors.
// Its image is the two-dimensional kernel, and W J W = W for J below.
void leaves(State& s, I lo, I hi) {
    Matrix W{}, J{};
    I g = 0, cost = 1LL<<60;
    int a = 0, b = 0;
    const Matrix& P = s.P[4];
    I d = s.D[4];
    for (int i = 0; i < 6; ++i) for (int j = i+1; j < 6; ++j) {
        I w = minor(s.h,15,63^(1U<<i)^(1U<<j));
        if ((i+j)%2) w = -w;
        if (!w) continue;
        W[i][j] = w;
        W[j][i] = -w;
        if (!g || w%g) {
            I x, y;
            g = bezout(g, std::abs(w), x, y);
            for (V& row : J) for (I& t : row) {
                t *= x;
                check(std::abs(t)<=1000000);
                maxcoefficient = std::max(maxcoefficient,std::abs(t));
            }
            J[j][i] = w>0 ? y:-y;
            J[i][j] = -J[j][i];
        }
        if (P[i][i]*P[j][j] < cost) {
            cost = P[i][i]*P[j][j];
            a = i;
            b = j;
        }
    }
    check(g==1);
    for (I x = 1; x*x*d < hi*P[a][a]; ++x)
        for (I y = 1; y*y*d < hi*P[b][b]; ++y) {
            if (x==y) continue;
            for (I z : {y,-y}) {
                V v{}, t{};
                int i = 0;
                for (; i < 6; ++i) {
                    I n = x*W[i][b] - z*W[i][a];
                    if (!n || n%W[a][b]) break;
                    v[i] = n/W[a][b];
                    t[i] = std::abs(v[i]);
                }
                if (i<6) continue;
                I q = dot(v,v);
                if (q<lo || q>=hi) continue;
                I sum = std::accumulate(t.begin(),t.end(),I{0});
                if (sum<=90) continue;
                std::sort(t.begin(),t.end());
                if (std::adjacent_find(t.begin(),t.end())!=t.end()) continue;
                I div = 0;
                for (I j : t) div = std::gcd(div,j);
                if (div!=1) continue;
                ++attempts;
                if (tested.count(t)) continue;
                ++novel;
                V& h = s.h[4];
                for (int j=0;j<6;++j) h[j] = dot(J[j],v);
                for (int j=3;j>=0;--j) {
                    I r = dot(s.u[j],h);
                    I m = (2*std::abs(r)+s.D[j+1])/(2*s.D[j+1]);
                    if (r<0) m = -m;
                    for (int l=0;l<6;++l) h[l] -= m*s.h[j][l];
                }
                maxh=std::max(maxh,dot(h,h));
                check(dot(h,h)<=2000);
                for (int j=0;j<6;++j) check(dot(W[j],h)==v[j]);
                ++prefixes[5];
                maxD[5]=std::max(maxD[5],q);
                largestSum=std::max(largestSum,sum);
                Zone zone(s.h,5);
                check(zone.index==1);
                if (!zone.covers({},1,8)) {
                    ++failed;
                    std::printf("Uncertified tuple");
                    for (I val : t) std::printf(" %lld",val);
                    std::puts("");
                }
                tested.insert(t);
            }
        }
}


// The next Gram determinant must be in [lower, upper).
void enumerate(State& s, int k, I lower, I upper) {
    I sq = (upper-1)/s.D[k];
    for (int i = 0; i < k; ++i) sq += (s.D[i+1]+4*s.D[i]-1)/(4*s.D[i]);
    largest[k+1] = std::max(sq,largest[k+1]);
    if (sq>90){printf("overbound R%d sq%lld\n",k,sq);std::exit(2);}
    for (int n = 3; n <= sq; ++n) {
        if (vectors[n].empty()) generate({},0,n,n);
        for (const V& x : vectors[n]) {
            if (!s.extend(k, x, lower, upper)) continue;
            int r = k+1;
            I d = s.D[r];
            maxD[r] = std::max(maxD[r],d);
            Zone zone(s.h,r);
            if (zone.index != 1) continue;
            ++prefixes[r];
            if(r==4){
                if(prefixes[4]%2000==0){printf("r3 %lld r4 %lld samples %lld descend %lld est %lld leaves %lld/%lld cpu %.2f\n",branched[3],prefixes[4],visited,branched[4],est,novel,attempts,std::clock()/1e6);fflush(stdout);}
                if(prefixes[4]>45000){printf("pilot maxh=%lld maxcoefficient=%lld novel=%lld trials=%lld\n",maxh,maxcoefficient,novel,attempts);std::exit(0);}
                if (!kernels[4].insert(canonical(s.P[4],s.D[3])).second)continue;
                ++visited;
            }
            V p{};
            for (int i = 0; i < 6; ++i) p[i] = s.P[r][i][i];
            // Successive squared lengths decrease by a factor of at most 4/3.
            // At rank five the determinant is the squared length of v.
            I lo = (3*d*d+4*s.D[k]-1)/(4*s.D[k]);
            if (r == 4) lo = std::max(lo,min_norm(s.P[r],d));
            I hi = lo;
            // A successful test covers every completion with D[r+1] >= hi.
            while (!zone.covers(p, hi, r == 1 ? 0 : 6)) {
                if (hi>=d*1200){printf("stuck R%d d%lld hi%lld\n",r,d,hi); for(int ii=0;ii<r;ii++){for(I x:s.h[ii])printf(" %lld",x);puts("");}std::exit(2);}
                hi += (hi+3)/4;
            }
            if (hi > lo) {
                if (r==3 && !kernels[3].insert(canonical(s.P[3],s.D[2])).second)continue;
                ++branched[r];
                if(r==4) {
                    est+=I((hi-lo)*3.1416/(2*__builtin_sqrt(double(d))));
                    maxD[5]=std::max(maxD[5],hi);
                    bin[std::bit_width((unsigned)hi)]++;
                    leaves(s,lo,hi);
                }else enumerate(s,r,lo,hi);
            }
        }
    }
}

} // namespace

int main() {
    State s;
    enumerate(s, 0, 3, 18);
    for (int i = 1; i <= 5; ++i)
        std::printf("Rank %d, %lld prefixes, %lld extended, max row bound %lld, max determinant %lld\n",
                    i, prefixes[i], branched[i], largest[i], maxD[i]);
    std::printf("Largest sum %lld, failures %d\n", largestSum, failed);
    printf("samples %lld descend %lld est %lld cpu %.2f\n",visited,branched[4],est,std::clock()/1e6);for(I a:bin)printf(" %lld",a);puts("");
    check(failed == 0);
}
