// Mixed seven-sets of weight seven, with five ordinary vertices.
// Adapted from one7.cpp and two6.cpp. See two7.md for stages 0, 3 and 4.
// Compile with C++20 and assertions enabled.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <vector>
#include <set>
#include <string_view>
#include <iterator>
#include <cstdlib>

#ifdef NDEBUG
#error "This checker needs assertions."
#endif

constexpr int w = 7, ordinary_min = 8, exceptional_min = 6;
using Mask = unsigned;
using Word = std::uint64_t;
using Ends = std::array<std::uint8_t, 15>;
constexpr Mask bit(int i) { return 1u << i; }
constexpr Mask all = bit(15) - 1;
int count(Word m) { return std::popcount(m); }
int first(Word m) { return std::countr_zero(m); }

// On seven vertices, record both the union of the endpoints in each
// colour and the endpoints of one of its edges.
struct Frame {
    Ends ends{}, edge{};

    void add(int c, Mask m) {
        assert(!(ends[c] & m));
        ends[c] |= m;
        edge[c] = m;
    }

    bool misses(Mask roots) const {
        int n = 0;
        for (Mask m : ends) {
            if (count(m) == 6) return true;
            if (count(m) == 4) ++n;
        }
        for (Mask u = roots; u; u &= u - 1) {
            Mask z = u & -u, six = 127 ^ z;
            int narrow = 0;
            for (Mask a = six; a; a = (a - 1) & six) {
                Mask b = six ^ a;
                if (a > b || count(a) != 3) continue;
                bool legal = true;
                int h = 0, j = 0, w = 0;
                for (int c = 0; c < 15; ++c) {
                    Mask m = ends[c];
                    if (count(m) != 4) continue;
                    if (m & z) {
                        if ((m ^ z) == a || (m ^ z) == b) legal = false;
                        ++h;
                        Mask opposite = (edge[c] & z) ? m ^ edge[c] : edge[c];
                        if (count(opposite & a) == 1) ++w;
                    } else if (count(m & a) == 2) ++j;
                }
                if (!legal) continue;
                int score = 36 + h + 3*j;
                if (score <= 39 || n-h-j >= 4) return false;
                if (score == 40) {
                    if (h == 1 || n > 6 || w >= 2) return false;
                    if (w == 1 && ++narrow >= 2) return false;
                }
                if ((score == 41 && j == 1) || (score == 42 && j == 2)) return false;
            }
        }
        return true;
    }
};

// Each root has two words, five cuts per word. Each low 10-bit field holds 7j+y
// for its cut, where y=h-w. An illegal root double contributes 48 instead.
// The first word also holds h at bit 56. See the no-carry check in the note.
constexpr Word units = (1ULL << 40) + (1ULL << 30) + (1ULL << 20) + (1ULL << 10) + 1ULL;
constexpr Word high = 512 * units;
Word offset[16][7];

struct Cost {
    Word score[7][2]{};
    int n = 0;

    void add(const Cost& other) {
        n += other.n;
        for (int i = 0; i < 7; ++i)
            for (int j = 0; j < 2; ++j) score[i][j] += other.score[i][j];
    }

    bool misses(Mask roots, const Cost& other) const {
        int d = n + other.n;
        for (; roots; roots &= roots - 1) {
            int i = first(roots);
            Word a = score[i][0] + other.score[i][0];
            Word b = score[i][1] + other.score[i][1];
            int h = int(a >> 56);
            Word delta = offset[d][h];
            if (((a + delta) & (b + delta) & high) != high) return false;
            if (h == 4 && d == 6) {
                Word check = 508 * units;
                if (count(~(a + check) & high) + count(~(b + check) & high) >= 2)
                    return false;
            }
        }
        return true;
    }
};

Cost costs[105];
const Cost *price[128][128];  // four endpoints, then either edge
const Cost zero{};
const Cost extraOne{{},1};

void initCosts() {
    for (int n = 0; n < 16; ++n) {
        int maxj[] = {2, n >= 7 ? 2 : 1, 1, n >= 8 ? 1 : 0,
                      n >= 9 ? 1 : n >= 7 ? 0 : -1,
                      n >= 9 ? 0 : -1, n >= 10 ? 0 : -1};
        for (int h = 0; h <= 6; ++h) {
            maxj[h] = std::max(maxj[h], std::min(4, n-h-4));
            int bound = h == 4 && n == 6 ? 2 : 7*maxj[h] + h;
            offset[n][h] = (511 - bound) * units;
        }
    }
    int used = 0;
    for (Mask a = 1; a < 128; ++a) for (Mask b = 1; b < a; ++b) {
        if (count(a) != 2 || count(b) != 2 || (a & b)) continue;
        Mask m = a | b;
        Cost& c = costs[used++];
        price[m][a] = price[m][b] = &c;
        c.n = 1;
        for (int i = 0; i < 7; ++i) {
            Mask z = bit(i), six = 127 ^ z;
            Mask opposite = (a & z) ? b : a;
            if (m & z) c.score[i][0] = Word(1) << 56;
            int k = 0;
            for (Mask u = six; u; u = (u - 1) & six) {
                Mask v = six ^ u;
                if (u > v || count(u) != 3) continue;
                int value = 0;
                if (m & z) {
                    if ((m ^ z) == u || (m ^ z) == v) value = 48;
                    else if (count(opposite & u) != 1) value = 1;
                } else if (count(m & u) == 2) value = 7;
                c.score[i][k/5] |= Word(value) << (10 * (k%5));
                ++k;
            }
            assert(k == 10);
        }
    }
    assert(used == 105);
}

using Base = std::array<int, 21>;
using Order = std::array<int, 7>;

int edge(int i, int j) {
    assert(i != j);
    if (i > j) std::swap(i, j);
    return j * (j - 1) / 2 + i;
}

// Compute the weight and the seven deletion weights.
struct Weights {
    int total = 0, after[7]{}, threes = 0;

    explicit Weights(const Frame& f) {
        for (Mask v : f.ends) {
            int t = count(v) / 2;
            if (t < 2) continue;
            total += t * (t - 1) / 2;
            for (; v; v &= v - 1) after[first(v)] -= t - 1;
        }
        for (int& d : after) {
            d += total;
            if (d == 3) ++threes;
        }
    }
};

Word compared = 0;

bool misses(const Frame& f, Mask roots) {
    Cost total;
    for (int c = 0; c < 15; ++c) {
        Mask v = f.ends[c];
        if (count(v) == 6) return true;
        if (count(v) == 4) total.add(*price[v][f.edge[c]]);
    }
    bool result = total.misses(roots, zero);
    if (++compared % 65537 == 0) assert(result == f.misses(roots));
    return result;
}

// For each vertex order preserving the required sorting, read edges
// from the original colouring and rename colours by first occurrence.
struct Canonical {
    const Base& input;
    int n;
    Order order{0,1,2,3,4,5,6}, key;
    Base best{};

    Canonical(const Base& b, int size, Order keys) : input(b), n(size), key(keys) {
        best.fill(21);
        std::sort(order.begin(),order.begin()+n,
                  [&](int i,int j) { return key[i] < key[j]; });
        visit(0);
    }

    void visit(int k) {
        if (k == n) {
            Base names{}, row{};
            int next = 0;
            for (int i = 0; i < n; ++i) for (int j = 0; j < i; ++j) {
                int& name = names[input[edge(order[i],order[j])]];
                if (!name) name = ++next;
                row[edge(i,j)] = name - 1;
            }
            best = std::min(best, row);
            return;
        }
        assert(0 <= k && k < 7);
        for (int i = k; i < n && key[order[k]] == key[order[i]]; ++i) {
            std::swap(order[i],order[k]);
            visit(k+1);
            std::swap(order[i],order[k]);
        }
    }
};

// Start at a six-set of weight two or three, obtained by deleting
// the exception leaving the smaller weight. Try all possible other
// exceptions. Quotient by vertex permutations and colour renaming.
struct Bases {
    std::set<Base> six, seven;
    int presentations[12]{}, reps[12]{};
    Frame frame;
    int size[15]{};
    Base b{};

    Bases() {
        Mask ends[15]{};
        for (int i = 0; i < 6; ++i) for (int j = 0; j < i; ++j)
            ends[edge(i,j)] = bit(i) | bit(j);
        std::vector<Mask> doubles;
        for (int i = 0; i < 15; ++i) for (int j = 0; j < i; ++j) {
            if (ends[i] & ends[j]) continue;
            doubles.push_back(bit(i) | bit(j));
            for (int k = 0; k < j; ++k) if (!(ends[k] & (ends[i] | ends[j])))
                record({bit(i) | bit(j) | bit(k), 0, 0});
        }
        for (Mask x : doubles) for (Mask y : doubles) if (x < y && !(x & y)) {
            record({x,y,0});
            for (Mask z : doubles) if (y < z && !((x | y) & z))
                record({x,y,z});
        }
        for (const Base& row : six) {
            b = row;
            frame = {};
            for (int i = 0; i < 6; ++i) for (int j = 0; j < i; ++j)
                frame.add(b[edge(i,j)],bit(i) | bit(j));
            int used = 0;
            for (int c = 0; c < 15; ++c) {
                size[c] = count(frame.ends[c])/2;
                used += bool(size[c]);
            }
            extend(0,0,w-Weights(frame).total,used);
        }
        for (const Base& row : seven) {
            frame = {};
            for (int i = 0; i < 7; ++i) for (int j = 0; j < i; ++j)
                frame.add(row[edge(i,j)],bit(i) | bit(j));
            ++reps[stage(frame,row)];
        }
    }

    static int weight5(const Base& row,Mask roots) {
        int a=0,sizes[15]{};
        for(int i=1;i<7;i++) if(roots&bit(i))
            for(int j=0;j<i;j++) if(roots&bit(j))a+=sizes[row[edge(i,j)]]++;
        return a;
    }
    static int stage(const Frame& f,const Base& row) {
        Weights wt(f);
        int a=weight5(row,31);
        return 3*a+wt.after[5]+wt.after[6]-4;
    }

    void record(const std::array<Mask,3>& repeated) {
        Base row{};
        for (int i = 0; i < 15; ++i) row[i] = i;
        for (Mask v : repeated) if (v)
            for (Mask m = v; m; m &= m-1) row[first(m)] = first(v);
        six.insert(Canonical(row,6,{}).best);
    }

    void extend(int i, Mask seen, int left, int next) {
        if (i < 6) {
            for (int c = 0; c < 15 && c <= next; ++c) {
                if ((seen & bit(c)) || (frame.ends[c] & bit(i)) || size[c] > left) continue;
                b[edge(i,6)] = c;
                extend(i+1,seen | bit(c),left-size[c],next+int(c == next));
            }
            return;
        }
        if (left) return;
        Frame f = frame;
        for (int j = 0; j < 6; ++j) f.add(b[edge(j,6)],bit(j) | 64);
        Weights wt(f);
        assert(wt.total == w);
        int least = *std::min_element(wt.after,wt.after+7);
        if (least < 2) return;
        for (int z = 0; z < 6; ++z) {
            if (wt.after[z] < wt.after[6] || wt.after[z] > 3) continue;
            Mask roots = 63 ^ bit(z);
            int a=weight5(b,roots);
            if (!misses(f,roots)) continue;
            int group = 3*a+wt.after[6]+wt.after[z]-4;
            ++presentations[group];
            Order keys{};
            for (int j = 0; j < 7; ++j) {
                keys[j] = 10 * wt.after[j];
                for (Mask m : f.ends) if (count(m) == 6 && (m & bit(j))) ++keys[j];
            }
            keys[z] += 100;
            keys[6] += 100;
            seven.insert(Canonical(b,7,keys).best);
        }
    }
};

const Cost* swapped[7][7][106];
void setupSwaps(){
    for(int i=1;i<7;i++)for(int j=0;j<i;j++)
    for(Mask f=0;f<128;f++)if(count(f)==2&&!(f&(bit(i)|bit(j))))
    for(Mask u=1;u<128;u<<=1)if(!(u&(f|bit(i)|bit(j))))
        swapped[i][j][1+(price[f|u|bit(i)][f]-costs)]=price[f|u|bit(j)][f];
}
struct Cut {
    Cost base;
    Frame frame;
    Mask used = 0, twice = 0;
    int a = 0, b = 0; // two omitted vertices in a five-cut

    void add(int c, Mask e) {
        frame.add(c,e);
        twice |= used & bit(c);
        used |= bit(c);
    }
};

struct Star {
    Ends colour{}, to{};
    Mask used = 0;
    std::uint16_t projection[21]{};
    // One-based cost indices for a retained base edge and one spoke.
    // Put its centre at the higher omitted bit. swapped handles the other.
    std::uint8_t pre[21][6]{};
    int r=0,dx=0;
    Mask credit = 0;
    bool exceptional = false;
};

struct Stats {
    Word singles = 0, pairs = 0, ordinary = 0, exceptional = 0;
    Word pivots = 0, remaining = 0, cap = 0, base = 0;
    Word coverage[10]{}, checks[10]{};
};

using List = std::vector<int>;
struct Pool {
    std::vector<Star> stars;
};

struct Search {
    Stats& stats;
    int size[15]{}, rem[7]{};
    Mask at[7]{}, bySize[4]{};
    int order[21]{};
    Cut six[7], five[21];
    Frame root;
    Pool pivots, ordinary, exceptional;
    int g[7][7]{};
    int stage = -1;
    int a=0, minO=0, minD=0, minE=0, capX=0;
    int wx[15]{}; // counts on the five ordinary vertices alone
    Base original;
    // Every eligible pair can be taken least among the choices
    // for the same X, ordered by canonical representative.
    bool earlier(Base row)const{
        Frame f;
        for(int i=1;i<7;i++)for(int j=0;j<i;j++)
            f.add(row[edge(i,j)],bit(i)|bit(j));
        Weights wt(f);
        assert(wt.total==7);
        Order keys{};
        for(int j=0;j<7;j++){
            keys[j]=10*wt.after[j]+100*(j>=5);
            for(Mask m:f.ends)if(count(m)==6&&(m&bit(j)))++keys[j];
        }
        return Canonical(row,7,keys).best < original;
    }
    bool earlier(const Star& x,int t)const{
        Base row=original;
        for(int i=0;i<7;i++)if(i!=t)row[edge(i,t)]=x.colour[i];
        return earlier(row);
    }
    int lower(int e) const { return e<=1?8:e==2?7:6; }

    Search(const Base& b, Stats& out) : stats(out) {
        for (int i = 0; i < 7; ++i) for (int j = 0; j < i; ++j) {
            int c = g[i][j] = b[edge(i,j)];
            ++size[c];
            at[i] |= bit(c);
            at[j] |= bit(c);
            root.add(c,bit(i) | bit(j));
            for (int t = 0; t < 7; ++t)
                if (t != i && t != j) six[t].add(c,bit(i) | bit(j));
        }
        assert(Weights(root).total == w);
        original=b;
        stage = Bases::stage(root,b);
        a=stage/3;
        minD=std::max(10,7*a);
        minO=std::max(4,3*a);
        minE=std::max(a,2+(stage%3>0));
        for(int i=1;i<5;i++)for(int j=0;j<i;j++)++wx[g[i][j]];
        for (int c = 0; c < 15; ++c) bySize[size[c]] |= bit(c);
        for (int i = 0; i < 7; ++i) {
            rem[i] = Weights(six[i].frame).total;
            assert(rem[i] >= 2);
        }
        capX = 30+7*a-2*minO-rem[5]-rem[6]-7*minE;
        int k = 0;
        for (int i = 0; i < 7; ++i) for (int j = 0; j < i; ++j) {
            Cut& q = five[k++];
            q.a = i;
            q.b = j;
            for (int r = 0; r < 7; ++r) if (i != r && j != r) {
                for (int t = 0; t < r; ++t)
                    if (i != t && j != t) q.add(g[r][t],bit(r) | bit(t));
            }
            for(Mask u=q.twice;u;u&=u-1) {
                int c=first(u);
                q.base.add(*price[q.frame.ends[c]][q.frame.edge[c]]);
            }
        }
        assert(a==Weights(five[20].frame).total);
        for(int c=0;c<15;c++)assert(wx[c]==count(five[20].frame.ends[c])/2);
        assert(rem[5]<=rem[6] && rem[6]<=3);
        for(int i=0;i<21;i++)order[i]=i;
        std::sort(order,order+21,[&](int i,int j){
            int a=5*count(five[i].twice)-(five[i].a>=5)-(five[i].b>=5);
            int b=5*count(five[j].twice)-(five[j].a>=5)-(five[j].b>=5);
            return a!=b?a<b:i<j;
        });
    }

    bool single(Star& s) const {
        int full[7]{};
        s.credit=0;
        for (int t=0;t<7;t++) {
            full[t]=rem[t]+s.r-size[s.colour[t]]-count(s.used&at[t]);
            int exc=(t<5)+1+s.exceptional;
            if (full[t]<lower(exc)) return false;
            if (t>=5) {
                int delta=full[t]-lower(exc);
                if (delta>6*(rem[t]-2)) return false;
                s.credit|=delta<<(5*(t-4));
            }
        }
        for (int k=0;k<21;k++){
            const Cut& q=five[k];
            Mask x=s.used^bit(s.colour[q.a])^bit(s.colour[q.b]);
            int value=count(q.twice|(q.used&x))+2*count(q.twice&x);
            int exc=(q.a<5)+(q.b<5)+s.exceptional;
            if(value<(exc==0?minO:exc==3?1:2)) return false;
            if(exc==1&&value==2) {
                if(full[q.b]!=7+(q.a<5) || full[q.a]!=7+(q.b<5))return false;
            }
            if(k==20) {
                assert(q.a==6&&q.b==5);
                s.dx=value;
                int c=value-(s.exceptional?minE:minO);
                if(c<0||c>capX)return false;
                s.credit|=c;
                if(!s.exceptional&&full[5]+full[6]-16>6*value-12-minD)return false;
            }
            s.projection[k]=x;
        }
        for(int t=0;t<7;t++){
            const Cut& q=six[t];
            Mask x=s.used^bit(s.colour[t]);
            if((x&q.twice)||rem[t]>count(q.twice))continue;
            Cost total;
            for(Mask m=q.twice|(q.used&x);m;m&=m-1) {
                int c=first(m);
                Mask v=q.frame.ends[c];
                if(x&bit(c))v|=bit(t)|bit(s.to[c]);
                total.add(*price[v][q.frame.edge[c]]);
            }
            if(!total.misses((31&~bit(t))|(s.exceptional?0:bit(t)),zero)) return false;
        }
        if(s.exceptional)for(int t=5;t<7;t++)
            if(s.dx==rem[11-t] && full[t]==7 && earlier(s,t))return false;
        return true;
    }

    bool directSingle(const Star& s) const {
        int full[7]{};
        for(int t=0;t<7;t++) {
            Frame f=six[t].frame;
            for(int i=0;i<7;i++) if(i!=t)f.add(s.colour[i],bit(t)|bit(i));
            full[t]=Weights(f).total;
            Mask roots=(31&~bit(t))|(s.exceptional?0:bit(t));
            int m=lower(7-count(roots));
            if(full[t]<m || !f.misses(roots))return false;
            if(t>=5 && full[t]-m>6*(rem[t]-2))return false;
        }
        for(const auto& q:five){
            Frame f=q.frame;
            for(int i=0;i<7;i++) if(i!=q.a&&i!=q.b)f.add(s.colour[i],bit(q.a)|bit(i));
            int d=Weights(f).total;
            int e=(q.a<5)+(q.b<5)+s.exceptional;
            if(d<(e==0?minO:e==3?1:2))return false;
            if(e==1&&d==2&&(full[q.a]!=7+(q.b<5)||full[q.b]!=7+(q.a<5)))return false;
            if(q.a==6&&q.b==5){
                int c=d-(s.exceptional?minE:minO);
                if(c<0||c>capX)return false;
                if(!s.exceptional && 6*d<full[5]+full[6]+minD-4)return false;
            }
        }
        if(s.exceptional){
            int d=a;
            for(int i=0;i<5;i++)d+=wx[s.colour[i]];
            for(int t=5;t<7;t++)if(d==rem[11-t]&&full[t]==7&&earlier(s,t))return false;
        }
        return true;
    }
    int priority[7]{};
    Mask allowed[7]{};

    void assign(Pool& pool, Star& a, Mask left, int k = 0) {
        if (k == 7) {
            bool ok = single(a);
            if(++stats.singles%65537==0)assert(ok==directSingle(a));
            if (ok){
                for(int j=0;j<21;j++){
                    const Cut& q=five[j];
                    Mask x=a.projection[j];
                    if(x&q.twice)continue;
                    int t=0;
                    for(Mask u=x&q.used;u;u&=u-1){
                        int c=first(u);
                        Mask e=q.frame.edge[c];
                        a.pre[j][t++]=1+(price[e|bit(q.a)|bit(a.to[c])][e]-costs);
                    }
                    a.pre[j][t]=0;
                }
                pool.stars.push_back(a);
            }
            return;
        }
        int i = priority[k];
        for (Mask m = allowed[i] & left; m; m &= m-1) {
            int c = first(m);
            a.colour[i] = c;
            a.to[c] = i;
            assign(pool,a,left ^ bit(c),k+1);
        }
    }

    // Select the set of spoke colours. Apply the one-replacement
    // inequality before assigning those colours to the seven positions.
    void generate(Pool& pool, bool e, int r) {
        Star a;
        a.exceptional = e;
        a.r = r;
        for (Mask m = 1; m <= all; ++m) if (count(m) == 7) {
            if (count(m & bySize[1]) + 2*count(m & bySize[2]) +
                    3*count(m & bySize[3]) != r) continue;
            bool ok = true;
            for (int i = 0; i < 7; ++i) {
                int max = rem[i]+r-count(at[i]&m)-lower((i<5)+1+e);
                Mask x=0;
                for(int t=0;t<=3;t++)
                    if(max-t>=0 && (i<5||max-t<=6*(rem[i]-2))) x|=bySize[t];
                allowed[i] = x & m & ~at[i];
                if (!allowed[i]) { ok = false; break; }
                priority[i] = i;
            }
            if (!ok) continue;
            std::stable_sort(priority,priority+7,[&](int i, int j) {
                return count(allowed[i]) < count(allowed[j]);
            });
            a.used = m;
            assign(pool,a,m);
        }
    }

    // Test all seven-sets with two new centres. Their joining edge
    // cannot take a colour present on either star.
    Mask joins(const Star& a, const Star& b, Mask keep) const {
        for (int k:order) {
            if(!keep)break;
            const Cut& cut = five[k];
            Mask x = a.projection[k], y = b.projection[k];
            Mask p = cut.used, q = cut.twice;
            Mask triple = (q & (x | y)) | (p & x & y);
            Mask twice = q | (p & (x | y)) | (x & y);
            int exc = (cut.a<5)+(cut.b<5) + a.exceptional + b.exceptional;
            int target = lower(exc);
            int delta = target - count(twice) - 2*count(triple);
            if (delta > 2) return 0;
            if (delta == 2) keep &= q;
            if (delta == 1) keep &= p;
            if (triple || !keep) continue;
            Mask u = bit(cut.a), v = bit(cut.b);
            Mask roots=(31 & ~(u|v)) | (a.exceptional?0:u) | (b.exceptional?0:v);
            Cost total=cut.base;
            for(auto i=a.pre[k];*i;++i)total.add(costs[*i-1]);
            auto right=swapped[cut.a][cut.b];
            for(auto i=b.pre[k];*i;++i)total.add(*right[*i]);
            for(Mask m=x&y;m;m&=m-1){
                int c=first(m);
                Mask ed=u|bit(a.to[c]);
                total.add(*price[ed|v|bit(b.to[c])][ed]);
            }
            if (total.misses(roots,extraOne)) continue;
            if (!total.misses(roots,zero)) keep &= p;
            for (Mask m = keep & p & ~q; m; m &= m-1) {
                int c = first(m);
                if (!total.misses(roots,*price[u | v | cut.frame.ends[c]][u | v]))
                    keep ^= bit(c);
            }
        }
        return keep;
    }

    Mask direct(const Star& a, const Star& b, Mask keep) const {
        for (const Cut& q : five) {
            Mask u = bit(q.a), v = bit(q.b);
            Frame f = q.frame;
            for (int i = 0; i < 7; ++i) if (i != q.a && i != q.b) {
                f.add(a.colour[i],u | bit(i));
                f.add(b.colour[i],v | bit(i));
            }
            for (Mask m = keep; m; m &= m-1) {
                Frame h = f;
                h.add(first(m),u | v);
                int exc = (q.a<5)+(q.b<5) + a.exceptional + b.exceptional;
                if (Weights(h).total < lower(exc) ||
                        !h.misses((31 & ~(u|v)) | (a.exceptional?0:u) | (b.exceptional?0:v)))
                    keep ^= m & -m;
            }
            if (!keep) break;
        }
        return keep;
    }

    // Five bits per excess. The X total is at most 11 for these stages. The other
    // two totals are at most six. Adding two valid masks cannot carry.
    bool tooMuch(Mask c)const {
        return (c&31)>unsigned(capX) || ((c>>5)&31)>6 || (c>>10)>6;
    }

    // Each pair has a symmetric list of joining colours. Cache lists
    // of pivot pairs. The sentinel has more than the 15 colour bits.
    std::vector<std::uint16_t> lists;
    Mask compatible(const Star& a,const Star& b){
        if(a.r>=9 || b.r>=9 || lists.empty())return options(a,b);
        size_t i=&a-pivots.stars.data(), j=&b-pivots.stars.data();
        if(i<j)std::swap(i,j);
        assert(i>j && i<pivots.stars.size());
        auto& m=lists[i*(i-1)/2+j];
        if(m==65535)m=options(a,b);
        return m;
    }
    Mask options(const Star& a, const Star& b) {
        if (tooMuch(a.credit+b.credit)) return 0;
        for (int i = 0; i < 7; ++i) if (a.colour[i] == b.colour[i]) return 0;
        Mask keep = all & ~(a.used | b.used);
        // Lower bounds for the weight of the full nine-set.
        int ee = a.exceptional + b.exceptional;
        int target = ee==2?23:ee==1?25:28;
        int fixed = w + a.r + b.r + count(a.used & b.used);
        int base = a.dx+b.dx-this->a+count(a.projection[20]&b.projection[20]);
        int low=ee?lower(ee):minD;
        int high=ee?((a.dx==2||b.dx==2)?low:21):6*std::min(a.dx,b.dx)-12;
        for(Mask m=keep;m;m&=m-1){
            int c=first(m);
            int x=base+wx[c];
            if(fixed+size[c]<target || x<low || x>high) keep^=m&-m;
        }
        if(++stats.pairs%262147==0){
            Mask check=0;
            for(Mask m=all&~(a.used|b.used);m;m&=m-1){
                int c=first(m);
                int freq[15]{};
                for(int j=0;j<15;j++)freq[j]=size[j];
                for(int j=0;j<7;j++){
                    ++freq[a.colour[j]];
                    ++freq[b.colour[j]];
                }
                ++freq[c];
                int sum=0;
                for(int t:freq)sum+=t*(t-1)/2;
                Frame f=five[20].frame;
                for(int i=0;i<5;i++){
                    f.add(a.colour[i],bit(i)|32);
                    f.add(b.colour[i],bit(i)|64);
                }
                f.add(c,96);
                int y=Weights(f).total;
                assert(sum==fixed+size[c]&&y==base+wx[c]);
                if(sum>=target&&low<=y&&y<=high)check|=bit(c);
            }
            assert(check==keep);
        }
        Mask result = joins(a,b,keep);
        if (stats.pairs % 262147 == 0) assert(result == direct(a,b,keep));
        return result;
    }

    std::array<int,9> chosen{};
    const Star* chosenPtr[9]{};

    // A colour has at least k-1 edges on the 7+k vertices. The only
    // unknown edges are joins, whose possible colours were tested in pairs.
    bool capacity(int k) {
        int known[15]{}, options[15]{};
        Mask vertices[15]{};
        for (int c = 0; c < 15; ++c) known[c] = size[c];
        for (int i = 0; i < k; ++i) {
            for (int z = 0; z < 7; ++z) ++known[chosenPtr[i]->colour[z]];
            for (int j = 0; j < i; ++j) {
                Mask m = compatible(*chosenPtr[i],*chosenPtr[j]);
                assert(m);
                for (; m; m &= m-1) {
                    int c = first(m);
                    ++options[c];
                    vertices[c] |= bit(i) | bit(j);
                }
            }
        }
        for (int c = 0; c < 15; ++c)
            if (known[c] + std::min(options[c],count(vertices[c])/2) < k-1) return false;
        return true;
    }

    // Group stars of increment nine by position and colour. Also
    // allow a fixed role or a requirement of zero X excess.
    struct Filter {
        int role, tightAt;
        std::vector<int> hits[7][15];
        int order[7][15]{};
    };
    std::vector<Filter> filters;
    std::vector<const Star*> take;
    std::vector<int> cache;
    int cacheKey = 0;

    void nextValues() {
        generate(ordinary,false,9);
        generate(exceptional,true,9);
        stats.ordinary += ordinary.stars.size();
        stats.exceptional += exceptional.stars.size();
        cache.assign(ordinary.stars.size()+exceptional.stars.size(),-1);
        for (const Pool* pool : {&ordinary,&exceptional})
            for (const auto& a : pool->stars) take.push_back(&a);
        for (int role = -1; role <= 1; ++role) for (int t = -1; t < 1; ++t) {
            Filter& f = filters.emplace_back();
            f.role = role;
            f.tightAt = t;
            for (int j = 0; j < int(take.size()); ++j) {
                const Star& a = *take[j];
                if (role >= 0 && a.exceptional != role) continue;
                if(t==0 && (a.credit&31))continue;
                for (int i = 0; i < 7; ++i) f.hits[i][a.colour[i]].push_back(j);
            }
            for (int i = 0; i < 7; ++i) {
                for (int j = 0; j < 15; ++j) f.order[i][j] = j;
                std::sort(f.order[i],f.order[i]+15,[&](int a,int b) {
                    auto x=f.hits[i][a].size(),y=f.hits[i][b].size();
                    return x!=y ? x<y : a<b;
                });
            }
        }
    }

    // At each position, fewer than slots unfilled colours can be missing
    // from the next-value stars still required. Each additional restriction
    // increases this bound by at most the remaining allowance for violations.
    bool cover(int k, int e, int slots, int left, Mask credit) {
        ++stats.coverage[k];
        if (left <= 0) {
            ++stats.cap;
            return capacity(k);
        }
        if (filters.empty()) nextValues();
        int best = int(take.size()) + 1, pos = -1;
        Mask chosenSlots = 0;
        const Filter* use = nullptr;
        Mask blocked[7]{};
        for (int i = 0; i < 7; ++i) {
            blocked[i] = at[i];
            for (int j = 0; j < k; ++j) blocked[i] |= bit(chosenPtr[j]->colour[i]);
        }
        for (const Filter& f : filters) {
            int s = slots;
            if (f.role == 1) s += 2-(k-e);
            if (f.role == 0) s += 7-e;
            if(f.tightAt==0)s+=capX-int(credit&31);
            if (s > 9-k) continue;
            for (int i = 0; i < 7; ++i) {
                Mask want = 0;
                int hits = 0;
                for (int c : f.order[i]) if (!(blocked[i] & bit(c))) {
                    hits += int(f.hits[i][c].size());
                    if (hits >= best) break;
                    want |= bit(c);
                    if (count(want) == s) {
                        best = hits;
                        pos = i;
                        chosenSlots = want;
                        use = &f;
                        break;
                    }
                }
            }
        }
        assert(pos >= 0 && use);
        for (Mask u = chosenSlots; u; u &= u-1) for (int j : use->hits[pos][first(u)]) {
            const Star& a = *take[j];
            if (a.exceptional ? e == 7 : k-e == 2) continue;
            if (tooMuch(a.credit+credit))continue;
            // Cache compatibility with the first chosen centre. Number
            // first centres by pivot index followed by next-value index.
            if (k >= 1) {
                if (cache[j] < 0 || cache[j]/2 != cacheKey)
                    cache[j] = 2*cacheKey + int(bool(compatible(a,*chosenPtr[0])));
                if (!(cache[j] & 1)) continue;
            } else cacheKey = int(pivots.stars.size()) + j;
            bool ok = true;
            for (int i = 1; i < k; ++i)
                if (!compatible(a,*chosenPtr[i])) { ok = false; break; }
            if (!ok) continue;
            chosenPtr[k] = &a;
            if (cover(k+1,e+a.exceptional,slots,left-1,credit+a.credit)) return true;
        }
        return false;
    }

    // If no low star below eight is chosen, at least four eight-stars
    // are needed. A slot can account for at most one, and at most capX
    // can have positive X excess. Leave at most three such exceptions
    // and require one of the remaining stars first.
    int firstN=0;
    void arrange() {
        auto& v=pivots.stars;
        int top=0;
        while(top<int(v.size())&&v[top].r<8)++top;
        int best=int(v.size())+1;
        std::vector<bool> take;
        for(int credit=0;credit<=1;credit++)for(int role=0;role<=1;role++) {
            int allowed=3-capX*credit-2*role;
            if(allowed<0)continue;
            std::vector<bool> active(v.size(),true);
            for(int i=top;i<int(v.size());i++)
                if ((credit && (v[i].credit&31)) || (role && !v[i].exceptional))
                    active[i]=false;
            for(int t=0;t<allowed;t++){
                int freq[7][15]{},who=-1,col=-1,n=0;
                for(int i=top;i<int(v.size());i++)if(active[i])for(int j=0;j<7;j++){
                    int c=v[i].colour[j];
                    if(++freq[j][c]>n){who=j;col=c;n=freq[j][c];}
                }
                if(!n)break;
                for(int i=top;i<int(v.size());i++)if(v[i].colour[who]==col)active[i]=false;
            }
            int n=std::count(active.begin(),active.end(),true);
            if(n<best){take=std::move(active);best=n;}
        }
        firstN=best;
        std::vector<Star> sorted;
        for(bool pick:{true,false})for(int i=0;i<int(v.size());i++)if(take[i]==pick)sorted.push_back(v[i]);
        v.swap(sorted);
    }

    // Test this clique as the entire pivot set, then try all larger cliques.
    bool check(int k, int e, int d, const List& ids) {
        ++stats.checks[k];
        Mask budget = 0;
        for (int i = 0; i < k; ++i) {
            chosenPtr[i] = &pivots.stars[chosen[i]];
            budget += chosenPtr[i]->credit;
            if (tooMuch(budget)) return false;
        }
        if (d >= 4) {
            if (k >= 3 && !capacity(k)) return false;
            // At most d-4 further stars can have increment above nine.
            cacheKey = chosen[0];
            if (cover(k,e,d-3,13-k-d,budget)) return true;
        }
        for (int i = 0; i < (k?int(ids.size()):firstN); ++i) {
            const Star& x = pivots.stars[ids[i]];
            if (x.exceptional ? e == 7 : k-e == 2) continue;
            if (tooMuch(budget+x.credit)) continue;
            chosen[k] = ids[i];
            List next;
            for (int j = i+1; j < int(ids.size()); ++j) {
                const Star& y = pivots.stars[ids[j]];
                if (tooMuch(budget+x.credit+y.credit)) continue;
                if (compatible(x,y)) next.push_back(ids[j]);
            }
            if (check(k+1,e+x.exceptional,d+9-x.r,next)) return true;
        }
        return false;
    }

    bool survives() {
        generate(pivots,false,ordinary_min);
        generate(pivots,true,exceptional_min);
        generate(pivots,true,7);
        generate(pivots,true,8);
        std::stable_sort(pivots.stars.begin(),pivots.stars.end(),[](const Star&x,const Star&y){
            if(x.r!=y.r)return x.r<y.r;
            return (x.credit&31)<(y.credit&31);
        });
        arrange();
        size_t n = pivots.stars.size();
        if (n > 1 && n <= 8000) lists.assign(n*(n-1)/2,65535);
        stats.pivots += pivots.stars.size();
        List ids;
        for (int i = 0; i < int(pivots.stars.size()); ++i) ids.push_back(i);
        return check(0,0,0,ids);
    }
};

// Optional half-open interval of sorted representative indices.
bool readIndex(const char* arg, int& value) {
    std::string_view s(arg);
    auto result = std::from_chars(s.begin(),s.end(),value);
    return result.ec == std::errc{} && result.ptr == s.end();
}

int main(int argc, char** argv) {
    int stage, lo = 0, hi = 0;
    if ((argc != 2 && argc != 4) || !readIndex(argv[1],stage) ||
            (stage != 0 && stage != 3 && stage != 4) ||
            (argc == 4 && (!readIndex(argv[2],lo) || !readIndex(argv[3],hi)))) {
        std::cerr << "usage: two7 {0|3|4} [lo hi]\n";
        return EXIT_FAILURE;
    }
    initCosts();setupSwaps();
    Bases data;
    Stats s;
    if (argc == 2) hi = data.reps[stage];
    if (lo < 0 || lo >= hi || hi > data.reps[stage]) return EXIT_FAILURE;
    std::cout << "stage " << stage << " six-sets " << data.six.size()
              << " presentations " << data.presentations[stage]
              << " reps " << data.reps[stage] << " interval [" << lo << "," << hi << ")"
              << std::endl;
    int i = 0;
    for (const Base& b : data.seven) {
        Search x(b,s);
        if (stage != x.stage) continue;
        int index = i++;
        if (index < lo || index >= hi) continue;
        ++s.base;
        if (x.survives()) {
            ++s.remaining;
            std::cout << "survivor " << index << std::endl;
        }
        if (s.base % 100 == 0) std::cout << "tested " << s.base << " p " << s.pivots << " pairs " << s.pairs << " alive " <<s.remaining<< std::endl;
    }
    assert(i == data.reps[stage] && s.base == Word(hi-lo));
    std::cout << "tested " << s.base << " pivots " << s.pivots
              << " further stars " << s.ordinary << " " << s.exceptional
              << " pair calls " << s.pairs << " capacity " << s.cap
              << " survivors " << s.remaining << "\n";
    for (int k = 1; k <= 9; ++k)
        if (s.checks[k] || s.coverage[k])
            std::cout << "size " << k << " low cliques " << s.checks[k]
                      << " coverage " << s.coverage[k] << "\n";
    return s.remaining ? EXIT_FAILURE : EXIT_SUCCESS;
}
