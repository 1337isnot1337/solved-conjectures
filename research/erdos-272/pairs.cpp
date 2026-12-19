// Finite parts of PAIRS.md. GCC, C++17. All bounds use integers.
#define ERDOS272_ANCHOR_LIBRARY
#include "anchor.cpp"
#include <unordered_set>
using namespace side;

namespace two_pairs {

constexpr int cutoff = 800;
int minimum[cutoff], upper_step[cutoff];
int target(int n) { return goal(n)+n/4; }
int through(int n, int s) { return n*s-pairs(s+1); }

void prepare_limits() {
    for (int n=15; n<cutoff; ++n) {
        int a=3;
        while (a<=n && through(n,a)+n+stock(n)<=target(n)) ++a;
        check(a<=n);
        minimum[n]=a;
        upper_step[n]=n/(a-1);
        check(upper_step[n]<=28);
        if (n>42) check(stock(n)+3*n-2<=target(n));
    }
}

int through_two(int n, int a, int b, int extra=0) {
    int count=0;
    for (int d=1; d<=b-a; ++d) if ((b-a)%d==0 && extra%d==0)
        count+=(a/d+1)*((n-b)/d+1)-(b-a==d);
    return count;
}

int outside(int n, int a, int b, int left, int right) {
    int count=0;
    for (int z=0; z<=n; ++z) if (z<left || z>right)
        for (int d=1; d<=b-a; ++d) if ((b-a)%d==0 && (z-a)%d==0) ++count;
    return min(n-1,count);
}

void triangle() {
    int cases=0;
    for (int n=15; n<=42; ++n) {
        int need=target(n)+1-(3*n-2);
        if (stock(n)<need) continue;
        for (int i=0; i<n; ++i) for (int j=i+1; j<n; ++j)
        for (int k=j+1; k<=n; ++k) {
            int total=through_two(n,i,j)+through_two(n,j,k)+through_two(n,i,k)
                      -2*through_two(n,i,k,j-i);
            if (total<need) continue;
            ++cases;
            int s=0;
            while (pairs(s+2)<=total-need) ++s;
            check(i>=s && k<=n-s);
            for (int l=0; l<=s; ++l) {
                int r=n-s+l;
                int crooked=outside(n,i,j,l,r)+outside(n,i,k,l,r)+outside(n,j,k,l,r);
                check(total+3+crooked<=target(n));
            }
        }
    }
    cout << "Triangles: " << cases << " interval refinements" << endl;
}

namespace cross {
int tail_count=0;

void tail(int i) {
    using namespace straddle;
    if (i>D) {
        if (q.empty()) return;
        ++tail_count;
        bool ok=enough(q,cutoff,true);
        for (int x:q) {
            ok|=enough({x},cutoff,true);
            for (int y:q) if (x<y) ok|=enough({x,y},cutoff,true);
        }
        check(ok);
        return;
    }
    tail(i+1);
    for (int j=2; j<i; ++j) if (i%j==0) return;
    for (int z=i; z<=D; z*=i) {
        q.push_back(z);
        tail(i+1);
        q.pop_back();
    }
}

int saving(int n, const vector<int>& E) {
    int v=0,u=0;
    for (int q:E) {
        v+=pairs(n/q-1);
        int both=0;
        for (int r:E) if (q!=r) {
            both+=n/(q*r);
            if (q<r) v-=pairs(n/(q*r));
        }
        if (E.size()>2) u+=pairs(both);
    }
    return v-u/3;
}

void verify() {
    straddle::D=13;
    tail(2);
    int profiles=0, exceptions=0;
    for (int G=2; G<cutoff; ++G) {
        vector<int> divisors;
        for (int d=1; d<=G; ++d) if (G%d==0) divisors.push_back(d);
        for (int f:divisors) if (f<G) {
            vector<int> Q;
            for (int d:divisors) if (f%d!=0 &&
                 none_of(Q.begin(), Q.end(), [d](int x) { return d%x==0; }))
                Q.push_back(d);
            for (int n=max(15,G); n<cutoff; ++n) {
                int l=1, count=0;
                for (int d:divisors) if (d<=upper_step[n] && f%d!=0) {
                    l=lcm(l,d);
                    int v=(n-G)/d+2;
                    count+=v*v/4-(d==G);
                }
                if (l!=G) continue;
                ++profiles;
                int best=saving(n,Q);
                for (int q:Q) {
                    best=max(best,saving(n,{q}));
                    for (int r:Q) if (q<r) best=max(best,saving(n,{q,r}));
                }
                int extra=0;
                for (int d=1; 4*d<=n; ++d)
                    for (int q:Q) if (d%q==0) { ++extra; break; }
                if (count<=1+extra+best) continue;
                ++exceptions;
                check(Q.size()==1 && Q[0]==G && n/G==3 &&
                      count==3 && best==1 && extra==0);
            }
        }
    }
    cout << "Crossing: " << profiles << " profiles, " << exceptions
         << " four-point cases, " << tail_count << " tail checks" << endl;
}
} // namespace cross


namespace closure {
using Mask=uint64_t;
using List=vector<int>;
Mask bit(int i) { check(0<=i && i<64); return Mask(1)<<i; }
Mask first(Mask x) { return x & -x; }
int low(Mask x) { check(x!=0); return __builtin_ctzll(x); }

// The right vertices are pairs. The left vertices are possible rooted APs.
// First match to the selected pairs. Then use further covered pairs for
// still unmatched vertices. Only the final, explicitly checked assignment
// matters. Optimality of the matching is unnecessary.
struct Matching {
    List owner, seen;
    int tick=0;
    vector<List> adj;
    explicit Matching(int size):owner(size,-1),seen(size,0) {}
    bool extend(int i) {
        for (int e:adj[i]) if (owner[e]<0) {
            owner[e]=i;
            return true;
        }
        for (int e:adj[i]) if (seen[e]!=tick) {
            seen[e]=tick;
            if (extend(owner[e])) {
                owner[e]=i;
                return true;
            }
        }
        return false;
    }
    void apply(const vector<List>& choices, List& selected) {
        adj.resize(choices.size());
        for (size_t i=0; i<choices.size(); ++i)
            for (int e:choices[i]) if (selected[e]) adj[i].push_back(e);
        for (size_t i=0; i<adj.size(); ++i) {
            ++tick;
            extend(int(i));
        }
        List matched(adj.size());
        for (int x:owner) if (x>=0) matched[x]=1;
        adj=choices;
        for (size_t i=0; i<adj.size(); ++i) if (!matched[i]) {
            ++tick;
            extend(int(i));
        }
        for (size_t p=0; p<owner.size(); ++p) if (owner[p]>=0) selected[p]=1;
    }
};

struct Cover {
    vector<Mask> ends,hull,aps;
    vector<List> options;
    List selected;
    array<Mask,3> need{};
    array<List,64> incident;
    unordered_set<Mask> witness;

    bool meets(Mask z) const {
        return all_of(need.begin(),need.end(),[z](Mask t) { return (z&t)!=0; });
    }

    Cover(int n,int m,int t,int u,int left,int right,int D) {
        check(n<64 && left<=right && (right-left)%D==0);
        int M=n-m;
        for (int x=-m; x<=M; ++x) if (x) {
            if (left<=x && x<=right && (x-left)%D==0) need[0]|=bit(x+m);
            if (x>=t) need[1]|=bit(x+m);
            if (x<=u) need[2]|=bit(x+m);
        }
        // All masks suppress the root, present by definition.
        for (int x=-m; x<=M; ++x) if (x)
            for (int y=x+1; y<=M; ++y) if (y) {
                Mask e=bit(x+m)|bit(y+m), H=0;
                for (int i=min(0,x); i<=max(0,y); i+=gcd(x,y))
                    if (i) H|=bit(i+m);
                ends.push_back(e);
                hull.push_back(H);
                selected.push_back(meets(e));
            }
        check(int(ends.size())==pairs(n));
        for (int d=1; 2*d<=n; ++d) for (int i=0; i>=-m; i-=d) {
            Mask z=0;
            for (int j=i; j<=M; j+=d) {
                if (j) z|=bit(j+m);
                if (j>=0 && j-i>=2*d && meets(z)) {
                    List slots;
                    for (size_t e=0; e<ends.size(); ++e)
                        if (!(ends[e]&~z)) slots.push_back(int(e));
                    aps.push_back(z);
                    options.push_back(slots);
                }
            }
        }
    }

    int assign() {
        Matching match(int(ends.size()));
        match.apply(options,selected);
        List paid(aps.size());
        int cost=accumulate(selected.begin(),selected.end(),0);
        for (size_t e=0; e<ends.size(); ++e) {
            int i=match.owner[e];
            if (i<0) continue;
            check(selected[e] && i<int(aps.size()) && !paid[i] && !(ends[e]&~aps[i]));
            paid[i]=1;
        }
        return cost+int(count(paid.begin(),paid.end(),0));
    }

    Mask close(Mask set,Mask todo) const {
        while (todo) {
            int i=low(todo);
            todo&=todo-1;
            for (int e:incident[i]) if (!(ends[e]&~set)) {
                todo|=hull[e]&~set;
                set|=hull[e];
            }
        }
        return set;
    }

    // Branch on a point in the first unmet requirement, closing after
    // every choice. A branch ends as soon as the tested hull is present.
    void visit(Mask set,int e) {
        if (!(hull[e]&~set)) return;
        for (Mask r:need) if (!(set&r)) {
            for (; r; r&=r-1) visit(close(set|first(r),first(r)),e);
            return;
        }
        witness.insert(set);
    }

    bool verify(int budget) {
        for (;;) {
            if (assign()>budget) return false;
            witness.clear();
            for (auto& v:incident) v.clear();
            for (size_t e=0; e<ends.size(); ++e) if (selected[e]) {
                incident[low(ends[e])].push_back(int(e));
                incident[low(ends[e]&(ends[e]-1))].push_back(int(e));
            }
            for (size_t e=0; e<ends.size(); ++e) if (!selected[e])
                visit(close(ends[e],ends[e]),int(e));
            if (witness.empty()) return true;

            // Construction heuristic only. The next iteration rechecks
            // both cost and coverage from the resulting set of pairs.
            vector<Long> score(ends.size());
            bool forced=false;
            for (Mask z:witness) {
                List missed;
                for (size_t e=0; e<ends.size(); ++e)
                    if (!(ends[e]&~z) && (hull[e]&~z)) missed.push_back(int(e));
                check(!missed.empty());
                if (missed.size()==1) {
                    selected[missed[0]]=1;
                    forced=true;
                }
                for (int e:missed) score[e]+=1000/int(missed.size());
            }
            if (!forced) {
                int e=int(max_element(score.begin(),score.end())-score.begin());
                check(score[e]>0 && !selected[e]);
                selected[e]=1;
            }
        }
    }
};
} // namespace closure


namespace lateral {
constexpr int cap=28;
int largest=0, direct=0, details=0, covers=0, trimmed=0;

struct Case {
    int n,m,w,h,r,t,u,M,a,top;
    int Xd[side::X]{}, stock_by_residue[cap+1][cap+1]{};

    Case(int n,int m,int w,int h):
        n(n),m(m),w(w),h(h),r(n-m-w-h),t(w+1),u(w+r),M(n-m),
        a(minimum[n]),top(min(upper_step[n],r-1)) {
        check(n<side::X && 1<=top && top<=cap);
    }

    // Rooted APs of length at least three meeting [l,h1]_D,
    // with a point >=t and a non-root point <=u.
    int rooted(int l,int h1,int D) const {
        int count=0;
        for (int d=1; 2*d<=n; ++d) {
            int positive=M+1,negative=m+1;
            for (int j=l; j<=h1; j+=D) if (j%d==0) {
                if (j<0) negative=min(negative,-j);
                else positive=min(positive,j);
            }
            for (int left=0; left<=m; left+=d) {
                if (left==0 && d>u) continue;
                int start=max(t,2*d-left);
                if (left<negative) start=max(start,positive);
                count+=max(0,M/d-ceildiv(start,d)+1);
            }
        }
        return count;
    }

    void finish(int D,int b,int I) const {
        ++details;
        int l=b,v=b;
        while (l-D>=-m && l-D!=0) l-=D;
        while (v+D<=M) v+=D;
        int s=min({(v-l)/D+1,r+h,r+w+m});
        int budget=target(n)-n-I;
        if (through(n,s)+rooted(l,v,D)<=budget) return;

        // One actual avoiding AP of step D forces a nonmultiple.
        for (int q=2; q<=D; ++q) if (D%q==0 && b%q!=0) {
            int limit=min(m,M)/2;
            if (I+limit-limit/q-pairs(m/q+M/q)<=1+n/4) return;
            break;
        }

        ++covers;
        if (closure::Cover(n,m,t,u,l,v,D).verify(budget)) return;
        // Either there is a missing candidate among the I avoiders,
        // or every one is present, including [t,u]_D in these cases.
        ++trimmed;
        check(n==15 && m==0 && t==5 && u==11 && D==2 && b%2==1 && I==34);
        check(closure::Cover(n,m,t,u,l,v,D).verify(budget+1));
        check(closure::Cover(n,m,t,u,t,u,D).verify(budget));
    }

    void verify() {
        ++direct;
        int base=J[t]+K[m][w]+w+h-pairs(m+w)-pairs(h)-n/4;
        for (int d=1; d<=m+w; ++d) {
            int k=m/d, l=w/d, j=u/d, z=M/d;
            Xd[d]=central(k,l,j);
            if (d>1) Xd[d]+=k*(z-j);
            if (j>0) for (int b=max(j+1,2); b<=z; ++b)
                if (C[j][b]-C[j][b-1]==C[l][b]-C[l][b-1]) ++Xd[d];
            base+=Xd[d];
        }
        int extra[cap+1]{};
        int running=base;
        for (int D=1; D<=top; ++D) {
            for (int i=-m; i<=t; ++i) {
                if (i<=0 && i%D==0) continue;
                int start=max(ceildiv(u-i,D),a-1);
                stock_by_residue[D][(i%D+D)%D]+=max(0,1+(M-i)/D-start);
            }
            if (D>1) {
                for (int b=0; b<D; ++b)
                    extra[D]=max(extra[D],stock_by_residue[D][b]-(b?Xd[D]:0));
            }
            running+=extra[D];
            if (running<=0) continue;
            for (int g=D; g<r; g+=D) {
                int hi=base;
                for (int d=2; d<=D; ++d) if (g%d==0) hi+=extra[d];
                if (hi<=0) continue;
                for (int b=t; b+g<=u; ++b) {
                    if (!stock_by_residue[D][b%D]) continue;
                    int value=base, I=stock_by_residue[1][0];
                    for (int d=2; d<=D; ++d) if (g%d==0) {
                        int count=stock_by_residue[d][b%d];
                        I+=count;
                        int e=count-(b%d?Xd[d]:0);
                        value+=(d==D?e:max(0,e));
                    }
                    if (value>0) finish(D,b,I);
                }
            }
        }
    }
};

void verify() {
    drawups();
    prepare();
    int peak=0;
    for (int x=0; x<X; ++x) {
        int start=-1000000;
        for (int m=0; m<=x; ++m) {
            int w=x-m, v=J[w+1]+K[m][w]+w;
            for (int d=1; d<=m; ++d) v+=gain[m/d][w/d];
            start=max(start,v);
        }
        for (int h=0; h<H; ++h) {
            int coarse=start-pairs(x)-pairs(h)+h+max(0,h-1);
            int excess[cap+1]{};
            for (int d=2; d<=max(x,cap); ++d) {
                int ordinary=(x/d)*ceildiv(h,d);
                if (d>cap) coarse+=ordinary;
                else {
                    int term=(1+(x+1)/d)*(1+h/d);
                    excess[d]=term-ordinary;
                    check(excess[d]>=0);
                    coarse+=term;
                }
            }
            peak=max(peak,coarse);
            for (int r=2; (x+h+r)/4<coarse; ++r) {
                int n=x+h+r;
                if (n<15) continue;
                check(n<cutoff);
                int a=minimum[n];
                if (x+r<a || h+r<a) continue;
                int value=coarse;
                for (int d=min(upper_step[n],r-1)+1; d<=cap; ++d) value-=excess[d];
                if (value<=n/4) continue;
                largest=max(largest,n);
                check(n<X);
                for (int m=0; m<=x; ++m) Case(n,m,x-m,h).verify();
            }
        }
    }
    cout << "One side: peak " << peak << ", through n=" << largest << ", "
         << direct << " profiles, " << details << " detailed, "
         << covers << " covers, " << trimmed << " final splits" << endl;
}
} // namespace lateral
} // namespace two_pairs

int main() {
    two_pairs::prepare_limits();
    two_pairs::triangle();
    two_pairs::cross::verify();
    two_pairs::lateral::verify();
}
