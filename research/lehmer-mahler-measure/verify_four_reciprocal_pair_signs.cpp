// Integer interval certificate for sign products on four reciprocal pairs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <string_view>
#include <vector>
using Int = std::int64_t;
using Wide = __int128_t;
constexpr Int unit = 1 << 24;
constexpr unsigned max_depth = 9;
constexpr int first_exponent = -96, last_exponent = 128;
using Box = std::array<int, 4>;

Int floor_div(Wide value, Int denominator) {
    if (denominator <= 0) std::abort();
    return static_cast<Int>(value >= 0 ? value / denominator :
                            -((-value + denominator - 1) / denominator));
}
Int ceil_div(Wide value, Int denominator) { return -floor_div(-value, denominator); }

struct Interval { Int lo, hi; };
Interval integer(Int x) { return {x * unit, x * unit}; }
Interval rational(Int a, Int b) { return {floor_div(Wide(a)*unit,b),ceil_div(Wide(a)*unit,b)}; }
Interval operator+(Interval a, Interval b) { return {a.lo+b.lo,a.hi+b.hi}; }
Interval operator-(Interval a) { return {-a.hi,-a.lo}; }
Interval operator-(Interval a, Interval b) { return a + -b; }
Interval times(Interval a, Int factor) {
    return factor >= 0 ? Interval{a.lo*factor, a.hi*factor} : -times(a,-factor);
}
Interval divide(Interval a, Int denom) { return {floor_div(a.lo,denom),ceil_div(a.hi,denom)}; }
Interval operator*(Interval a, Interval b) {
    Wide ll=Wide(a.lo)*b.lo, lh=Wide(a.lo)*b.hi;
    Wide hl=Wide(a.hi)*b.lo, hh=Wide(a.hi)*b.hi;
    return {floor_div(std::min({ll,lh,hl,hh}),unit),ceil_div(std::max({ll,lh,hl,hh}),unit)};
}
Int abs_upper(Interval a) { return std::max(-a.lo,a.hi); }

Int isqrt(Int n) {
    Int lo=0, hi=2*unit+1;
    if(n<0 || Wide(hi)*hi<=n) std::abort();
    while (hi-lo>1) {
        Int mid=(lo+hi)/2;
        if (Wide(mid)*mid<=n) lo=mid; else hi=mid;
    }
    return lo;
}
Interval square_root(Interval x) {
    Int lo=isqrt(x.lo*unit), hi=isqrt(x.hi*unit);
    return {lo,hi+(hi*hi<x.hi*unit)};
}
Interval positive_ratio(Interval a, Interval b) {
    if(a.lo < 0 || b.lo <= 0) std::abort();
    return {floor_div(Wide(a.lo)*unit,b.hi),ceil_div(Wide(a.hi)*unit,b.lo)};
}

struct Phase { Interval c,s; };
Phase multiply(Phase a, Phase b) {
    return {a.c*b.c-a.s*b.s,a.s*b.c+a.c*b.s};
}
std::array<std::vector<Phase>,max_depth+1> grid;
std::array<Interval,last_exponent-first_exponent+1> heights, weights;
Interval log_two;

void initialize() {
    // log(2)=2*atanh(1/3). The positive tail after exponent 19 is <1/unit.
    log_two=integer(0);
    Int power_of_three=3;
    for (Int j=0;j<10;++j) {
        log_two=log_two+rational(2,(2*j+1)*power_of_three);
        power_of_three*=9;
    }
    if(Wide(9)*unit>=Wide(4)*21*power_of_three) std::abort();
    ++log_two.hi;

    Interval root=integer(2);
    for(int i=0;i<4;++i) root=square_root(root);
    std::array<Interval,16> powers;
    powers[0]=integer(1);
    for(int i=1;i<16;++i) powers[i]=powers[i-1]*root;
    auto power_two=[&](int j) {
        int quotient=static_cast<int>(floor_div(j,16));
        Interval base=powers[j-16*quotient];
        return quotient>=0 ? times(base,Int(1)<<quotient) : divide(base,Int(1)<<-quotient);
    };
    for(int j=first_exponent;j<=last_exponent;++j) {
        heights[j-first_exponent]=power_two(j);
        weights[j-first_exponent]=power_two(-j);
    }

    Phase step{integer(0),integer(1)};
    for(unsigned d=0;d<=max_depth;++d) {
        int n=1<<d;
        // The primitive angle is pi/(2n). Build its first quadrant, then rotate.
        std::vector<Phase> quadrant{{integer(1),integer(0)}};
        for(int i=1;i<n;++i) quadrant.push_back(multiply(quadrant.back(),step));
        for(int i=0;i<4*n;++i) {
            Phase v=quadrant[i%n];
            for(int turn=0;turn<i/n;++turn) v={-v.s,v.c};
            grid[d].push_back(v);
        }
        Interval next_c=square_root(divide(integer(1)+step.c,2));
        step={next_c,positive_ratio(step.s,times(next_c,2))};
    }
}

int choose_exponent(Int target) {
    // This choice only controls speed. Every listed exponent gives a valid tangent.
    auto it=std::lower_bound(heights.begin(),heights.end(),target,
                             [](Interval h,Int x){return h.lo<x;});
    int i=static_cast<int>(it-heights.begin());
    if(i==0) return first_exponent;
    if(i==static_cast<int>(heights.size())) return last_exponent;
    if(target-heights[i-1].lo < heights[i].lo-target) --i;
    return first_exponent+i;
}

int factor_weight(bool centered, int level, bool sine, unsigned sign_mask) {
    if (centered) return level == 1 ? 12 : 7;
    if (level == 1) return 24;
    if (sine) return 6;
    if (sign_mask == 0) return 2;
    return __builtin_popcount(sign_mask) == 2 ? 0 : 21;
}

Int upper(const Box& cell, unsigned depth, bool centered) {
    int n = 1 << depth;
    Interval radius{0, rational(355, 226*n).hi};
    Interval radius_squared = radius*radius;
    std::array<Interval,4> gradient{};
    Interval bound{};
    int exponent_sum = 0;
    for (int k=1; k<=2; ++k) {
        std::array<Phase,4> z;
        for (int j=0; j<4; ++j) z[j]=grid[depth][(k*(2*cell[j]+1))%(4*n)];
        for (int sine=0; sine <= (centered ? 0 : 1); ++sine) {
            std::array<Interval,4> linear{}, values, derivatives;
            Int derivative_bound=0;
            for (int j=0; j<4; ++j) {
                values[j]=times(sine ? z[j].s : z[j].c, 2);
                derivatives[j]=times(sine ? z[j].c : -z[j].s, 2*k);
                derivative_bound+=abs_upper(derivatives[j]);
            }
            Int shift=(Interval{0,derivative_bound}*radius + times(radius_squared,4*k*k)).hi;
            for (unsigned bits=0; bits < (centered ? 16u : 8u); ++bits) {
                int weight = factor_weight(centered, k, sine, bits);
                if(weight==0) continue;
                Interval sum = integer(centered ? 1 : 0);
                for(int j=0;j<4;++j) sum=sum+times(values[j],(bits & (1<<j)) ? -1:1);
                // A sign fixed on the box turns the absolute value into a linear form.
                bool pinned=(sum.lo>shift || sum.hi < -shift);
                Int height=abs_upper(sum) + (pinned ? 0 : shift);
                int exponent=choose_exponent(height);
                exponent_sum+=weight*exponent;
                Interval inverse=times(weights[exponent-first_exponent],weight);
                bound=bound-integer(weight);
                if (pinned) {
                    Int sign=sum.lo>0 ? 1 : -1;
                    if (centered) bound = bound + times(inverse, sign);
                    for(int j=0;j<4;++j) linear[j]=linear[j]+times(inverse,(bits & (1<<j)) ? -sign : sign);
                } else {
                    bound=bound+Interval{0,height}*inverse;
                }
            }
            for(int j=0;j<4;++j) {
                bound=bound+linear[j]*values[j]+times(Interval{0,abs_upper(linear[j])}*radius_squared,k*k);
                gradient[j]=gradient[j]+linear[j]*derivatives[j];
            }
        }
    }
    if (centered) {
        // The centered proof adds the harmonic potential to the log product.
        for (int j=0; j<4; ++j) {
            for (int harmonic : {2, 4}) {
                int coefficient = harmonic == 2 ? -16 : -12;
                Phase phase = grid[depth][harmonic*(2*cell[j]+1) % (4*n)];
                bound = bound + times(phase.c, coefficient)
                              + times(radius_squared, -coefficient*harmonic*harmonic/2);
                gradient[j] = gradient[j] + times(phase.s, -harmonic*coefficient);
            }
        }
    }
    for(Interval v:gradient) bound=bound+Interval{0,abs_upper(v)}*radius;
    return (bound+divide(times(log_two,exponent_sum),16)).hi;
}
std::array<std::uint64_t,max_depth+1> visited{},certified{};
Int worst=std::numeric_limits<Int>::min();
void visit(const Box& cell,unsigned depth, bool centered) {
    // Permutations sort [0, pi]; simultaneous theta -> pi-theta reflects its sum.
    if (!std::is_sorted(cell.begin(),cell.end()) || cell.front()+cell.back()>(1<<depth)) return;
    ++visited[depth];
    Int result=upper(cell,depth,centered);
    int total_weight = centered ? 304 : 518;
    if(result<total_weight*log_two.lo-unit) {
        ++certified[depth];
        worst=std::max(worst,result);
        return;
    }
    if(depth==max_depth) {std::cerr<<"unresolved box at maximum depth\n";std::exit(1);}
    for(int bits=0;bits<16;++bits) {
        Box sub;
        for(int i=0;i<4;++i) sub[i]=2*cell[i]+((bits>>i)&1);
        visit(sub,depth+1,centered);
    }
}

int main(int argc, char** argv) {
    bool centered = argc == 2 && std::string_view(argv[1]) == "--center";
    if (argc != 1 && !centered) {
        std::cerr << "usage: four-pair-signs [--center]\n";
        return 2;
    }
    initialize();
    visit({},0,centered);
    for(unsigned i=0;i<=max_depth;++i) if(visited[i])
        std::cout<<i<<" "<<visited[i]<<" "<<certified[i]<<"\n";
    std::cout<<"largest certified upper numerator "<<worst<<" / "<<unit<<"\n";
    if (centered) std::cout << "all cells prove corrected log weighted product < 304 log(2) - 1\n";
    else std::cout << "all cells prove log weighted product < 518 log(2) - 1\n";
}
