# Kelly–Ulam: an exponential exact range and the full tableau edge window

**2026-12-18, #1643. Restricted research.** A small change in the unblown selector makes the ordinary deck formula exact up to exponentially many deletions in the port count. It also gives a two-sided Tracy–Widom window. Neither conclusion resolves ordinary reconstruction or claims optimality among graph pairs.

Let t=2h≥12 with h even, C=binom(t,h), and S=floor(C/(h+1)). Start with the [unblown selector](UNBLOWN-SELECTOR-CORE-CARDS.md). Replace its universal marker by a clique of S universal vertices. Attach q marker leaves to one designated member of this clique, and retain the consecutive positive port loads in the two parity placements. The bare order is b=2C+t+S, an increase of only O(C/t).

## 1. Recognition through r≤S

An original state has degree S+h²+h+1 in the core. A port has degree S+C. After r≤S deletions the surviving core still has minimum degree at least two, so it equals the 2-core of the ordinary card. A port degree is at least C, which exceeds the largest state degree S+h²+h+1. In fact C−S≥(6/7)C and C≥binom(2h,3)>2(h²+h+1) for h≥6. A port originally misses C states, and a state misses at least 2C−2−h² other states. Both numbers exceed r. Thus the surviving universal clique, ports, and states are identifiable intrinsically, including when the clique is gone. Counts of neighbors outside the 2-core recover the surviving port loads and the total surviving attached marker load.

## 2. A surviving path to a complement detects parity

The earlier proof used connectivity of all surviving supports. That is stronger than needed. It suffices that a complementary pair is joined by one path of single exchanges through nonempty supports. Fix any shortest such path in the full Johnson graph; its vertex count is h+1. Under a uniform coordinate permutation, each given vertex on the path is uniform among the C supports. At most floor(r/2) supports are empty, since each such support loses both states. The probability the translated path hits any empty support is at most

    (h+1)floor(r/2)/C ≤ 1/2.

Thus at least one such path survives. When at most one port is omitted and all residual loads are distinct, any isomorphism of cards extends its port correspondence uniquely to a permutation σ of all ports. Each surviving state's full support is recovered from the visible support and the known size h. Along the surviving exchange path the comparison signs δ_S agree, by the edge/nonedge test on any available pair of states. The endpoint complement test then forces sgn(σ)=+1. This works even if other surviving supports disconnect from the chosen path. Consequently opposite assignments of distinct residual symbols still have disjoint ordinary card types.

## 3. Exact overlap with the marker clique

In the [determinant formula](SMALLER-DECK-DETERMINANT.md), replace the marker flag by d, the number of omitted clique vertices, and m₀, the total surviving attached marker load. Put k=j+d+u where j is the number of omitted ports and u the number of omitted states. The marker polynomial in the bucket is

    W_(d,m₀)(z) =
      binom(S−1,d) binom(q,m₀) z^(q−m₀)
      + 1_(m₀=0) binom(S−1,d−1) (1+z)^q.

Binomial coefficients are zero outside their natural ranges, and 0≤m₀≤q. The first term keeps the designated host; the second deletes it. When m₀=0 the host's presence is not observable and these terms must be combined before coefficient extraction. For given visible bucket, deleted state set and port assignment, the entire remaining marker part is determined up to isomorphism: the surviving universal vertices are twins in the core, and at most one bears leaves. The total number of isolates is n−r minus the surviving core and attached leaves, so the two possibilities really belong to one bucket. The same zero-weight repeated-symbol argument and distinct-symbol determinant argument apply. Thus the sum of binom(2C,u) times the absolute coefficient of W det B, with the same starred and ordinary port columns, gives exact D_r for every 1≤r≤S. No distinction between orphan leaves of different hosts is used.

The star-column comparison still holds because W has nonnegative coefficients and does not depend on the port columns. With every port present, the sum over marker and state choices is still exactly the binomial convolution with B=b−t+q: every c-subset of nonport vertices contributes once, and each no-star determinant has nonnegative coefficients. The pure-core formula also holds, replacing the number of nonports by b−t.

## 4. The right and left sides of the critical window

Choose t as before from log₂ n−(3/2)log₂ log₂ n with a downward rounding to a multiple of four, and take m,q by Euclidean division using the new b. Then q<t, b=O(n/t²), and m∼n/t. Every fixed O(t²) deletion range lies below S for large t. The [quadratic asymptotic argument](SMALLER-DECK-TRACY-WIDOM-RATE.md) now applies uniformly on each range 1≤r≤A t² with fixed A>0: its falling-factor error is exponentially small, its nonport factorial majorant is uniform for bounded √r/t, and the star contribution is o(1) at the normalization I_r/t^r. In particular put

    r = t²/4 + s t^(4/3) + o(t^(4/3)),    α=t² b/n,

for any fixed real s, rounding r to an integer. Then the scaled tableau cutoff argument tends to −2^(4/3)s, while √(r/t²)−r/t²→1/4. Therefore

    D_r / binom(n,r)
      = (I_r/t^r) · (exp(α/4) F₁(−2^(4/3)s) + o(1)).

Here F₁ is the GOE Tracy–Widom CDF, as in [Baik–Rains, Theorem 3.4](https://arxiv.org/pdf/math/9905084v4#page=16). The expression is now valid also for s>0. Above the window at a fixed r/t²>1/4, the same normalization gives a vanishing factor, not a relative equivalent for that tail. The exponential range concerns exact counts, not a uniform Tracy–Widom approximation across that range.

## Sources and audit

The one-deletion parity mechanism is prior [Ivanov](https://arxiv.org/abs/2608.11930v1), for a separate extremal question. The limiting tableau law is entirely due to Baik and Rains. The path argument uses only transitivity on supports and a union bound, and no Hamiltonicity or global connectivity theorem is needed in the punctured support graph. [Groenland et al.](https://arxiv.org/abs/2103.13359) give current smaller-deck context. The direct source check did not establish a prior identical formula or an accepted resolution of general Kelly–Ulam. Self-audit checked the marker's zero-load ambiguity, double deletion of an orientation fiber, and the much smaller range of the asymptotic than the exact count. No priority claim, independent review, formal verification, or main promotion.
