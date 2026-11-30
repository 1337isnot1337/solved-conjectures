# Atomic limits and a three-halves barrier for macroscopic chains

Partial result for the [Erdős–Davies conjecture (#657)](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This checkpoint uses the entire weak limit of the distance palette and rules out the common-center alternative below a fixed palette density.

**Theorem.** Consider a sequence of diameter-one isosceles-free planar n-point sets with a component of diameter at least λ>0 when edges of length at most s≤K/n are allowed. If some length at most s occurs on at least δn ordered edges, for fixed K and δ>0, then
~~~text
liminf Δ(A)/n ≥ max(3/2, 1+δ).
~~~
Neither a circular limit nor a line-null limit is assumed. The result only treats configurations with both a macroscopic component and a popular short distance.

## 1. A common limiting measure dominates all pinned profiles

Translate the sets into a common compact disk. On any subsequence with Δ(A)/n bounded, take further subsequential weak limits
~~~text
μ_n = (1/n) sum_(x in A) point_mass(x)    → μ,
ν_n = (1/n) sum_(d in D(A)) point_mass(d) → ν.
~~~
Here D(A) is the set of exact positive distances. If q belongs to the support of μ, choose points q_n in A tending to q. The distance-to-q_n pushforward of μ_n is bounded above as a measure by ν_n plus the mass 1/n at zero: all positive distances from a pin are distinct. Test against nonnegative continuous functions and pass to the limit, using uniform convergence of the distance maps on the common disk. This gives
~~~text
(dist(q, ·))_# μ ≤ ν   for every q in supp(μ).
~~~

Suppose c is an atom of mass α>0. For each q in the support of μ, the last inequality implies ν({|q−c|})≥α. Since ν is finite, the set of exact limiting radii about c is finite (at most ν([0,1])/α, including zero). Thus μ is supported on finitely many concentric circles and their center. If μ has two distinct atoms, apply this to both centers: the intersection of the two finite unions of concentric circles and points is finite. Hence either μ is atomless, μ has exactly one atom with the rest of its support on finitely many concentric circles, or μ is supported on finitely many points.

## 2. The mixed atomic and diffuse case costs at least 3/2

Suppose μ has exactly one atom c of mass α<1. Let r_1,...,r_j be the distinct positive radii of its support, and let a_i be the μ-mass of the corresponding circle. Each a_i is positive: the radii are finitely many and a point in the support has positive mass in every neighborhood. Their sum is 1−α.

The pin at c gives ν({0})≥α and ν({r_i})≥a_i. A pin on the circle of radius r_i sees the central atom at distance r_i, so ν({r_i})≥α too. For any pin different from c, the nonatomic part of μ pushes forward to a nonatomic measure: each distance fiber meets each supporting circle in at most two points, apart from the center pin which was excluded. Therefore the nonatomic part of ν has mass at least 1−α. Combining the disjoint atomic and nonatomic contributions gives
~~~text
ν([0,1]) ≥ 1 + sum_i max(a_i, α)
          ≥ max(2−α, 1+α)
          ≥ 3/2.
~~~
The constant 3/2 is sharp for these measure-domination inequalities in isolation. Take μ to be half point mass at c and half uniform arclength on a circle centered there, of radius R≤1/2. Take ν to have masses 1/2 at 0 and R plus half the chord-length distribution from a single pin on that circle. Rotational invariance shows that ν dominates the pinned profile at every point of the support. This is a limiting measure model, not a realizable few-distance sequence.

## 3. Why a macroscopic microscopic-step component forces the mixed case

Pass to the liminf subsequence; nothing is needed if the ratios tend to infinity. The [common-center theorem](common-chain-center.md) puts all but o(n) endpoints of the given short matching within o(1) of some c_n in A. Passing to a further subsequence with c_n tending to c gives an atom of mass α≥δ in μ.

On the other hand, the limit cannot be supported on a finite set F. Choose diameter endpoints x_n,y_n in the macroscopic component, and pass to limits x,y with |x−y|≥λ. Choose t strictly between 0 and |x−y| that differs from all the finitely many values |f−x| for f in F. Choose a fixed η>0 small enough that the interval [t−2η,t+2η] lies in (0,|x−y|) and avoids those values. Along a simple path from x_n to y_n, distances from x_n change by at most s. Take the portion ending at the first vertex with distance at least t+η, starting just after the last previous vertex with distance at most t−η. For s sufficiently small this portion has at least 2η/s−1 distinct vertices in the closed annulus [t−η,t+η+s] about x_n. These lie in the fixed closed annulus [t−2η,t+2η] about x for large n. They give it positive limiting mass, at least 2η/K, contradicting that it misses F. Thus there is exactly one atom and a nonzero diffuse part. The inequality in Section 2 and α≥δ prove the theorem.

**Remaining gap.** The old small-step result located a center but could not rule out a macroscopic atom there. The present theorem excludes that alternative when the palette ratio is strictly below 3/2. At larger ratios, measure domination permits precisely the kind of center-plus-circle limit found by the geometry. At any ratio this argument still requires a macroscopic short-step component and a popular short distance.

The [checker](verify_atomic_palette_bound.py) checks the finite versions of pinned-measure domination, the mass optimization, and the crossing bound with exact arithmetic. They are not used as proof.
