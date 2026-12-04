# Exact distance ties on parabolic sides

**Erdős dot 1 research checkpoint for [#982](https://www.erdosproblems.com/982), [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318).** No reservation, full resolution or publication claim. The [rounded-triangle obstruction](normal-chord-obstruction.md) only guarantees continuous distance coincidences. This note tests whether many exact ties can survive on parabolic sides, including the symmetric choice of three mutually 120-degree axis vectors.

**Partial theorem.** Let P be any n-point set in the plane covered by J distinct nondegenerate parabolas with pairwise nonparallel axis lines. Some pin determines at least

    n−1−O(J^(9/7)n^(5/7) + J^(3/2)n^(1/2))

distinct distances. The constant is absolute, with no convexity, separation, minimum angle or curvature restriction. In particular, a fixed number of such parabolic sides contributes only O(n^(5/7)) missed distances at a suitable pin. If J=o(n^(2/9)), a pin determines n−o(n) distances. Convex sets without this carrier assumption remain outside the theorem.

## 1. Irreducibility for all relevant grids

Write the pin as P(t)=A t²+B t+C, where A and B are nonzero real perpendicular vectors, and the two bases as Q(u)=b u²+e u+V and W(v)=c v²+f v+Z in their respective axis coordinates. Here e,f are unit tangent vectors at the corresponding vertices and perpendicular to b,c. Use the complex bilinear dot product throughout. The difference of squared distances is

    F(t,u,v) = |Q(u)|²−|W(v)|²−2P(t)·[Q(u)−W(v)].

It is quadratic in t: the t² coefficient is not identically zero since a parabola is not contained in an affine line. For distinct base parabolas this polynomial is primitive in t over C[u,v]. Indeed any simultaneous zero of its t and t² coefficients has Q(u)=W(v), since A and B span the plane, and distinct complex parabolas intersect only finitely often. A common nonconstant factor would have a curve of such zeros. For equal base parabolas divide F by u−v to get E; this loses no triples with distinct bases. The same coefficient argument gives primitivity, since the divided vector difference in that case is e+b(u+v), which never vanishes.

For distinct bases put u=U/s, v=1/s, t=T/s, and multiply F by s⁴. Its reduction modulo s over C(U)[[s]] is

    |b|² U⁴−|c|² − 2 A·(b U²−c) T².

The quadratic coefficient is not identically zero because b,c are nonparallel. The ratio of the constant coefficient to the negative quadratic coefficient is not a square in C(U): the numerator has four distinct roots, and the denominator has at most two. So the reduction is irreducible in C(U)[T]. The leading coefficient is a unit in C(U)[[s]], so by monic normalization and Gauss's lemma the lifted polynomial is irreducible over C(U)((s)). The substitutions identify the original coefficient field with C(U,s), so primitivity proves irreducibility over C[t,u,v].

For equal bases with A·b≠0, divide the same leading expression by U−1. The ratio of the resulting constant coefficient to the negative quadratic coefficient is a nonzero multiple of U²+1, again nonsquare. Thus the same argument applies to s³E after the substitution. For equal bases with A·b=0, use u=U/s², v=1/s², t=T/s³ and multiply E by s⁶. Here A·[e+b(u+v)]=A·e≠0, the term linear in T has order at least s, and the reduction is

    |b|²(U+1)(U²+1) − 2(A·e) T².

Its ratio has simple roots, so is nonsquare. This handles perpendicular axes as well as aligned pin/base axes.

## 2. A simple moving branch excludes the additive case

Put D_Q(t,u)=|P(t)−Q(u)|² and likewise D_W. It suffices to find a simple critical point u₀(t) of D_Q in u for generic t, moving with t, together with a local lift v₀(t) of the critical value through a noncritical point of D_W such that v₀ also moves. For identical bases the lift must differ from u₀. On this patch solve F=0 as a graph v=v(t,u). One has

    v_u = (D_Q)_u/(D_W)_v,     v_t(t,u₀(t)) = v₀'(t).

At a generic point of the critical branch, the ratio v_t/v_u has a simple pole along u=u₀(t). Therefore the rational differential invariant ∂t∂u log(v_t/v_u) has a double pole there: the contribution of the pole is the mixed derivative of −log(u−u₀(t)), with nonzero leading coefficient because u₀'≠0. This contradicts the additive form, where implicit differentiation in separate one-variable coordinates gives a ratio of a function of t to a function of u. A rational identity from an additive patch would extend to the entire irreducible surface. The same argument applies to E, since this local patch avoids the removed diagonal. The equation depends on all three variables (also witnessed by the generic v(t,u) graph and its derivatives).

In axis coordinates write Q(u)=V+e u+a n u², with n a unit normal and a nonzero real. Set X(t)=e·(P−V), Y(t)=n·(P−V). The quartic and its critical equation are

    D_Q=(u−X)²+(a u²−Y)²,
    2a²u³+(1−2aY)u−X=0.

The coefficients of t² in X,Y are α=e·A and η=n·A, and the coefficient of t in X is β=e·B. If η≠0, scaling u=t z gives three simple limiting roots 0 and ±sqrt(η/a). Thus there is one bounded critical branch and two moving branches u=C₀ t+O(1), C₀=±sqrt(η/a), in complex local coordinates near t=∞. The bounded branch has critical value |A|²t⁴+O(t³). For the moving branches, the critical equation gives a u²−Y=(X−u)/(2au)=O(t), and their critical values are

    α²t⁴ + 2α(β−C₀)t³ + O(t²).

If η=0, then Y=O(t) and X has order t²; all three roots have u=O(t^(2/3)), as seen by scaling the cubic, and all critical values divided by t⁴ tend to |A|².

For distinct, nonparallel bases, choose a moving critical value not shared by the other quartic, swapping bases if necessary. At most one η is zero; in that case use the pair from the other quartic, whose leading coefficient is strictly below |A|². When both η are nonzero, any difference of the two α² suffices. If the α² agree, the two unoriented tangent lines are different and make equal unsigned angles with A. Neither α vanishes. Because B is perpendicular to A, the two products αβ are nonzero and opposite (write the tangent directions as (cos θ, ±sin θ) in axes parallel to A,B). Hence the means of the two t³ coefficients, 2αβ, differ between quartics. At least one of the two coefficients from Q is absent in W, since within either pair the coefficients are distinct. This includes symmetric axis choices; it does not require choosing a generic triple of directions. A critical value so chosen has four simple lifts in W. At least one lift moves, since otherwise all four roots would be constant, contrary to the normalized quartic's u² coefficient (1−2aY)/a² varying in t for a genuine parabolic pin. The same statement holds using v and W's parameters for the lift.

For identical bases choose any moving critical branch. Such a branch exists because the critical cubic's coefficients vary, and the roots are simple for generic t. To verify simplicity, if η≠0 use the three simple limiting roots above; if η=0, the scaling t^(2/3) gives a cubic in the scaled variable with nonzero constant and no other lower terms in the limit, hence also three simple roots. Their critical values are pairwise distinct for generic t: a shared value would give the quartic minus that value the form a²(u−r)²(u−s)²; its zero cubic term forces r=−s, and then its linear term −2X would vanish. X(t) is not identically zero. A moving critical root u₀ therefore has two other simple lifts v₁,v₂, and v₁+v₂=−2u₀ since the quartic is depressed. At least one of them moves. This completes the nonadditivity check.

## 3. Quantitative exact ties and the gap to the full problem

Partition the vertices arbitrarily among their carriers and write m_i for sample sizes. Every ordered triple of distinct pin/base sites with equal pinned distances is counted by the surface for its three samples. Each surface has bounded degree, and its irreducibility and nonadditivity were checked above. [Solymosi–Zahl, Theorem 1.4](https://arxiv.org/pdf/2211.13294#page=2) gives O((abd)^(4/7)+b√d) zeros over real parameter sets of sorted sizes a≤b≤d. Summing the first term costs at most (∑m_i^(4/7))³≤J^(9/7)n^(12/7); summing the second costs at most a constant times J(∑m_i)(∑√m_i)≤J^(3/2)n^(3/2). Each deficit in a pin's distance count is at most its count of ordered ties. Divide the total by n to obtain the result. For a fixed cover, the number of pins missing at least c n distances is O_c(n^(5/7)) (constant also depends on J).

The branch argument controls exact ties even when the continuous shape allows four intersections. It does not transfer to arbitrary convex arcs by approximation: exact coincidences may disappear under perturbation, so replacing the carrier is not a valid operation on a candidate counterexample. Parallel distinct parabolas are not covered here; equal axes defeat the leading-coefficient distinction, and additional terms or a different obstruction are needed. Related primary work: [Pach–de Zeeuw](https://arxiv.org/abs/1308.0177) counts global distinct distances on algebraic curves; [Solymosi–Zahl](https://arxiv.org/abs/2211.13294) supplies the Cartesian-grid bound used here. The [single-curve argument](CURVATURE.md) uses a different diagonal method. No priority over unpublished or unindexed results is asserted. The live problem and discussion again failed to load through web search; no claim clock started.
