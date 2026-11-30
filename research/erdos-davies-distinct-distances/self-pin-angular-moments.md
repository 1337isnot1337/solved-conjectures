# Near-floor self pins control angular moments and the factor center

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This sharpens the center localization for the global palette, where the pin and anchor sets coincide.

Normalize an isosceles-free n-point set A to diameter one and centroid zero. Set K=Δ(A)−(n−1). Suppose K=o(n) along a sequence. Write p=r_p exp(i θ_p). For each fixed positive integer j the following holds for all sufficiently large n:
~~~text
|sum_p exp(i j θ_p)| = O_j(K),
|sum_p p^j| = O_j(K).
~~~
The bounds quantify the low angular frequencies, not the angular discrepancy at arbitrary growing frequencies.

If the self-pin circle factors of the [common-factor construction](concentric-circle-factors.md) exist, their common center a satisfies, for every fixed integer L≥2,
~~~text
|a| = O_L((K+1)/n · max(n^(1/(L+1)), sqrt(K+1))).
~~~
In particular for K+1=o(n^(1/21)), choosing L=41 gives |a|=O((K+1)n^(-41/42)). All points of A, not just those on the exact factors, lie within radial error O((K+1)n^(-41/42)) of a circle centered at a in this regime. This strengthens the earlier general anchor-side O((K+1)/sqrt(n)) estimate.

## 1. Use the whole pinned row, not just the centroid

The positive squared-distance palette has size n−1+K; every pin sees n−1 distinct positive labels. Two row sums differ by at most K, as the two missing sums of K labels each lie in [0,K]. Including the self zero does not affect the sum. Because the centroid is zero, the row sum at p equals n|p|² plus the sum of the squared norms, independent of p apart from the first term. Thus all |p|² are within K/n of their mean R². By the [near-floor rigidity theorem](finite-near-floor-limits.md) we have R→1/2, all points have positive radius for large n, and their angular empirical law tends weakly to uniform arclength.

Let T_j be the Chebyshev polynomial, defined by T_j(cos t)=cos(jt). At a pin p apply it to 1−d²/(2R²) for every distance d in its row, including the self zero. All the arguments lie in one fixed compact interval for large n. Squared norms differ from R² by O(K/n), so the cosine law gives
~~~text
T_j(1−|p−q|²/(2R²)) = cos(j(θ_p−θ_q)) + O_j(K/n)
~~~
uniformly, by boundedness of the derivative of T_j on that interval. The normalized sums of T_j over any two rows differ by O_j(K/n), since each row misses only K entries of the common palette after adding zero. Hence the function θ↦Re(exp(ijθ) conjugate(M_j)), with M_j the mean of exp(ijθ_q), has oscillation O_j(K/n) on the pin angles.

For fixed j and large n, the pin angles form a sufficiently fine constant mesh: each member of a finite cover by suitably short arcs of positive length has a pin by the uniform weak limit. Consequently the oscillation of that real sinusoid across pins is at least |M_j|, uniformly in the phase of M_j. This yields M_j=O_j(K/n). Finally r_p^j=R^j+O_j(K/n), uniformly, giving the asserted bound on the sum of p^j.

## 2. Exploit cancellation in a larger coefficient disk

Define H_j as in [the previous center-location note](locating-palette-circle-centers.md) with the anchor set Q=A. For the centered generating series S(u)=product_p(1+conjugate(p)u)^(-1), choose
~~~text
r = min(n^(-1/(L+1)), (K+1)^(-1/2)).
~~~
A fixed factor smaller than one can be inserted to keep all |p u|≤1/2. On the circle |u|=r, expand log S. Its linear term is zero by the exact centroid. The terms of degrees 2 through L are O_L(K r²), by the complex-moment bounds just proved. The tail is O(n r^(L+1)), since |p|≤1. Both bounds are O_L(1). Cauchy's estimate yields |H_l(0)|≤C_L r^(−l) for all l≥1.

The monic coefficient identity in the previous note now gives a coefficient of v^(j−l) of magnitude at most C_L (j/(n r))^l: use binom(j,l)≤j^l/l! and binom(n+l−1,l)≥n^l/l!. Geometric domination by the leading term places all roots in |v|≤O_L(j/(n r)). The factor-circle center is the conjugate of a root of H_(K+1), proving its bound.

If K+1=o(n^(1/21)), then sqrt(K+1)=O(n^(1/42)), so L=41 gives the stated rate. The radius deviation about the original centroid is O(K/n) since R→1/2. Moving the center costs at most |a| in every radius, proving the final all-point statement.

**Remaining gap.** The angular moment constants here depend on the fixed mode. The center and thickness improvements do not by themselves rule out a growing number of exact radii or tightly packed angular clusters. No polynomial unconditional improvement of the additive floor or solution to the general conjecture is claimed.
