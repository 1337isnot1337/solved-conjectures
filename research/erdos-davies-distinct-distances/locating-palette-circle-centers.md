# Palette-circle centers lie near the anchor centroid

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). The [common circle-factor argument](concentric-circle-factors.md) determines more than concentricity: it locates the center, and in a two-sided setting this removes the circle exception.

**Theorem.** Let P,Q be disjoint linear-sized subsets of an isosceles-free n-point planar set A. If their cross palette has size at most min(|P|,|Q|)+K, the centroids of P,Q are separated by a fixed positive fraction of diam(A), and K+1=o(n^(1/21)), then Δ(A)/n tends to infinity. In particular this applies to two shrinking macroscopic clusters of comparable cardinality with sufficiently small one-sided slack in both directions. The theorem does not require their radii or diameters to be comparable.

## 1. Locate the zeros of the center polynomial

Use the notation in the [common center proof](concentric-circle-factors.md). For any finite anchor set of m points in the complex plane, translate its centroid to zero, put M=max_i |q_i|, and write
~~~text
H_j(v) = h_j(v−conjugate(q_1),...,v−conjugate(q_m)).
~~~
Every root of H_j is in the disk of radius O(j M/sqrt(m)) about zero, with an absolute constant. If M=0 the assertion follows directly. For m≥4 and M>0, the generating function for the coefficients H_l(0) is
~~~text
S(u) = product_i(1+conjugate(q_i) u)^(-1).
~~~
On |u|=1/(M sqrt(m)), expand the logarithms. Their linear terms sum to zero by centering, and their higher terms are uniformly O(m M² |u|²)=O(1), since M|u|≤1/2. Cauchy's coefficient bound gives |H_l(0)|≤C_0(M sqrt(m))^l for all l≥1, with one absolute C_0.

By the derivative identity for H_j and its leading coefficient, the coefficient of v^(j−l) in its monic normalization is
~~~text
binom(j,l) H_l(0) / binom(m+l−1,l).
~~~
This is at most C_0(j M/sqrt(m))^l in modulus. At radius larger than a sufficiently large constant times j M/sqrt(m), the sum of the absolute lower terms is less than the leading term by a geometric-series bound. There is no root outside that disk.

Undoing translation and conjugation, the common circle-factor center lies within O((K+1) diam(Q)/sqrt(|Q|)) of the centroid of Q. Indeed it is a root of the lowest vanishing harmonic H_(K+1), not merely of the high multiplicity polynomial. This anchor-side estimate is independent of how the pins themselves are arranged.

## 2. Two near-full lists eliminate the concentric exception

Suppose Δ(A)≤Cn along a subsequence and normalize diam(A)=1. Apply the polynomial-slack [circle-factor theorem](concentric-circle-factors.md) in both orientations. All but o(n) pins in P lie on at most K+1 circles about a center close to the centroid of Q. Conversely all but o(n) pins in Q lie on at most K+1 circles about a center close to the centroid of P. The center errors tend to zero since K+1=o(n^(1/21)); the centers are distinct by the assumed centroid separation.

Each family therefore has one circle containing Ω(n/(K+1)) of its pins. The two circles are not concentric. [Pach–de Zeeuw, Theorem 1.2](https://arxiv.org/pdf/1308.0177) gives Ω((n/(K+1))^(4/3)) distinct cross lengths between them: both sets have at least that many points on their degree-two curves, and the two other terms in the minimum of that theorem are larger. Since K+1=o(n^(1/21)), this lower bound exceeds Cn for large n. This contradicts the bounded-palette hypothesis and proves the theorem.

## 3. An additional radius-count test

For a fixed candidate center a let l be the largest index between 0 and K for which H_l(conjugate(a)) is nonzero. Such an index exists because H_0=1. In c_(K+1) restricted to a circle of radius R about a, consider the coefficient of angular frequency l and divide it by R^l. It is a polynomial in R² of degree at most K+1−l. Its leading coefficient, up to the sign (−1)^(K+1), is
~~~text
binom(m+K,K+1−l) H_l(conjugate(a)).
~~~
To see this, write j=K+1. A term with b negative-frequency factors needs l+b positive-frequency factors, bringing R^(l+2b). The j−l−2b other slots contribute at most that many further powers of R² from constant angular terms, and any nonconstant numerator term lowers the degree further. Hence the top degree R^(2(j−l)) after division comes only from b=0, constant numerator, l positive-frequency factors, and all remaining denominator slots choosing R². In this reduced product, factor out (1+u R²)^(-m) and sum the complete homogeneous polynomials in the positive-frequency terms; the coefficient above follows by expanding (1+u R²)^(-m−l).

Thus there are at most K+1−l distinct positive radii at this center. In particular if H_K is nonzero there, at most one radius survives. The argument does not force l close to K; vanishing lower harmonics remain possible. In the self-pin problem both anchor and pin sets have the same centroid, so the two-sided center-separation route also does not apply. The general conjecture remains open.

The [checker](verify_palette_center_location.py) tests the monic coefficient formula and the highest radial coefficient symbolically over Gaussian integers.
