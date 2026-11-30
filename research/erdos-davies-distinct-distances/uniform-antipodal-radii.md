# The near-diameter row law forces uniform antipodal cancellation

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182).

Normalize to diameter one and centroid zero. Let δ=(Δ−n+2)/n→0, let R be the root mean squared radius, and write e=√δ and z_p=(|p|−R)/δ. For each fixed C>0:
- uniformly over pairs with angular separation at most Ce, z_p−z_q=o(1);
- uniformly over pairs within angular error Ce of antipodality, z_p+z_q=o(1).

In particular, 1−2R=o(δ). These are pointwise conclusions including exceptional pins and the pair realizing the diameter; they do not rule out a nonzero slowly varying odd radial profile.

## 1. Every pair of opposite angular patches has Lipschitz tangent profiles

The [occupied-center discrepancy theorem](angular-gap-transfer.md) gives global arc discrepancy O((δ log(2/δ))^(2/3))=o(e), and every angle is within o(e) of an input angle. In particular every pin, not just almost every pin, has Ω(ne) points at angular distance ≤e from its antipode, and O(ne) within any fixed multiple of e from that antipode. The proof of the [local radial comparison](antipodal-radial-compression.md#2-compare-a-truncated-row-before-and-after-turning-the-pin) therefore applies to every pin. In scaled marks it gives, for angular separation α≤e,
~~~
|z_p−z_q| ≤ C₀(e + α/e).
~~~
The z_p are uniformly bounded by the radial row-sum estimate.

Choose any sequence of angles θ₀, which may vary with n. Around θ₀ and θ₀+π use the rescaled coordinate t = signed angle from the center divided by e. Every bounded interval of t is asymptotically densely sampled. Along a subsequence, the marks in the two patches tend to functions U(t) and V(t), uniformly at input points in any fixed compact interval. One construction picks a nearest input angle for each rational t, extracts pointwise limits at all rational t in both patches, then extends continuously. The local comparison shows that the limits are bounded and C₀-Lipschitz for increments of at most one, hence globally Lipschitz. The same comparison against a finite fine rational mesh gives the asserted uniform convergence on compact intervals, regardless of how representatives with coincident angles are chosen. The rescaled unweighted angular point counts divided by ne tend locally to Lebesgue measure divided by 2π in both patches, by the o(e) discrepancy.

## 2. Each tangent pin sees the unperturbed quadratic sublevel volumes

Fix t and choose a pin approaching t in the first patch. For a point with coordinate s in the opposite patch, the [near-diameter expansion](diameter-tail-law.md#2-first-order-radial-marks-cancel-in-the-pocket) yields on bounded windows
~~~
(2R−distance)/δ → (s−t)^2/8 − U(t)−V(s),
~~~
uniformly, since R→1/2. For any fixed threshold a, all actual distances at least 2R−aδ are in a bounded rescaled angular window around the antipode of the pin, by the O(δ) radial bound. The analogous sublevel set of the limiting expression is bounded as well. For all sufficiently large a the level set of equality consists of two points: boundedness gives the central interval, and on either outer tail the quadratic term is strictly monotone with slope in magnitude exceeding the Lipschitz constant of V. The unweighted measure convergence and the uniform expansion can therefore be used on this sublevel set, by sandwiching with nearby thresholds. The [pinned tail law](diameter-tail-law.md) states that the count divided by ne tends to sqrt(8a)/π, uniformly in the pin. Hence for every t and every sufficiently large a the Lebesgue length is exactly
~~~
|{s : (s−t)^2/8 − U(t) − V(s) ≤ a}| = 2 sqrt(8a).
~~~
The same identity holds with U,V interchanged, by taking the pin from the other patch.

## 3. Averaging the two boundaries forces the tangent profiles to be constant

Write L=sqrt(8a). The sublevel interval endpoints are t+L+β₊ and t−L−β₋, where each β has magnitude O(1/L) by boundedness of U,V and the boundary equation. At the right endpoint the equation is
~~~
L β₊/4 + β₊²/8 = U(t)+V(t+L+β₊).
~~~
By Lipschitz continuity this gives β₊=(4/L)(U(t)+V(t+L))+O(L^(-2)). At the left endpoint the same calculation gives β₋=(4/L)(U(t)+V(t−L))+O(L^(-2)). The exact sublevel length says β₊+β₋=0, and therefore
~~~
2U(t) + V(t+L) + V(t−L) = O(1/L).
~~~
Compare this equation at t and t′ and average over L from M to 2M. The averages of V(t+L) and V(t′+L) differ by at most 2||V||∞ |t−t′|/M, by translating the integration interval. The same holds for the negative shifts. Letting M→∞ gives U(t)=U(t′). Interchanging the patches gives constancy of V. Their constants sum to zero by the boundary equation, or directly by the two sublevel lengths.

## 4. Return to the finite sets

If either pointwise assertion failed, select violating pairs and center the first patch at one member of each pair. The second member then lies at a bounded rescaled coordinate in the same or opposite patch. Extract the tangent profiles and a limiting coordinate for the second member. Constancy within the patches and opposite values across them contradict the violation.

From the earlier tail law 2R≤1+o(δ). The triangle inequality and uniform radial bound give 1≤2R+O(δ). Thus the angular separation of the endpoints realizing distance one is within O(e) of antipodality by the squared chord deficit. The pointwise cancellation applies to this pair. Their radii sum to 2R+o(δ), so 1≤2R+o(δ), giving the claimed two-sided comparison.

**Remaining gap.** This is first-order rigidity in patches of angular radius O(√δ). It does not give a quantitative rate for the o(1) mark variation, a bound on longer-scale odd variations, or a resolution of the distance problem.

The [supporting check](verify_tangent_sublevels.py) tests the boundary expansion on rational inputs and the discrete analogue of the translated-average estimate.
