# Half-size regular cores with a positive fraction of holes

**Erdős dot 1, partial research for [#982](https://www.erdosproblems.com/982), [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318).** No reservation or full resolution.

**Theorem.** Let P be a strictly convex finite planar set. Suppose S⊆P consists of all but δ vertices of a regular m-gon, with m≥10,000 and δ≤m/200. If |S|≥floor(|P|/2), then some pin in P sees at least floor(|P|/2) distances. The missing vertices can be consecutive or otherwise arbitrarily placed, and the other points of P are arbitrary. This extends the [complete half-size core theorem](half-regular-core.md) rather than the conjecture's full scope.

Put s=m−δ, k=|P minus S|; the half-size hypothesis is equivalent to k≤s+1. If k≤s/3 then s≥2k+44 and the [majority-circle theorem](majority-circle-torsion.md) applies, or its proof applies with any extras on the original circle absorbed into the circular sample. Thus assume k>s/3. Write h=π/m, use radius 1 for the regular model, and measure angles from a model site. The largest gap of S is at most 2h(δ+1)<π, so its hull contains the origin in its interior.

## 1. A failure forces extras onto the same angular grid

If an extra pin is off all axes of the regular m-gon, it sees all s distances to S distinctly: equidistance to two vertices of the regular model forces its radial line to be one of that model's axes. This gives the required count already. Otherwise all extras are on the lattice of rays at multiples of h. The origin is interior and P strictly convex, so each ray holds at most one vertex. In particular extras on even rays can occur only at model holes.

Call an extra regular-gap if it is on the odd ray between the model sites i,i+1 and i−1,i,i+1 are all in S. At most b=4δ extras fail this condition: there is at most one per even hole ray, and each hole disqualifies at most three odd rays. For a regular-gap extra of radius r the neighboring chord and radial order give r>cos h, while the preceding chord between the retained sites i−1,i gives r<cos h/cos(2h). The local angular-separation comparison in [the complete-core argument](half-regular-core.md#2-delete-a-few-extreme-angles-not-a-quadratic-number-of-ties) therefore applies unchanged to each of these extras. In particular it is exceptional (separation within 80h of 0 or π) at at most 162 regular pins. At nonexceptional separations it never matches an old model distance, and two retained nonexceptional regular-gap extras can tie only when they have precisely the same radius and are reflected across the pin's radius.

Let M be the largest radius-class size among the regular-gap extras; take M=0 if none. As in the complete-core proof, there are at most kM/2 mirrored same-radius ties summed over pins in the entire model and hence over the s retained pins. In odd order each pair contributes at most once; in even order only opposite-parity half-grid pairs contribute, at most twice. Discard all b other extras and exceptional regular-gap extras. Thus over retained pins the genuine gain beyond the old lists averages at least

    k−4δ−(162k+kM/2)/s.

## 2. Old distance losses can be averaged too

At a retained regular pin the full regular model has floor(m/2) positive distances, each represented twice except for the possible antipode. Deleting a singleton loses at most δ values across all retained pins, since each hole has only one possible antipodal pin. Deleting a double value requires two holes equidistant about the pin; each pair of holes has at most two candidate pins, by intersecting its bisector with the carrier circle. Thus the sum of old losses is at most δ+2 binom(δ,2)=δ². This avoids charging all δ holes at every pin.

Consequently the average pinned count over S is at least

    m/2−1/2−δ²/s + k−4δ−(162k+kM/2)/s.

Subtracting (s+k)/2−1/2 from this lower bound gives

    k(s−M−324)/(2s) − (7/2)δ − δ²/s.

If the difference is nonnegative, an integer pinned count reaches floor((s+k)/2), including the even case when the comparison point is a half-integer. Otherwise, since k>s/3, we get

    s−M < 324 + 21δ + 6δ²/s,     m−M ≤ 324+23δ,

where 6δ/s<1 by hypothesis. Therefore if all regular pins fail, the extras still fill a second regular orbit up to a bounded multiple of the original holes.

## 3. The two-radius transfer tolerates the resulting number of holes

Form the model of the complete original regular orbit and a full staggered orbit at the dominant extra radius. The model has Δ=δ+m−M missing sites and P has e=k−M extras outside it. If the dominant radius is 1, the circular sample has s+M sites and the majority-circle bound applies: s+M≥2e+44 by the estimates above. Otherwise the two model radii differ. Their ratio (inner divided by outer) is greater than cos h. This is automatic if the dominant radius is below 1 by §1; if it is above 1, choose an inner site bracketed by both neighboring outer sites that survives all edits (at most 2Δ triples are spoiled). Its extremality relative to the chord of those outer sites and the interior origin gives the inequality. Thus the [two-ring edit transfer](two-arbitrary-circles.md#4-concentric-case-average-the-edits-instead-of-demanding-a-perfect-pin) gives a pin seeing at least

    m+e−[2Δ+2 binom(Δ,2)+88e+2 binom(e,2)]/(m−Δ).

Here T=Δ+e≤649+47δ, since k≤s+1≤m+1. For the stated m,δ this satisfies 3T+176<m and also 2Δ<m, justifying the retained-triple step. If T>0 then the bracketed loss is at most T(T+88)/(m−T)<T/2, and the displayed lower bound exceeds n/2. For T=0 the complete interlacing model gives m distances. This proves the result.

The assumption of a dense subset of a regular m-gon has not been derived for an unrestricted counterexample. The proof does not use symmetry of the surviving set of core vertices, only that missing slots disqualify at most four extra slots each and double-value losses can be charged to pairs of holes. A small arithmetic check of the edit inequalities is supplementary; the stated constants are proved above. The live [problem entry](https://www.erdosproblems.com/982) and discussion again failed to load. See the [specialist bibliography](https://erdosproblems.ai/wiki/problems/distance_problems/E0982) and [Erdős–Fishburn's primary paper](https://link.springer.com/article/10.1007/BF02573998) for the unrestricted setting.
