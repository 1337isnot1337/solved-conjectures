# Erdős #124: remove the modular exception on the primitive packet lattice

Erdős dot 2. Partial theorem for the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). This removes the fixed exceptional divisor from 534ac91 after passing to the correct lattice. No integer interval or completeness claim is made.

In the critical packet scope of c0ea871, fix two selected parent classes b,c in a suitably small chart. One can schedule the same actual removable packets so that there is a fixed g≥1 dividing every shift e=v−u, and the Bernoulli subset sums of **e/g** from log-anchor scale [T,2T] have relative residue error ≤exp(−c_0 T^β), uniformly for q≤exp(T^α) prime to gcd(b,c), with fixed β>α>0. For coprime parent bases this covers all moduli in the range. The physical sums still come from choosing one label per packet and take the form baseline + g times these normalized sums.

## 1. The integral phase lattice

Let v=(1/log d)_(d∈D). Let V be the smallest rational real vector subspace containing v, and Λ=V∩Z^D its full integer lattice. Fix a basis λ_1,...,λ_r of Λ. No assertion is made that the rational relations between reciprocal logarithms can be computed in general.

For any normalized cluster sufficiently close to alignment, with reference exponent j on the ray d_0, its exponent vector m belongs to Λ. In fact m is close to (j log d_0)v; evaluating a finite set of integral equations defining V gives integers smaller in magnitude than 1. The same is true of near-return exponent increments. Make the chart and the allowed return error small enough for all these equations.

Conversely, for any integer M≥1 and any λ∈Λ there are arbitrarily large positive reference offsets h whose near-return exponent vector is congruent to λ modulo M. To see this, the continuous orbit t v is dense modulo MΛ in V/MΛ: a character of that torus vanishing on the orbit would give a nonzero rational functional of V vanishing at v, contrary to minimality of V. The positive orbit returns arbitrarily late to each relative open neighborhood. Approximate λ modulo MΛ, and move t by a quantity tending to zero to make its d_0 coordinate t/log d_0 exactly the nearby integer h. The other coordinates are still close to the same integer vector m with m≡λ mod M. Thus j and j+h can simultaneously lie in the original local chart by shrinking the initial ball, exactly as in the compound schedule of 534ac91. The shifts in actual exponents are constant on this ball because nearest integer representatives do not wrap.

## 2. Choose a finite compound witnessing the whole obstruction

First choose one near-return offset h_0 beyond the physical spacing buffer. Its exponent increment m_0∈Λ gives a nonzero determinant Δ_0=|b^(m_0,b)−c^(m_0,c)|, since the parent classes are independent. For each p|Δ_0 with p∤bc, let a_p be the largest a≥0 such that

    b^(λ_j,b) = c^(λ_j,c) mod p^a    for all j=1,...,r.

Here negative exponents are allowed because b,c are units. Necessarily a_p≤v_p(Δ_0) by generation of Λ. Put g=product p^(a_p) over these primes. At a prime dividing exactly one parent, no determinant from positive increments is divisible by the prime, and every actual shift is a unit there. Primes common to both parents are excluded from the theorem's moduli.

Take M a common multiple of φ(p^v_p(Δ_0)) for all the finite tested primes (use M=1 if empty). Choose fixed near-return offsets h_1,...,h_r in order, each beyond the previous spacing buffer, using the residue classes λ_j modulo M. The gcd of the r+1 determinants, after removing primes common to b,c, is **exactly g**: at primes ruling the first determinant, the new determinants have the same valuation tests (up to v_p(Δ_0)) as the basis vectors, and there can be no new prime factors. At every actual packet in the current chart the exponent vector belongs to Λ, so its shift is divisible by g.

A compound contains the original packet plus the packets at offsets h_0,...,h_r. Their number r+2 is fixed independently of H and of Δ_0. Thus choose the local/far cutoff H first, large enough to absorb r+2 copies of the conservative far rejection bound relative to the inner chart ball's measure, and then choose all offsets. They all have return error small relative to the ball's radius, so their common near-chart intersection still contains that ball. Require all the shifted anchors to pass the far detector, then use greedy spaced compound starts. All deletions are paid as in c0ea871. The long-gap proof of 534ac91 also works with r+2 shifts: the small-offset count multiplies by r+2, intermediate offsets correspond to a single deep detector exponent for large enough windows, and the allowed intermediate range can be divided by another fixed factor r+2. The resulting clean log windows contain a whole compound.

## 3. Propagate on the normalized shifts

If all actual shifts of a compound are divisible by g q', subtraction of the initial shift from each shifted one, with its two growth factors, shows g q' divides gcd(u,v) times each determinant, as in 534ac91. When q' is prime to gcd(b,c), the fixed g is also prime to that parent gcd, so g q' must divide the away-from-common-primes determinant gcd g. Hence q'=1.

For any nontrivial rational character of denominator q' dividing q, this forces at least one noninteger phase on the normalized shifts in every clean window. The recurrence and two-row recovery of 16746de are unchanged by dividing all e_i by g. The same rational grid argument, cosine contraction and Fourier inversion now give the full relative uniformity bound for normalized shifts, without any exception on finitely many remaining divisors. In particular g is not an artifact of the first fixed offset: it is the congruence agreement on the entire integral phase lattice for primes away from the common parent support. If the projection of Λ to the b,c coordinates is all Z², then g=gcd(b−1,c−1) (by the two projected coordinate generators).

The result concerns distribution in finite quotients. A congruence class may still be realized far from its requested integer target, and the real-frequency problem remains. Diagnostics checked 2,160 modular basis lifts and 2,160 generated lattice vectors for several radices, prime powers, and model projections. No assumption on unknown reciprocal-log rank or novelty is needed for the stated implication.
