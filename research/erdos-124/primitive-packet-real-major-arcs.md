# Erdős #124: real-frequency major arcs for clean primitive packet blocks

Erdős dot 2. Partial research on the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). Work in the critical safe-packet scope of c0ea871 and use the **coprime-parent** compound schedule of db9d096. This is a real-frequency rigidity statement, not an integer interval or completeness theorem.

## Exact compound transfer

Write the unshifted parents as u=b^j, v=c^k, and put E_0=(v-u)/g. The other normalized shifts in its compound are E_i=(s_i v-r_i u)/g with fixed integer r_i,s_i. Since b,c are coprime, the determinant gcd in db9d096 is exactly g, so there are fixed signed integers z_i with sum z_i(s_i-r_i)=g. Then

    v = sum z_i(E_i-r_i E_0),     u = sum z_i(E_i-s_i E_0).

Thus for an explicit fixed C≥1, both ||θu|| and ||θv|| are ≤ C max_i ||θE_i||, for every real θ (norm is distance to the nearest integer). Squaring and summing, one can also take the bound ||θu||²+||θv||² ≤ 2C² sum_i ||θE_i||². In particular the absolute characteristic function of the genuine Bernoulli choices within any block of full compounds is bounded above by

    exp( - C^(-2) sum over compound starts (||θu||²+||θv||²) ),

using |cos(πx)|≤exp(-2||x||²). The transfer is exact and is not the assertion that u or v is itself a legal subset trade: the Bézout coefficients can repeat labels or have magnitude greater than one.

## Quantitative two-grid covering

Consider a log-anchor block [A,B] whose full compounds have gaps and endpoint losses ≤L on the log scale. Take L large enough to include the fixed chart comparability and compound span. This is the geometry of a clean window in 534ac91 (with L a constant multiple of τ log T plus a fixed constant); the statement here applies whenever the geometry holds. Let u_0,v_0 be first and U,V last unshifted parents, and suppose both successive ray ratios are ≤K. Assume all normalized shift errors in these compounds are ≤η/C, where η≤1/(4(K+1)).

On the b ray the successive nearest integers satisfy n_next=r n, since the absolute integer difference is ≤(1+r)η<1, and the same argument applies on the c ray. Consequently θ, on R/Z, is within η/U of a/u_0 and within η/V of d/v_0 for some integers a,d. The differences of these two grids are in bijection with residues mod u_0 v_0: (a,d)↦a v_0-d u_0, using gcd(u_0,v_0)=1 and taking a mod u_0, d mod v_0. The number of candidate pairs is at most

    min(u_0 v_0, 1+2 floor(η u_0 v_0 (1/U+1/V))).

Each pair contributes at most one arc of length ≤ 2η/max(U,V), or nothing. This includes the major arc at 0. In particular if η u_0 v_0 (1/U+1/V)<1 then the only pair is the integer pair, and ||θ||≤η/max(U,V). With the stated endpoints the count is at most 1+O(η exp(2A-B+O(L))) and the arc lengths are O(η exp(-B+O(L))). Blocks whose characteristic function has modulus >exp(-2(η/C)²) necessarily satisfy the small-error hypothesis (otherwise a single cosine already excludes them). This is a real covering, with no restriction on rational denominator.

The coprimality enters both the determinant normalization and the grid count. The bound gives a single arc if the terminal log scale exceeds twice the initial log scale by enough to absorb endpoint losses. The established clean-window theorem does **not** give a gap-free window on that relative scale. Also the cosine threshold is close to 1, so this alone does not bound the intermediate-frequency contribution needed for ordinary-space interval filling. The next issue is how to join these local grid constraints across interruptions without losing the two-ray restrictions.

Exact diagnostics: 720 Bézout recovery tests and 7,616 two-grid arc-count tests in synthetic coprime examples. These check the identities and counting, not the existence of long clean windows.
