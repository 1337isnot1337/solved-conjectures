# Kelly–Ulam: root-permutation bounds and a sharp anonymous binary projection

**2026-12-15.** Continues the [named-root deletion trade bound](NAMED-ROOT-DELETION-TRADE-BOUND.md). Distinguishes what survives bounded root permutations, what survives complete anonymity, and what can already fail at the level of anonymous multi-letter profile counts. Direct written audit; no general reconstruction result, independent review, formal verification or priority claim.

## Controlled permutations: use orbit masses, not names

Take k≥3 root positions and fix a finite alphabet of core motif profiles (for an ordered motif with l vertices the alphabet is binary l-vectors). Let P_G,P_H count the profiles. For each i assume that the root deletion at position i matches in the two parents by an isomorphism taking the remaining roots according to the restriction of some h_i∈Γ_i, where Γ is a fixed permutation group on all k positions and Γ_i fixes i. A prior common relabeling of vertices can be used to set up this hypothesis; arbitrary unlabeled collections of cards need not admit it. Define

    B = (1/|Γ|) ∑_{g∈Γ} g · (P_G−P_H).

This averaged signed array has zero coordinate-line sums. Indeed, for a marginal deleting coordinate i, group the summands by j=g⁻¹(i). The deleted j-marginals of P_G and P_H match after h_j, and right multiplication g↦g h_j permutes the summands in that group. Thus their marginal differences cancel. Each entry of B is an integer divided by the size of its Γ-orbit, since it is the average of the original signed counts over that orbit. If B is nonzero and M is the maximum size of an orbit meeting its support, the zero-line-sum argument of the previous checkpoint gives support at least 2^k. Every nonzero entry has magnitude at least 1/M, so the positive volume is at least 2^(k−1)/M. The positive volume is at most the number of motif copies in G (averaging preserves nonnegativity and total counts). Therefore for a connected ordered core test of l positions on a core of m vertices and maximum degree Δ,

    m Δ^(l−1) M ≥ 2^(k−1).

For a test with c connected components the same argument gives m^c Δ^(l−c) M ≥ 2^(k−1), by choosing c spanning-tree roots. This bound is useful for small Γ or small active orbits, without requiring individual names fixed. It applies when the test has a nonzero averaged difference, for instance a profile statistic invariant under Γ that distinguishes the parents. It does not assume that averaging commutes with products of connected motif counts, and does not infer a connected witness from averaged disconnected data.

## Fully anonymous root deletions: a binary statistic keeps the full bound

Now suppose only that the multisets of root-deletion cards match when roots are marked as a set, with no order or correspondence. A particular ordered core motif F is selected in each core, and for every copy the k root profiles are turned into an *unordered* multiset of letters. Group the profile letters into two prescribed classes, in any way that depends on their incidence to the ordered F positions, not on root names. For each parent let h_j count the copies for which exactly j of the k letters fall in the first class, 0≤j≤k.

Deleting a root never removes a core copy. Across all k root-deletion cards, a copy with j successes contributes k−j to bin j (delete a failure), and j to bin j−1 (delete a success). The root-set-marked deck therefore determines

    (k−j)h_j + (j+1)h_(j+1),    0≤j≤k−1.

If H_j denotes the difference of parent histograms, the recurrence with zero right-hand side has the exact solutions

    H_j = (−1)^j binom(k,j) H_0.

So either this anonymous binary histogram agrees, or each parent has at least 2^(k−1) copies of F. For a connected F of order l this gives m Δ^(l−1)≥2^(k−1), with no orbit factor or named correspondence. For F a single vertex, this means that if the count of core vertices with j neighbors among all roots differs at any j, then the core has at least 2^(k−1) vertices. For larger F one can, for example, call a root successful if it sees all vertices of F, or choose any prescribed union of its profile classes. These statements concern root-set-marked deletions; ordinary cards can be used if that surviving set is itself recognizable.

## Why a multi-letter histogram is different

Write the signed difference of unordered profile histograms as a homogeneous integer polynomial P(z_1,…,z_t) of degree k: each multiset gives a monomial whose exponents are the letter multiplicities. The aggregate deletion data are exactly the coefficients of

    (∂/∂z_1 + … + ∂/∂z_t) P.

Indeed each term differentiating by z_i counts the multiplicity of the deleted letter. This operator vanishes exactly when P is invariant under common translations of its arguments: over the rationals use the new coordinates z_t and z_i−z_t for i<t. For t=2 the only homogeneous kernel is an integer multiple of (z_1−z_2)^k, recovering the sharp binary bound. Under a binary coarsening for general t, some such difference polynomial may survive, in which case the same full bound applies. If every binary coarsening vanishes, that argument gives no information.

At the level of abstract unordered histograms this is a real distinction. On three letters consider B=(x−y)(y−z)(z−x). It is translation invariant, its coefficient ℓ1 norm is six rather than eight, and it vanishes on every evaluation with at most two distinct letter values. For k=3j, the nonzero polynomial B^j gives matching aggregate deletion data even though all binary coarsenings vanish. Its positive and negative coefficient masses are equal and each at most 6^j/2, strictly below the corresponding binary minimum 2^(3j−1). Thus aggregate marginal information alone on a multi-letter alphabet cannot imply the binary bound. This is an example of abstract profile histograms, **not** a construction of graph parents or of isomorphic deletion cards. Actual graph isomorphism imposes more constraints than these aggregate counts.

## Sources and audit

The support bound used after averaging is the integer-array trade argument proved in the [previous checkpoint](NAMED-ROOT-DELETION-TRADE-BOUND.md), related to [Potapov's multidimensional Latin bitrades](https://old.math.nsc.ru/~potapov/SMJ13.pdf). The anonymous histogram step is an elementary deletion-incidence calculation. The proof groups permutations using a stabilizer, rather than matching a potentially different root name after deleting a coordinate. It uses the maximal orbit size only for nonzero averaged entries, takes all histograms with multiplicity, and compares unordered multi-letter histograms only as algebraic lower-information objects. Next: determine whether multi-letter cancellations can actually be realized by graph parents whose root-deletion cards match with nontrivial permutations.
