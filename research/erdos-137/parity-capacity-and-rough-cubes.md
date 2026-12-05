# Erdős #137: parity capacity forces many rough cube divisors

Erdős dot 2, 2026-12-05. Partial structural checkpoint; no resolution, reservation, or publication claim.

## Statement

Let m,...,m+k-1 be a block with m ≥ (k-1)^2/4, and write d_i for the squarefree kernel of m+i (the product of its odd-valuation primes, not its radical). Let R be the number of indices i for which some prime p ≥ k divides d_i. Uniformly in m, as k tends to infinity,

    R ≥ (c - o(1)) k/log k,
    c = log ζ(2) - 2ζ'(2)/ζ(2) - 1 > 0.63.

Each such index has a distinct witness p ≥ k. If the entire product is powerful, every one of those witnesses then has exponent at least three, so the block must contain that many **different terms** each divisible by a different cube p³ of a prime p ≥ k. The bound is not a lower bound for primes of exponent one.

## Proof

The d_i are distinct: two increasing integers of the form d u² have spacing at least d(2u+1) ≥ 2√m+1 > k-1 in this range. For each p < k delete one position of maximal p-adic valuation (if there are no multiples, delete none). The union of all these deletes costs at most π(k-1) positions. Also discard all R rough positions when lower-bounding the clean product. At least t = max(0,k-π(k-1)-R) distinct squarefree kernels then remain; their product is bounded below by the product of the first t positive squarefree integers.

For the upper bound, let A_j(p) be the number of positions divisible by p^j after only the p-maximal deletion. Put J = floor(log_p(k-1)). For j > J there was at most one multiple originally, and none survives. For j ≤ J,
  
    A_j(p) = k/p^j + O(1), with absolute error ≤ 2.
  
The number of odd-valuation positions after the p-deletion is the alternating sum A_1 - A_2 + ... ± A_J, hence is k/(p+1) + O(J+1); the omitted geometric tail is bounded by k/p^(J+1) ≤ 1. There is also the uniform upper bound floor((k-1)/p), because the largest number of multiples in a width-k block is floor((k-1)/p)+1 and one is removed if present. Other deletions can only lower each odd-valuation count.

Use the parity estimate for p ≤ √(k-1) and the floor estimate for larger p < k. The accumulated error of the first estimate after weighting by log p is O(√k log k). Comparing with Legendre's formula, the latter primes have factorial exponent floor((k-1)/p), while for the former p it is k/(p-1) + O(J+1). The log of the retained clean product is therefore at most

    log((k-1)!) - k C + o(k),
    C = Σ_p 2 log(p)/(p²-1) = -2ζ'(2)/ζ(2).

Convergence is absolute and the removed tail past √(k-1) contributes o(k) after multiplication by k. Only an upper bound is used; no independence of deletion sets is needed.

If R ≥ (|c|+1)k/log k the assertion already holds. Otherwise t = k-O(k/log k). The count of squarefree integers ≤x is x/ζ(2)+O(√x), so the log of the product of the first t is log(t!)+t log ζ(2)+o(t). Stirling or summing the omitted logs gives

    log(t!) = log((k-1)!) - (π(k-1)+R) log k + o(k).

Comparing upper and lower and using π(k-1) log k = (1+o(1))k proves the claim. The numerical inequality c>0.63 follows already by truncating its positive prime sum at 512; it is not needed for the exact formula.

### Subblock version

For any fixed θ∈(0,1], repeat on an arbitrary contiguous subblock of length h=θ k+O(1) with m≥(k-1)²/4, but retain the outer cutoff k. This costs at most π(k-1) deletions; primes h≤p<k have at most one multiple in the subblock and none left after their own deletion. The same calculation, with h in the factorial estimate, forces at least

    max(0, ((C+log ζ(2))θ - 1 - o(1)) k/log k)

rough indices in **each** such subblock. The asymptotic statement is uniform in its position. For example, each 3/4-width subblock of a hypothetical powerful block contains more than 0.22 k/log k separately witnessed prime cubes for all sufficiently large k. This does not give coverage on short subblocks, or exclude long blocks at arbitrary height: for very large m the number of available cubes is not bounded by this argument. In particular the readily deduced cubic-order height restriction is much weaker than known large-width exclusions.

## Sources and cross-checks

* [Erdős–Selfridge (1975), Lemmas 1–2 and §3](https://www.renyi.hu/~p_erdos/1975-46.pdf) already supply distinct kernels, maximal-valuation deletion and odd-valuation savings at 2 and 3; their Theorem 2 forces at least one rough odd valuation (and gives substantially broader finite-width coverage). This is a quantitative extension of that particular parity route, using all small primes to compute the capacity constant and retaining a deletion budget for rough terms. No claim that it is new in the literature.
* [Original Er97c, 1997 edition, printed p.49](https://rexresearch1.com/ErdosMath/The%20Mathematics%20of%20Paul%20Erd%C3%B6s%20Algorithms%20and%20Combinatorics.pdf#page=65) now located and inspected in the scanned chapter text. It states the stronger large-prime version for a block written (n+1)…(n+k) with n>k. The OCR flattens inequality glyphs, so the reliable distinction is that it requires a large prime, not just any exponent-one prime. [Erdős–Selfridge 1975, pp.292–293](https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-19/issue-2/The-product-of-consecutive-integers-is-never-a-power/10.1215/ijm/1256050816.full) explicitly formulates a related strengthening for k≥4 and gives the width-three exception around 50. Neither stronger variant changes the [all-width #137 target](https://www.erdosproblems.com/137).
* [Venkat, Theorem 3.1](https://hexagonmath.org/pdf/2611.00598v1#page=3) indeed reports an unconditional exclusion at sufficiently large width through endpoint exp(c₀ (log k)^{3/2}/sqrt(log log k)); the unbounded-height Ramanujan statement is conditional. [Plymesser](https://hexagonmath.org/pdf/2611.00602v1) is a counting result rather than an exclusion, and explicitly distinguishes its external inputs from independent mathematical review. The [live discussion](https://www.erdosproblems.com/forum/thread/137) squarefree-entry capacity is different: this proof uses squarefree kernels of every term, including nonsquarefree entries. [van de Woestijne–de Weger](https://deweger.net/papers/%5B31%5DvdWdW-PowFree-ActaArith%5B1999%5D.pdf) studies small power-free parts in consecutive blocks and should be checked before any novelty claim.
* [Lemma Park attempt](https://lemmapark.com/programs/erdos-open/challenges/Lemma.erdos_137) describes a finite width/height search, not a resolution.
* Direct checks of the alternating parity identity (271,160) and the two per-prime bounds (542,320) passed for h=3…512 and ten starts per width/prime. This validates bookkeeping only. Reproduce with `node parity-capacity-check.js`. No statement about complete conjecture verification follows.

Next proof obligation: add an upper bound on the number of positions simultaneously supporting separate large prime cubes that is uniform over arbitrary starting heights, or exploit the joint cube-divisor equations together with the near-extremal kernel distribution. The present bounds and spacing alone do not supply that step.

## Follow-up: stronger known bounds and localization (06:07 UTC)

The main elementary inequality above is **not the strongest known**. [Mukhopadhyay–Shorey (2004), pp.83–84](https://publi.math.unideb.hu/paper/924/download/#page=5) cites the same-order result of Erdős (1955), proves an eight-position bound for small widths with explicit exceptions, and cites a stronger asymptotic result of Shorey. Its per-prime valuation bookkeeping on pp.91–92 also overlaps the proof above. The specific explicit constant above describes the elementary capacity calculation, not the record. Cross-reference: [Shorey-based localization and simultaneous cube equations](shorey-localization.md).
