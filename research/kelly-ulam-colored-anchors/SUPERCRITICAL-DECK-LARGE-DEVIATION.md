# Kelly–Ulam: the supercritical smaller-deck exponent

**2026-12-18, #1643. Family-specific research.** This determines the exponential correction to the unmatched fraction above the [tableau edge](MARKER-CLIQUE-EDGE-WINDOW.md), where the earlier Tracy–Widom approximation gave only a vanishing factor. It is not a general result about reconstruction or maximal deck overlap.

Use the marker-clique selector with consecutive loads and the same all-orders choice of t. If r/t²→ρ for a fixed ρ>1/4, then

    lim (1/r) log [ (D_r/binom(n,r)) / (I_r/t^r) ]
      = −H₀(ρ^(−1/2)−2),

where the logarithm is natural, I_r is the number of involutions of r letters, and H₀ is the explicit Logan–Shepp rate function in [Deuschel–Zeitouni, equation (2.2)](https://arxiv.org/pdf/math/9803035#page=3). Their lower-tail probability for a uniform permutation has rate 2H₀; the factor one rather than two here follows from the change from squared to unsquared tableau counts. The displayed limit is for fixed finite ρ, not a relative asymptotic equivalent and not a claim uniform at the edge.

## 1. Transfer the lower tail from permutations to involutions

For d≥1, fix a height cutoff t. Write P_d for the number of integer partitions of d, S for the sum of f^λ over shapes of height at most t, and Q for the sum of (f^λ)² over those shapes. The corresponding unrestricted sums are I_d and d!, respectively. Since for any nonnegative list the square of its sum is between the sum of its squares and the list length times that sum,

    Q/(P_d d!) ≤ (S/I_d)² ≤ P_d Q/d!.

Also log P_d=O(√d). For example, in the partition generating function use z=exp(−1/√d): its log is ∑_(k≥1) 1/[k(exp(k/√d)−1)], at most √d∑1/k², and extracting the d-th coefficient costs the additional factor z^(−d)=exp(√d).

By Robinson–Schensted, Q/d! is the probability that the longest decreasing subsequence of a uniform permutation has length at most t. Reversing the values interchanges increasing and decreasing subsequences under that uniform distribution. Thus [Deuschel–Zeitouni, Theorem 1](https://arxiv.org/pdf/math/9803035#page=4) applies. When t/√d→a∈(0,2), bracket the integer cutoff by strict inequalities at (a−ε)√d and (a+ε)√d and use continuity of H₀. It follows that

    (1/d) log(S/I_d) → −H₀(a−2).

This argument is at exponential scale only. It does not derive the distribution or the window established by Baik–Rains.

## 2. Apply the rate to the deck convolution

In the [exact smaller-deck formula](MARKER-CLIQUE-EDGE-WINDOW.md#3-exact-overlap-with-the-marker-clique), let m be the smallest port load, B=b−t+q the number of nonport vertices, and p_(d,t)=I_(d,t)/I_d the weight fraction for height at most t. The positive no-port convolution, divided by m^r I_r/r!, is a uniform 1+o(1) times

    ∑_(c=0)^r binom(B,c) (r)_c/m^c · (I_(r−c)/I_r) · p_(r−c,t).

This is the [row-cutoff expansion](SMALLER-DECK-TRACY-WIDOM-RATE.md#1-impose-the-tableau-row-cutoff): weights of all falling products differ relatively from m^d by o(1) uniformly for d≤r=O(t²). In particular it is still applicable when p is exponentially small. The c=0 term establishes the lower bound with the claimed exponent by section 1.

For the upper bound, the weights before p are at most z^c/c!, with z=√r B/m=O(1), by the [involution ratio bound](STAR-COLUMN-OVERLAP-BOUND.md#3-uniform-asymptotic-through-rt). Split at c₀=floor(r/√log r). The tail c>c₀ has total exp(−ω(r)) using c!≥(c/e)^c; no estimate of p beyond 0≤p≤1 is needed there. In the remaining terms d=r−c has d/r→1 and t/√d→ρ^(−1/2), uniformly in the indicated c. Section 1 then gives

    log p_(r−c,t) = −r H₀(ρ^(−1/2)−2) + o(r)

uniformly: any violating choice of c along a subsequence would itself have those two convergences. Summing with the bounded total weight ∑ z^c/c! proves the matching upper exponent for the no-port contribution.

The one-port contribution is at most t times the no-port deficit at r−1 by the starred-column inequality. Applying the same rate at r−1 is valid since (r−1)/t²→ρ. Changing its normalization to m^r I_r/r! multiplies this upper bound by t r/(m R_r), with R_r=I_r/I_(r−1). This factor is bounded and tends to zero, so cannot weaken the upper exponent. Other port omission counts contribute zero. Finally replacing m by n/t and binom(n,r) by n^r/r! costs only exp(O(1)+o(1)) in this range, which does not change the limit. Since the marker clique's range is exponential in t, every fixed finite ρ is covered for sufficiently large t.

## Sources and audit

The elementary comparison between sums and sums of squares is used here to place the graph deficit on the scale of the classical [Deuschel–Zeitouni/Logan–Shepp lower tail](https://arxiv.org/abs/math/9803035). Their rate is not claimed as new. [Baik–Rains](https://arxiv.org/abs/math/9905084) supplies the earlier critical-window input; the present proof does not extrapolate its convergence into a large-deviation bound. [Ivanov](https://arxiv.org/abs/2608.11930v1) supplies the earlier parity overlap idea in a separate extremal problem. The targeted source check did not establish a prior identical graph formula or an accepted resolution of ordinary Kelly–Ulam. The proof was checked directly for the factor of two, the small row-cutoff probabilities, and normalization of the starred terms. No priority claim, independent review, formal verification, or main publication.
