# 1/3–2/3 conjecture: exact window coupling for bounded incomparability degree

**Scope.** An exponential bound on the effect of deleting the ends of a reference linear extension on local comparison probabilities. An exact convex-hull test also certifies a comparison for all compatible exterior extensions without losing margin. These statements do not prove the 1/3–2/3 conjecture even for all posets of bounded incomparability degree. Direct written self-audit only; no independent review, formalization, or priority claim.

## Definitions and statement

Let P be a finite poset of size n in which each element is incomparable to at most D others, with D positive. Fix a reference linear extension v_1 through v_n. Write B_i for its initial size-i ideal and I_i for the initial size-i ideal of a uniformly random extension. Use cuts 0 ≤ l ≤ s ≤ t ≤ r ≤ n, with s−l and r−t both at least D. Set q to the inverse of the central binomial coefficient of order 2D.

Sample a uniformly random extension of the induced poset on the window from v_(l+1) through v_r. Number its positions from l+1 through r. The total variation distance between the law of its ordered segment on positions s+1 through t and the corresponding law in the full poset is at most

```math
(1-q)^{\lfloor (s-l)/D\rfloor}+(1-q)^{\lfloor(r-t)/D\rfloor}.
```

For example, if two reference indices are a≤b, choose s just before a−D and t at b+D, clipped to the full range, so that the order of the two specified elements is determined by this segment. Whenever the stated margins hold, their comparison probabilities differ by at most the displayed error. This is a deterministic, reference-order-based locality bound, not a mixing-time statement for a global Markov chain on extensions.

## The reset atom

Every element's rank in any extension differs from its reference rank by at most D, since only incomparable pairs can reverse. Thus each size-i ideal that occurs as a prefix is contained in B_(i+D) and contains B_(i−D) whenever these indices are in range. Fix any starting ideal I of size i and ending ideal J of size i+2D occurring as endpoints of a conditional bridge. Then

```math
I \subseteq B_{i+D} \subseteq J .
```

Condition on I and J, and, if desired, on exterior portions of the extension. The middle is uniform over the linear extensions of J minus I. Mark the D elements of B_(i+D) minus I. Take each middle extension and preserve its two internal subsequences but place all marked elements first. The result is legal because B_(i+D) is an ideal. Given a resulting bridge, its two subsequences are fixed and there are at most the central binomial coefficient of order 2D ways to interleave them. Hence at least a fraction q of the conditional middle extensions pass through the same deterministic ideal B_(i+D), regardless of I or J. This remains true after averaging over J, including when a later endpoint is conditioned, provided that endpoint is at least i+2D. No probability of comparability or independence of the two subsequences has been assumed.

## Coupling proof

The chain of prefix ideals is an inhomogeneous Markov chain: once an ideal is fixed, counts and choices of completions depend only on it and any designated later endpoint, not on the order in which it was formed. Time reversal gives the same assertion for the dual reference extension.

First compare the full random extension to the full random extension conditioned on I_r=B_r. Couple their reverse chains starting at cut r. In both chains the law backward from any particular ideal is uniform over its prefix extensions, so at every D-step the backward kernel has a common atom of mass at least q at the appropriate reference ideal, by the reset lemma in the dual poset. Use the same Bernoulli choice to couple this common atom, and once the states agree use the same remaining backward extension. There are floor((r−t)/D) such attempts before reaching cut t. The reset lemma is applicable in every attempted block because the final cut of those attempts is at least t, and t≥D leaves room for the second half of the last backward bridge. The probability that their ordered segments disagree is at most the second displayed term.

Next compare the law conditioned only on I_r=B_r to the law conditioned on both I_l=B_l and I_r=B_r. Couple forward from cut l with the same later endpoint B_r. Use the common atom at every D-step and the same future once the ideals meet. There are floor((s−l)/D) attempts before cut s, and s≤r−D leaves room for the second half of every bridge. The segment disagreement probability is bounded by the first term. The triangle inequality gives the claim. Under the two boundary conditions the extension of the window is exactly uniform: any choices of valid prefix, window, and suffix extensions concatenate because the two boundary sets are ideals.

For a pair of elements in the central segment, the loss in its balance is at most the same bound. Consequently a truncated-window pair with both orders above one-third by more than this explicit error witnesses the exact conjecture in the original poset. This criterion needs a margin and does not assert that a suitable window or pair always exists. In particular, the theorem alone cannot lift a comparison whose balance is exactly one-third.

## An exact local certificate with no margin loss

There is also a finite boundary-state test that is exact at one-third. Take cuts with l≥D, r≤n−D and r−l≥2D, and keep the reference-labelled subposet W from position l−D+1 through r+D. Enumerate nested ideals A⊆B in W subject to the following cut conditions. Ideal A has size D and is contained in positions up through l+D. Ideal B has size r−l+D and contains all positions in W up through r−D. The possible full boundary ideals of sizes l and r are exactly B_(l−D) union A and B_(l−D) union B.

For necessity, apply the rank displacement bounds at the two cuts. For sufficiency, adding the reference prefix B_(l−D) makes a candidate ideal of W a full ideal: every predecessor of an included element is earlier in the reference order, so lies in the included far prefix or in W, and the latter predecessors are already included by the ideal condition. These full ideals are nested, and a linear extension passing through both exists by concatenating separate extensions of the prefix, the difference, and the suffix. Thus the candidates depend only on W, not on any unobserved part of P. For any comparison of elements with both reference positions strictly above l+D and at most r−D, both are always in B minus A. Conditional on A and B, their comparison probabilities are the exact probabilities in a uniform linear extension of the induced difference poset B minus A. The unconditional vector of any list of such comparisons is therefore a convex combination of the boundary-state vectors.

In particular, if one central comparison lies in the closed one-third-to-two-thirds interval for every candidate state, it is balanced in P, without any slack. More generally, one can certify a list of central comparisons by showing that the rational convex hull of its boundary-state vectors avoids every *open* unbalanced orthant (each coordinate is either strictly below one-third or strictly above two-thirds). This is a finite exact condition: for each choice of sides maximize a common nonnegative strictness parameter subject to the relevant one-third or two-thirds inequalities and the convex combination constraints. A positive optimum is exactly a bad mixture for that choice. If no choice admits a positive optimum, every mixture has a balanced comparison. A bad mixture found by this test is not an actual counterexample: it need not be realized by any exterior poset. In particular, independently finding a possibly different balanced comparison in every boundary state, without the convex hull or a common pair condition, is not sufficient.

This forms a stable finite-window test in an unbounded-range-of-size bounded-degree class. It does not presume that any given long poset must have a window meeting the exact test.

## Prior art and audit

[Kislitsyn and Fredman's conjecture and history in Aires–Chan–Pak–Panova, arXiv:2609.30888v2](https://arxiv.org/abs/2609.30888v2) distinguish bounded range, large width, and large range at bounded width. Theorems 1.3–1.5 give partial progress and do not resolve the unrestricted balance assertion. [Aires's proof of the Kahn–Saks conjecture](https://arxiv.org/abs/2609.30895) concerns width tending to infinity, not the exact finite one-third threshold. A [December 13 archival preprint](https://zenodo.org/records/25130210) reports results at widths three and four; these are restricted scopes, not a general resolution. The existence of a uniform local reset atom here is a separate statement from rank-variance/window estimates used in the primary papers. Targeted searches on bounded incomparability degree, transfer states, and spatial mixing did not establish priority for this exact quantitative comparison.

The written check covers the shift from reference labels to random ranks, conditional bridge uniformity, the role of the two D-step halves, why the rearranged bridge remains an extension, the endpoint margins in both directions, and exactly which positions determine a local comparison. No computation is needed.
