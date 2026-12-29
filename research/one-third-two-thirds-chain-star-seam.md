# Poset balance: a chain-star seam across an ordinal cut

**External status, 29 December 2026.** [Heilman](https://hexagonmath.org/2612.02085v2) and [Aguilera](https://arxiv.org/pdf/2612.27594v1#page=1) report full proofs. See the [scope of the two Lean developments](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/one-third-two-thirds/steps/README.md). The notes here concern specific structural cases.

**Scope.** A structural sufficient condition for exact one-third balance in finite posets of arbitrary size and width. It does not prove the full 1/3–2/3 conjecture. Written proof and direct audit only; no independent review, formalization, or priority claim.

Let a finite poset have a partition into nonempty sides L and R respecting an ordinal order except for a single chain-star: there is an element x in L and a nonempty chain S in R such that the only incomparable cross pairs are x paired with an element of S. All other cross pairs are directed from L to R. If either induced side has an exactly half-balanced pair, then the full poset has a one-third-balanced pair. More generally, if the larger of the two within-side balance constants is d, then the full balance constant is at least d/(1+d). The order-dual cut also satisfies the assertion.

Write S as y_1<...<y_s. The cut hypotheses force x maximal in L: a strict successor of x in L would be below every y_j, a contradiction. They also force S to be an ideal in R, since a predecessor in R outside S of an element of S would be above x and hence force comparability. Let a be the probability that x is last in a uniform extension of L. For j from 1 to s, let q_j be the probability that the first j elements of a uniform extension of R are y_1 through y_j. The q_j are nonincreasing. Let Z=1+a times the sum of the q_j.

A full extension in which no element of R comes before x is precisely a concatenation of extensions of L and R. Otherwise every element of L other than x must come before the first element of R. Only an initial chain prefix y_1 through y_h of the R-extension can come before x; all remaining elements follow x. For each h≥1 this is a bijection with an extension of L ending at x and an extension of R starting with the specified prefix. Conversely those inputs yield a legal extension by inserting x after the prefix. Thus division by the product of the two side extension counts gives normalized total Z and

```math
p_j:=\Pr(y_j\lt x)=\frac{a\sum_{h=j}^{s}q_h}{Z}.
```

Set p_(s+1)=0 and let rho=p_1=1−1/Z be the probability that the ordinary ordinal cut is violated. The successive decrements p_j−p_(j+1)=a q_j/Z are at most 1/Z=1−rho. If rho is between one-third and two-thirds, the comparison with y_1 works. If rho exceeds two-thirds, the sequence from rho down to zero has every decrement smaller than one-third. It must therefore contain a term between one-third and two-thirds. In either case the full poset has a balanced **cross** pair.

In the remaining case rho is below one-third. Conditioned on the cut not being violated, the two inside orders are independent uniform extensions of the induced sides, by the concatenation bijection. A half-balanced pair on either side therefore has each direction in the full poset with probability at least (1−rho)/2, greater than one-third. Without a half-balanced pair, an optimal side comparison has full balance at least d(1−rho), while the cross comparison with y_1 has balance rho. The maximum of these two quantities is at least d/(1+d). In the cases already settled by a cross pair the lower bound one-third is at least d/(1+d), since d is at most one-half. This completes all cases. Reversing the poset preserves balance.

A symmetry inside one side can supply the half-balanced pair even when the seam breaks that symmetry in the full poset. For example, two interchangeable maximal elements in L need not remain interchangeable if only one of them has the incomparable-chain seam. The proof does not assume a global automorphism or a bound on either side's width.

Source comparison: [Aires–Chan–Pak–Panova v2, Lemma 3.2](https://arxiv.org/abs/2609.30888v2) finds incomparability bridges in a different near-extremal reduction. The [gold partition literature](https://doi.org/10.1007/s11083-008-9081-9) and ordinal-sum reductions use related comparison-counting ideas. The result above is the chain-star crossing formula plus the half-balanced-side stability criterion, not a claim about all cuts with an incomparability bridge. The targeted search did not establish priority.
