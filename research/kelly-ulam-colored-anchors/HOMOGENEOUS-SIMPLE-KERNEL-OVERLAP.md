# Kelly–Ulam: a sharp overlap barrier for homogeneous simple kernels

**2026-12-17 · Issue #1643 · Restricted research result.** Let a core on b vertices have an intrinsic t-port set, and suppose its automorphism group induces exactly the natural A_t on these ports. If the port kernel is a direct power of a fixed finite nonabelian simple group T, then for t sufficiently large depending only on |T|,

    b ≥ (1/2) binom(t, floor(t/2)).

No assumptions about the action on auxiliary vertices, its factor correlations, or splitting are needed. In particular this includes arbitrary faithful actions of the [Mathieu pair-kernel examples](MATHIEU-PAIR-NONSPLIT-TEST.md) in the low-degree range. It is a bound for parity-selector cores, not a claim about all reconstruction examples.

## 1. A point that sees many factors has a large kernel orbit

Let M=T^k, and for any point x call a factor marked if it does not fix x pointwise as a group, meaning it is not contained in M_x. If m factors are marked, then [M:M_x]≥5^m. To prove this, discard the unmarked factors, which are contained in M_x and form a direct factor of M. The remaining stabilizer is a subgroup D of T^m containing no full coordinate factor.

Separate the coordinates into F, on which the projections of D are full, and P, on which they are proper. Write D_F and D_P for the projected subgroups. By Scott's lemma, D_F is a product of full diagonal copies of T on disjoint coordinate blocks. Every composition factor of D_P has order strictly less than |T|: its coordinate projections are proper subgroups of T, and successive projections to one coordinate give a filtration with those smaller-order subgroups or subgroups thereof as factors. By Goursat's lemma a subdirect subgroup of D_F×D_P comes from a common quotient. Every nontrivial quotient of a direct power of the nonabelian simple T has T as a composition factor, so no nontrivial common quotient exists. Thus D=D_F×D_P.

No diagonal block in F can be a singleton, because it would be a whole coordinate factor inside D. Therefore the contribution to the index from F is at least |T|^(|F|/2)≥5^|F|, using the classical minimum order 60 for a nonabelian finite simple group. On P each proper subgroup has index at least 5, since a coset action of smaller nontrivial degree would faithfully embed T in the solvable group S_4. Hence that contribution is at least 5^|P|. Multiplication proves the claim, including when either part is empty.

The marked factor set is constant within each M-orbit, since conjugation by M does not permute its factors. Over all M-orbits every factor is marked somewhere by faithfulness. As each orbit has at least as many vertices as marked factors, summing over these orbits also gives k≤b.

## 2. Small degree forces every marked factor into a stabilizer support

Suppose b is strictly below half the central binomial coefficient. All factor orbits then meet the small-index requirement of the [symmetric extension theorem](SYMMETRIC-OUTER-EXTENSION.md), by k≤b. Give each factor an equivariant support B_i of size less than r=floor(t/2) as constructed there. For each E-vertex orbit choose x and let H be its projected stabilizer in A_t. Its index counts the M-orbits in Ex and is at most b. Dixon–Mortimer's small-index theorem supplies H with a support D_x of size less than r: H preserves D_x and contains A_C on its complement C, as the sporadic and equal-block cases are excluded.

The marked factors at x are invariant under H, since E_x normalizes M_x. If a marked factor support B_i meets C, it meets C in a nonempty proper subset: |B_i|<r and |C|>r. Under A_C this intersection runs through all s-subsets of C, where s=|B_i∩C|. This follows by parity correction within either the subset or its complement. Thus the orbit of that factor under A_C has at least binom(|C|,s)≥|C| distinct members, all marked, since taking factor support is equivariant. The kernel orbit of x would then have at least 5^|C|>2^t vertices. This contradicts the bound on b. Consequently every marked support lies inside D_x.

For t≥10 and sufficiently large that (t−r+1)!/2>|T|, the [coupled-factor criterion](COUPLED-FACTOR-SUPPORT-BARRIER.md) now applies to the actual core action: its supports are bounded by r−1 and its complementary alternating groups are larger than T. Hence the 2-closure supplies odd port actions, contradicting the exact port image of the core automorphism group. This proves the size bound.

## 3. Consequence for near-overlap constructions

In the [split selector setting](SPLIT-SELECTOR-OVERLAP-BARRIER.md), restrict to the even action on the largest active component and fix all other ports. The same proof extends this subgroup by odd actions on that component while fixing outside ports (each is a singleton orbit for the restricted action). An odd action there is forbidden by the active-path argument. Thus the core-size bound applies if the restricted port kernel is a direct power of a fixed T. The bounded-component case is linear by the same path count, and the size bound gives the established first two terms

    D ≥ n/L + (3/2)n log₂(L)/L² − O_T(n/L²),    L=log₂ n.

Here n is the parent order and D the number of unmatched cards. Distinct loads, recoverable core and absence of common core-deletion cards are still required. The matching upper construction is in the broader selector architecture; no construction attaining the bound with a specified nontrivial kernel is asserted.

## Audit and attribution

The diagonal-block theorem is Scott's lemma (see [Baddeley–Praeger–Schneider](https://www.ams.org/tran/2006-358-04/S0002-9947-05-03750-5/S0002-9947-05-03750-5.pdf)), and the separate factor extension uses [Gross–Kovács](https://archives.maths.anu.edu.au/people/Kovacs/K051.pdf). Minimal permutation degrees of direct products have earlier results; the proof here uses the stronger per-vertex exponential index estimate for this calculation, not a priority claim for that estimate. The homogeneity assumption matters in the Goursat step: a proper projection from a larger factor could have a simple section isomorphic to a smaller factor. The overall strategy is still restricted to architecture related to [Ivanov's strong-overlap work](https://arxiv.org/abs/2608.11930v1). Written self-audit only, no independent or formal review and no priority claim. Mixed simple types, unrestricted kernels, common core-deletion cards, and ordinary Kelly–Ulam remain open in this work.
