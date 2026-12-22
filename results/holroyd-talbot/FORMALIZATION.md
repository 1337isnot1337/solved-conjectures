# Lean formalization of the strict star theorem for double partitions

The main theorem is `HolroydTalbotDoublePartitions.strict_weighted_star`, a formal proof of Theorem 2 of [the double-partition note](double-partitions.md). It has no hypothesis standing for an external result. The compression, the weighted allocation and both equality cases are proved in the module. The transitive axioms are `propext`, `Classical.choice` and `Quot.sound`.

## The objects

- `multipartiteUnion P` is the disjoint union over a finite index type of Mathlib's complete multipartite graphs with finite parts `P i j`. The theorem assumes at least three components, at least two parts in each, and nonempty parts. The part sizes are otherwise arbitrary.
- `minMaximalIndep G` is the minimum size of a maximal independent set, defined for every finite `SimpleGraph`. It is $`\mu(G)`$ in the note. `minMaximalIndep_multipartiteUnion` proves that it equals the sum over the components of the smallest part sizes.
- `IsIntersectingIndepFamily G J F` says that all members of `F` are independent, have sizes in `J`, and pairwise intersect. A member is also paired with itself, so it is nonempty.
- `fullStar G J x` consists of all independent sets with sizes in `J` containing `x`. `rankWeight lam F` sums `lam A.card` over the members.

## The main statement

Let `J` be a nonempty finite set of positive ranks with maximum $`r`$ and let $`2r\le\mu`$. Give every rank in `J` a positive real weight. Every intersecting family of maximum weight is a full star. The boundary $`2r=\mu`$ is included.

The formal conclusion states the position of the centre precisely.

- If $`r\ge 2`$, the centre of the given family lies in a largest part of its component.
- For every $`r`$, some star centred in a largest part of its component attains the maximum weight.

The first item fails when `J` contains only rank one. A single one-element set is then a maximum family, and its point can lie in a small part. The sentence on the centre in the written Theorem 2 has to be read with this exception.

`strict_weighted_star_components` is the same theorem for any finite graph with at least three connected components, all of them complete multipartite and none a single vertex. `strict_star_uniform` is the case of one rank, with $`\mu`$ replaced by the sum of the smallest part sizes.

**Lean excerpt**

```lean
theorem strict_star_uniform (hι : 3 ≤ Fintype.card ι) (hκ : ∀ i, 2 ≤ Fintype.card (κ i))
    (hP : ∀ i j, Nonempty (P i j)) (r : ℕ) (hr0 : 1 ≤ r)
    (hr : 2 * r ≤ ∑ i, ⨅ j, Fintype.card (P i j)) (F : Finset (Finset (Σ i, Σ j, P i j)))
    (hF : IsIntersectingIndepFamily (multipartiteUnion P) {r} F)
    (hmax : ∀ F', IsIntersectingIndepFamily (multipartiteUnion P) {r} F' → F'.card ≤ F.card) :
    ∃ y, F = fullStar (multipartiteUnion P) {r} y
```

## Differences from the written proof

The allocation theorem `allocation` is proved from minors of a generic real matrix, a signed-permutation isometry on the middle exterior power and an averaged conditional-energy decomposition. It covers tests on at most $`2r`$ points, and cyclic orders give the other ranks and larger sets. At $`2r=\mu`$ equality is tested on two components whose largest parts have fewer than $`r`$ points. Compressions are undone at rank $`r`$ by an exchange argument on pairs of star members, in place of the cited Borg–Holroyd Lemma 3.3.

## Other results covered

- [Independent traces](independent-traces.md): `independent_trace_bound` is Theorem 1. `independent_trace_star_bound` is the bound for uniform families at $`2r\le\mu`$. `independent_trace_strict` is the strict clause, with the stronger conclusion that the family is a full star.
- [Signed lifts](SIGNED-LIFT-RIGIDITY.md): the three signed-lift theorems below assume a nonempty base system of $`r`$-sets with $`r\ge1`$ whose largest intersecting subfamilies have the size of a largest star. They do not settle signed lifts of arbitrary bases. Under this hypothesis `signedLift_star` proves that all largest intersecting families of the lift are full stars for at least three labels. `signedLift_two_iff` classifies the largest intersecting families for two labels, and `signedLift_two_nonstar_iff` is the criterion by core size. The theorem on largest agreeing families of words is proved in `dictator`.
- [Near-maximum families without a trace](NEAR-EXTREMAL-TRACE-OBSTRUCTION.md): `exFamily_isIntersecting`, `exFamily_no_trace`, `exG_minMaximalIndep` and `exZ_star_max` cover the construction with $`r=m+3\ge 4`$. `exFamily_card_threshold` and `exFamily_card_strict` give the two exact sizes, and `exZ_star_large` the exponential lower bound. `hasIndepTrace_of_card_le_three` covers the minimality of four members. `oneEdge_no_trace_iff` is the four-member certificate: an intersecting family of independent sets in a graph with the single edge $`uv`$ has no trace exactly when it has four distinct members, two meeting in $`\{u\}`$ and two in $`\{v\}`$. For the same kind of graph, `deletion_bound` concerns four independent sets of size $`r\ge4`$, with the two pairs meeting exactly in $`\{u\}`$ and $`\{v\}`$ and all cross intersections nonempty, and a star whose centre is an isolated vertex outside all four sets. The part of the star deleted by them has at least $`4r`$ members when the graph has exactly $`2r+1`$ vertices, and at least $`2r(r+1)-2`$ when it has exactly $`2r+2`$. The theorem says nothing about a centre inside one of the four sets. `deletion_bound_attained` shows that the four exceptional sets of the construction attain both.

## Not covered

- The theorem of the [clique-tree note](clique-trees.md).
- The NP-completeness theorem and the polynomial-time case of the [recognition note](TRACE-RECOGNITION.md).
- The width-two example in the double-partition note, which shows that three components are needed for strictness.
- The unrestricted Holroyd–Talbot conjecture, which remains open here.

[Lean source](../../lean/Conjectures/HolroydTalbotDoublePartitions.lean), with its supporting files in [the module directory](../../lean/Conjectures/HolroydTalbotDoublePartitions).
