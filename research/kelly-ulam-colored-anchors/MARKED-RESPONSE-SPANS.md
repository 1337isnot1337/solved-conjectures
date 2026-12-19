# Kelly–Ulam: tagging deletions by marked response spans

**Status:** proved conditional tagging and reconstruction criteria for the ordinary deck, not an unrestricted resolution. Direct written self-audit only, no independent review, formal verification, or priority claim.

## Statement

Let $G$ be simple on $n\ge3$ vertices. Fix $2\le t\le n-1$ and a set of named marked vertices. Each mark is identifiable in the parent and in every card omitting at most $t$ vertices, whenever it survives, and its absence is also identifiable. These identifications must be functions of the ordinary deck and the individual card, not additional input labels. For example, choose original degrees whose gaps from **every other vertex's degree** exceed $t$. The interval from a mark's original degree minus $t$ to that degree then detects the surviving mark, and contains no other possible surviving vertex. The result also permits other independently justified identifications.

Use the all-ones vector and marked coordinate axes as the columns of a matrix $X$, with ones first. Put $R(z)=(zI-A)^{-1}$, and define the response profile $b_v(z)$ to be the column transpose of row $v$ of $RX$. A profile type is the full vector of rational functions $b_v$, with equality componentwise. Restrict the types to nonmarked vertices.

**Theorem.** The ordinary deck recovers the profile multiset, with each nonmarked profile attached to its one-deletion card. Suppose every set of at most $t+1$ distinct nonmarked profiles is linearly independent over the rational-function field, with the condition truncated at the number of available types. Then, for each deletion of at most $t$ vertices avoiding the marks, the ordinary deck recovers from the resulting card the omitted multiset of full response types and the number of edges among the omitted vertices in each pair of types. These labels need not be visible on surviving vertices of the card. Repeated types and arbitrary internal edge patterns of the omitted set are allowed.

In particular, with $t=2$, if the nonmarked types are all singleton, the ordinary graph is reconstructible. More generally, the same is true if every type pair, including a type paired with itself, induces all possible edges or none between its applicable distinct vertices. The latter structural property is checked from the recovered edge counts and need not be assumed for an equal-deck competitor.

## Proof

The one-deletion deck gives every exact smaller-card multiset: deleting a further $k-1$ vertices from each card counts each size-$`k`$ deletion $k$ times. Mark avoidance is detected directly in each card. Tutte's characteristic-polynomial theorem gives the parent characteristic polynomial $P$, and the [rooted Krylov reconstruction note](ROOTED-KRYLOV-RECONSTRUCTION.md) gives the parent response $X^{\mathsf T}RX$ because the marks have named deletion cards. Here the mark-identification hypothesis already ensures those cards are recognizable down to size $n-t$.

Let $S$ be the omitted vertices of one mark-avoiding card and $T$ its surviving set. This card supplies the response of its own adjacency matrix with $X$ restricted to $T$, since the marks in it can be read and the all-ones column restricts to the all-ones column. Subtract it from the parent response:
```math
 Z_S=X^{\mathsf T} R X -
 X_T^{\mathsf T}(zI-A[T,T])^{-1}X_T
 = B_S R[S,S]^{-1} B_S^{\mathsf T},
 \qquad B_S=(b_v:v\in S).
```
For the equality, apply the block inverse identity
$(zI-A[T,T])^{-1}=R[T,T]-R[T,S]R[S,S]^{-1}R[S,T]$ and expand both quadratic forms. This argument includes the all-ones column with its nonzero entries at omitted vertices; dropping those terms would not give the asserted identity.

For $S=\lbrace v\rbrace$, Jacobi gives $R_{vv}=P_{-v}/P$. Multiplying $Z_S$ by this factor gives $b_v b_v^{\mathsf T}$. Its first diagonal entry has a unique rational square root with leading term $z^{-1}$, because that component is $(R\mathbf1)_v$. Dividing the first column by this root recovers the full signed vector. The same exact card gives the original degree of the omitted vertex if needed.

For arbitrary $S$, the image of $Z_S$ equals the span of the distinct profiles in $S$, taken over the rational-function field. The inclusion into that span follows from the formula. For equality, specialize to sufficiently large real $z$, where $zI-A$ is positive definite and $R[S,S]^{-1}$ is positive definite. Hence $Z_S$ has the rank of $B_S$ at each such $z$. Rational-function ranks agree with the specialized ranks away from finitely many poles or zeros of nonzero minors. This proves equality of algebraic ranks and images. The recovered span contains precisely the distinct profiles in $S$: any other type in it would give a dependence among at most $t+1$ distinct profiles. In particular the span identifies which types are present without separating repeated occurrences yet.

Choose any fixed order on these types and let $U$ have the distinct profile columns in that order. They are independent. Choose a rational left inverse $L$ of $U$; for the proof let $J$ be the incidence matrix with one unit column per omitted vertex in the row of its type. Then $B_S=U J$, and the observable matrix
```math
 L Z_S L^{\mathsf T}= J\,R[S,S]^{-1}\,J^{\mathsf T}
```
does not depend on the choice of left inverse. Expansion at infinity gives
```math
 R[S,S]^{-1}=zI-A[S,S]+O(z^{-1}).
```
Consequently the coefficient of $z$ is $JJ^{\mathsf T}$, the diagonal of type multiplicities. The negative constant coefficient is $J A[S,S]J^{\mathsf T}$, counting cross-type edges once in each corresponding ordered entry and same-type edges twice on the diagonal. This proves tagging, including coinciding profiles. The set $S$ need not induce a forest or satisfy any prescribed degree-sum sparsity.

## Reconstruction and concrete hypothesis tests

With $t=2$, the edge counts over the marked-avoiding pair deck give one count for every pair of nonmarked profile types upon aggregation. Each unordered vertex pair occurs once in the actual two-deletion multiset; its exact card multiplicity was recovered with the common divisor two before this aggregation. Marked-to-nonmarked edges are the $z^{-2}$ coefficients of the mark coordinates in each identified nonmarked profile, and the marked-to-marked edges are the corresponding coefficients of the parent response. Thus the singleton case gives every edge, and the zero/full case gives every edge modulo permutation inside each type. The checks all apply to the deck, not to the analyst's choice of a coordinate labeling.

For $t=2$ one simple sufficient independence test is that **distinct profile types have distinct zero-one adjacency patterns to the marks**. To prove this, multiply the first profile row by $z$ and the mark rows by $z^2$, then take the limit at infinity. The limiting columns are $(1,a)^{\mathsf T}$ with $a$ those distinct binary patterns. Every triple is independent: a line through two distinct binary vectors intersects the binary cube only at those two points (use any coordinate on which the endpoints differ). Hence the corresponding minors of the rational profiles are nonzero. When some patterns coincide the actual rational minors can still prove independence, using longer walks rather than just incidences.

The general-position hypothesis is essential to the span argument, not asserted to follow from mark separation. If there are no useful marks and several different nonmarked profiles, a one-dimensional response has no ability to distinguish their spans. If an entire omitted span contains additional deck-listed types, the proof does not identify the actual subset; principal-minor and incidence constraints can then be used as extra tests, with no guarantee of uniqueness.

## Attribution and audit

Block inversion, Tutte's ordinary-deck polynomial theorem, and the rank-one recovery of walk profiles are prior inputs. See [Lv, Wang, Wang and Zhang, *The spectral reconstruction problem revisited*](https://doi.org/10.1016/j.laa.2025.09.020), the [published non-main spectral-width note](https://itsdavis.com/solved-conjectures/results/kelly-ulam-nonmain-spectral-width/proof/), and the rooted Krylov note linked above. [Groenland, Johnston, Scott and Tan](https://doi.org/10.1007/s11856-025-2858-3) address reconstruction from smaller cards; this argument concerns labeling deletions inferred from the whole ordinary deck, not recovering the graph from a smaller-card multiset alone. It replaces a whole-vertex lattice generation assumption with card-visible marks and short lists of independent response profiles. Exact priority for this span-and-edge-count combination is uncertain. The written audit checked the signs, repeated types, rank specialization, multiplicity division, marks in the all-ones restriction, and recovery of both within-type and cross-type counts.
