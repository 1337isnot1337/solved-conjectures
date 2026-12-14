# Kelly–Ulam: reconstructing common-neighbor profiles over each two-deletion card type

**Status:** proved ordinary-deck invariant, with a named-color version and a candidate-tag filter. This step does not reconstruct the general graph. Direct written audit only; no independent review, formal certification, or priority claim.

## 1. Ordinary-deck theorem

Let $G$ be simple of order at least three. Fix an exact uncolored graph type $F$ of order $n-2$, and sum over all unordered pairs $S=\lbrace u,v\rbrace$ for which $G-S$ has type $F$. The ordinary vertex deck determines, for each original degree $d$, the total number of surviving degree-$`d`$ vertices in these occurrences adjacent to zero, exactly one, or both of the omitted vertices. In particular it gives the total number of common neighbors of each original degree for this specific card type. It does not in general assign these neighbors to an individual occurrence or identify them inside $F$.

Write $P(t)=\sum_w t^{d(w)}$ for the parent degree histogram. For a one-deletion card with omitted vertex $v$, let $N_v(t)=\sum_{w\sim v}t^{d(w)}$, and let $P_{-v}$ be the ordinary degree histogram *in the card*. Then
```math
 P_{-v}=P-t^{d(v)}+(t^{-1}-1)N_v .
```
The observed polynomials determine the neighbor histogram by uniqueness of division in the Laurent polynomial domain. This is the usual neighbor-degree recovery written in a form that keeps track of original degrees.

For the fixed $F$, let $m_F$ be its multiplicity in the two-deletion multiset. Let $B$ sum the original-degree histogram of survivors over those occurrences. It equals $m_F P$ minus the sum of the omitted vertex monomials. The subtracted sum is known by further-deletion incidences over the one-deletion cards. Let $T$ sum the incidence to both omitted vertices, counted with multiplicity two at common neighbors, again tabulated by original surviving degree. Sum the known $N_v$ over the very same one-card incidences, then subtract $t^{d(u)}+t^{d(v)}$ for every pair occurrence with $uv$ an edge. This correction is known by the [original-degree pair tagging theorem](DEGREE-TAGGED-TWO-DECK.md), including same-degree pairs.

If $C$ is the desired histogram of common neighbors, the measured in-card histogram gives the exact identity
```math
 m_F P_F = B+(t^{-1}-1)T+(t^{-1}-1)^2C .
```
For a single surviving vertex with $j=0,1,2$ deleted neighbors its monomial changes by the factor $t^{-j}=(1+(t^{-1}-1))^j$. Summing proves the identity and hence reconstructs $C$ by unique division. The counts with one or zero deleted neighbors are $T-2C$ and $B-T+C$. The argument uses actual multiplicities, not a choice of matching equal card copies.

In particular, if $C$ is zero, **no** pair giving $F$ has a common neighbor. If also no such pair was adjacent, then every such pair has distance at least three (allowing infinite distance). Where the graph has no triangles or four-cycles, there is no common neighbor for an adjacent pair and at most one for any other pair. In that class the number of pairs at distance exactly two yielding each $F$ is simply $C(1)$. This last conclusion does not hold for general graphs with common-neighbor multiplicity.

## 2. Refined statement for a supplied named-color deck

Let an original full degree vector record each vertex's neighbor counts by old color; retain the vertex's own color as a separate label. For any fixed exact **colored** $F$ on $n-2$ vertices, the colored vertex deck determines, for each surviving old color and each original full degree vector, aggregate counts as above. If the omitted vertices have distinct old colors, the one-neighbor case can also be split by which omitted color the survivor met. The omitted colors are known for $F$ by the deficits in the old-color sizes. Equal omitted colors do not give identifiable endpoint names.

Use a formal variable $X_b$ for each old color $b$ and the monomial $X^{\delta(w)}$ for the original full degree vector. For each surviving old color $c$ take its separate histogram. These parent histograms are known because every one-deletion card identifies the omitted vertex's old color and full degree vector by the lost edge counts between old colors; this is the input used in the [colored two-deletion tagging theorem](DEGREE-TAGGED-TWO-DECK.md). For each one-deletion record of an $a$-colored vertex, its neighbor histograms by original full degree vector and old color are reconstructed by the first identity of Section 1 with multiplier $X_a^{-1}-1$. Indeed the only vector change at a neighbor is subtraction of the $a$ coordinate basis vector. This step does not assign labels to individual surviving vertices.

For the fixed colored $F$ and survivor color $c$, put $A=X_a^{-1}-1$, $D=X_b^{-1}-1$ for the two omitted colors. If $a\ne b$, let $U$ count neighbors among survivors of the deleted $a$-colored vertex, and $V$ neighbors of the deleted $b$-colored one, in each case aggregated over the occurrences. Compute them from the one-deletion incidence sums for each missing color, subtracting the omitted endpoint's known color/vector monomial in each adjacent occurrence. That subtraction uses the colored pair tags, which give the original two full vectors and their adjacency with multiplicities. If $a=b$ only the sum $U+V$ is needed and is computable without orienting the endpoints. Similarly $B$ is computable by subtracting both omitted contributions from the multiple of the parent histogram of color $c$.

For this one survivor color the measured histogram $H$ in color $c$ of the actual $F$ satisfies
```math
 m_F H=B+A U+D V+A D C .
```
For a survivor in both neighborhoods its exponent shifts by both unit vectors, so its factor is $(1+A)(1+D)$; the other three cases give the other terms. The Laurent polynomial ring is an integral domain and $AD$ is nonzero even when $a=b$, so the equation uniquely gives $C$. For distinct omitted colors the four histograms are $C$, $U-C$, $V-C$, and $B-U-V+C$. For equal omitted colors use $C$, $U+V-2C$, and $B-U-V+C$.

## 3. Exact consistency test for a proposed individual tag

For a particular candidate pair of one-deletion records giving a fixed $F$, each endpoint's old color, original full degree vector, and full neighbor histogram is supplied by its record. The degree/colored-edge deficits fix the candidate adjacency bit as in the earlier tagging theorem. Subtract the other endpoint where appropriate, and apply the same identity with one occurrence. The quotient must be a Laurent polynomial with nonnegative integral coefficients supported on possible original survivor vectors. Moreover the reconstructed mask histograms must all have nonnegative coefficients (and the losses must respect the available neighbor coordinates). Failure rejects the candidate edge in the [type-incidence system](ALTERNATING-CLIQUE-PAIR-TAGS.md), even when simpler degree and clique constraints pass. When tags already isolate individual occurrences by endpoint types with fixed neighbor histograms, the quotient gives the same exact degree-graded common-neighbor count in each such occurrence. Passing this check is not a sufficient graph gluing condition.

## Attribution and audit

The input is the classical edge-count recovery of original degree and the usual one-card neighbor-degree recurrence, followed by the earlier two-deletion degree and full-vector tags. For context see [Myrvold](https://doi.org/10.1016/0012-365X(92)90053-I) and [Groenland, Johnston, Kupavskii, Meeks, Scott and Tan](https://doi.org/10.1016/j.jctb.2022.07.004) on reconstructibility of degree sequences. The claimed step is the mixed second difference of the survivor degree histograms, and the separation of the degree-vector and endpoint color information **over a fixed exact card type**, not reconstructibility of the full pairwise common-neighbor matrix. Priority is unverified. The written audit checked both deletion orders, adjacent endpoint subtraction, equal omitted colors, multiplicity factors, and the need for no four-cycles in the distance-two counting corollary.
