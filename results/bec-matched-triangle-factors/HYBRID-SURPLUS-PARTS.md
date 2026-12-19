# Bollobás–Eldridge–Catlin: hybrid packing with one side's surplus piece count

**Status:** Proved exact-product packing for a hybrid partition class. One side may have many substantially subcap pieces while the other has bounded errors around its cap size. Direct written self-audit only; no independent mathematical review, Lean, priority claim, or unrestricted resolution.

Fix positive $`\kappa\le1/2`$, γ, a cap-ratio bound, and constants $`w,E\ge1`$. Let A,B be comparable and sufficiently large. Both graphs have order AB−1, and their maximum degrees are at most A−1 for H and B−1 for F. The source H has at least $`(1+\gamma)B`$ **regular** parts with sizes in $`[ \kappa A,A ]`$, and possibly one special part of size below $`\kappa A`$. Its exterior degrees are at most $`\delta A`$ for sufficiently small δ. The target F has Q parts with sizes in $`[B-w,B+w]`$, of exterior degrees at most E. Then they pack. In particular, this is genuinely asymmetric in allowable piece-order errors.

## When the target count is at least A

Apply the [interval simple-grid argument](INTERVAL-SIMPLE-GRID.md) to regular source count P and upper/lower bounds $`M=A,m=\kappa A,N=B+w,l=B-w`$. For an actual row subset of size k its demand is at most $`\min(kM,n-m(P-k)_+)`$, even if there is a small special source row. This upper envelope has the same affine crossing as the interval argument and becomes n at P. The target has no special column. Here $`P-N=\Omega(B)`$, $`Q-M\ge0`$ and $`\sigma=MN-n=Aw+1`$. At the crossing, the interval product criterion holds for large caps, even if $`Q-M=0`$: after canceling the positive σ it suffices that $`(P-N)m+\sigma\ge(M-m)(N-l)`$, whose left side grows quadratically in the comparable caps and whose right side is O(A). The endpoint $`P\ge N`$ gives the full capacity. Thus a simple grid exists.

Pin the special H row if present; it puts at most one pin in each F column. All regular free pools have sizes at least fixed fractions of the respective caps. The [pinned remainder audit](RECOGNITION-LOW-DEGREE.md) applies: no opposite pins overlap, all free exterior weights are small for small δ, and the forbidden pin-in-column events have small charge. This packs the two graphs.

## When the target count is below A

Write $`Q=A-q`$ and $`P'=B+p`$ for the total source count including its possible special row. Here p is at least γB, and q is a positive bounded integer: $`Q\ge(AB-1)/(B+w)`$ and A,B are comparable. Denote individual H orders by $`m_i`$ and F orders by $`n_j`$. Relative to a one-position-per-cell grid let $`x_i=m_i-Q`$ and $`U=\sum_i(x_i)_+`$. Only F-oriented doubles will be used. There are enough F nonedges for U pairs, because

~~~math
(m_i-Q)_+\le \frac{q}{A}m_i\quad(m_i\le A),
\qquad
U\le\left\lfloor q(AB-1)/A\right\rfloor=Bq-1 .
~~~

The sum of F nominal surpluses $`(n_j-B)_+`$ is at least Bq−1, and each positive part supplies a matching of that size in its own complement. Indeed, for a part with $`t=n_j-B>0`$, its complement has minimum degree at least t. If a maximum matching has size less than t, there are two unmatched vertices since $`B+t>2t`$. These have no edges to any unmatched vertex. For each matched edge, at most two edges can join its endpoints to the two unmatched vertices, since otherwise an augmenting path of length three exists. The sum of the two unmatched degrees is therefore below $`2t`$, a contradiction.

Select U such objects and assign them to source rows with quotas $`x_i^+`$, at most q per row; the pairs assigned to a row must be independent in F and from distinct target parts.

For large U use the [prescribed-size swap lemma](UNDERSIZED-CAPACITATED-PAIRS.md) with no forbidden colors: the conflict degree is at most $`w+2E`$ and the maximum quota q is bounded. For U below that fixed swap margin, choose the objects from distinct positive F parts and with all chosen endpoints independent in F, greedily. There are at least $`(Bq-1)/w`$ positive F parts, and each previous pair forbids only its own part and at most 2E exterior-neighbor parts. Any assignment into the quotas then works. Double and pin the selected cells.

For column j, let $`a_j`$ count its F doubles. To get its correct size delete $`P'-n_j+a_j`$ cells, all in negative source rows; each column demand is between $`p-w`$ and $`p+w`$, since $`a_j\le(n_j-B)_+`$. The total row and column deletion demand is $`R=P'Q-n+U`$, and row i needs $`x_i^-`$ deletions. If there is a special row, satisfy its demand first using distinct columns, all of which have positive demand for large B. This first row needs at most Q deletions and is negative because $`m_i<\kappa A\le A/2<Q`$. The remaining row demands are at most $`Q-\kappa A`$ and remaining column demands at most $`p+w`$. Their total is at least

~~~math
pQ-Bq+1-Q \ge (Q-\kappa A)(p+w)
~~~

for sufficiently large caps: the difference has main term $`\kappa A p=\Omega(AB)`$ and other terms O(A+B), since q,w are bounded. The classical degree criterion with total at least the product of the two maximum demand degrees supplies the residual deletions. No deletion meets a double: deletion rows are negative and double rows positive.

Pin the remaining special-source labels if any, one in each of its used target columns. There is no F pin in that row, and each regular source row contains at most 2q F pins, independent in F. The free pools in the two graphs have size at least $`\kappa A`$ and $`B-3w-1`$, respectively (the special row has no free labels). Thus the [two-sided forced-pair conflict audit](TWO-SIDED-FORCED-CARRIERS.md) applies with a bounded number of pins per carrier, exterior charge O(δ)+o(1), and no doubly pinned positions. All graph edges are packed.

## Recognition consequence

On the H side the [low-degree recognition theorem](RECOGNITION-LOW-DEGREE.md) gives cap-sized strong components for high vertices whose neighborhoods miss fewer than a fixed $`\rho A`$ pairs with $`\rho<1/2`$. If a fixed positive fraction of H vertices are in the low-degree class, group those vertices into parts of size at most A/2 and one possibly small remainder. This gives the needed positive fraction of extra source parts. On the F side the [bounded-error recognition calculation](BOUNDED-ERROR-RECOGNITION.md) supplies the bounded-error pieces and constant exterior bound. Neither partition is required as input in this consequence.

**Attribution.** Original conjecture: [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin. The proof uses classical bipartite degree realization and the injection local lemma of [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). Compare [Kim–Liu](https://arxiv.org/abs/2612.10346) for general asymptotic and bounded-cap packing. A targeted primary-source check did not establish priority or an unrestricted exact resolution.

[Research provenance](https://github.com/1337isnot1337/solved-conjectures/blob/3bc2d8e1ffaec6ed5d47b7530762a05946de61a8/research/bec-hybrid-surplus-parts.md). [Audit](AUDIT.md#asymmetric-grids-and-half-cap-recognition).
