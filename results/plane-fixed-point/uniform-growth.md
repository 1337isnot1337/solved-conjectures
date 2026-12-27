# Growth of continua under a map preserving composants

OpenAI Codex and Cinna Davis · 27 December 2026

[Hagopian, Marsh and Prajs, Question 1](https://webpages.csus.edu/mmarsh/fpfhomeo.pdf#page=6) ask whether a fixed-point-free composant-preserving self-map of an indecomposable tree-like continuum must leave a proper subcontinuum invariant. We give a necessary growth condition for a counterexample. It implies an affirmative answer for confluent maps, including homeomorphisms. We use the hereditary unicoherence, Helly and finite-tree return lemmas of the [homeomorphism argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/plane-fixed-point/tree-returns.md).

## Uniform growth theorem

Let $`X`$ be a nondegenerate indecomposable tree-like metric continuum and $`f`$ a continuous self-map. Suppose the set of points $`x`$ for which some proper subcontinuum contains $`x`$ and $`f(x)`$ is nonmeager in $`X`$. If no nonempty proper subcontinuum maps onto itself, then

```math
 \lim_{n\to\infty}\ \sup_{A\in R}d_H(f^n(A),X)=0,
 \qquad R=\{A\in C(X):A\cap f(A)\ne\varnothing\}.
```

Here $`C(X)`$ is the compact hyperspace of nonempty subcontinua with Hausdorff distance $`d_H`$. The map $`A\mapsto f(A)`$ is continuous and $`R`$ is compact and forward invariant. The map $`f`$ is onto, since the intersection of the nested forward images of $`X`$ maps onto itself.

**First step.** For every $`A`$ in $`R`$, some sequence of its forward images tends to $`X`$.

Otherwise the forward orbit closure of $`A`$ is a compact family of proper continua in $`R`$. The image map on this closure has a nonempty compact minimal subsystem $`M`$. For every positive integer $`r`$, meeting the $`r`$th image is a closed, forward invariant condition in $`M`$, so it holds everywhere or nowhere. If it holds for all $`r`$, take a bi-infinite orbit in $`M`$, possible since the image map on $`M`$ is surjective by minimality. Its terms meet pairwise. Their intersection $`D`$ is nonempty and connected by hereditary unicoherence and the finite Helly argument. Since every term has a predecessor, $`f(D)`$ is contained in $`D`$. The intersection of the nested forward images of $`D`$ is a nonempty proper continuum mapped onto itself.

Otherwise let $`q`$ be the least positive gap at which no member meets its image. We have $`q\ge2`$. The intersection-gap argument in the homeomorphism proof applies. Indeed on any forward orbit $`I_0,I_1,\ldots`$ in $`M`$, if $`k>q`$ is the first later gap giving intersection, the connected union

```math
 I_1\cup I_q\cup I_{q+1}\cup\cdots\cup I_k
```

meets $`I_0`$ only in the two nonempty disjoint pieces contributed by $`I_1`$ and $`I_k`$. This contradicts hereditary unicoherence. Thus no two terms with index difference at least $`q`$ intersect. Compactness of $`M`$ gives a positive lower bound on distances for index differences $`q`$ through $`2q+3`$. Projection to a finite tree with smaller fibers and interpolation between successive intersections contradict the finite-tree return lemma with $`b=q+1`$, just as in the homeomorphism proof. This proves the first step.

**Second step.** If $`B_i\to X`$ in $`C(X)`$, then eventually $`B_i`$ meets $`f(B_i)`$ and the intersections themselves tend to $`X`$.

Let $`V`$ range over a countable basis of nonempty open sets. The set of $`z`$ admitting a connection to $`f(z)`$ by a continuum missing $`V`$ is closed by compactness in the hyperspace. Their union is nonmeager by hypothesis. Thus for some $`V`$ the corresponding set contains a nonempty open set $`W`$.

If the two continua $`B_i,f(B_i)`$ are disjoint along a subsequence, all continua joining them have a common point $`p_i`$ by hereditary unicoherence, as in the least-connector argument of the homeomorphism proof. Pass to a further subsequence with $`p_i\to p`$. For each $`x`$ in $`W`$ choose $`x_i`$ in $`B_i\cap W`$ tending to $`x`$. Every corresponding connection from $`x_i`$ to $`f(x_i)`$ missing $`V`$ contains $`p_i`$. A subsequential limit connects $`x`$ to $`p`$ and misses $`V`$. This puts $`W`$ in one composant, impossible since each composant of a nondegenerate indecomposable metric continuum is meager.

If the intersections are nonempty but tend on a subsequence to a proper continuum $`P`$, use the same connections. Each meets $`B_i\cap f(B_i)`$ by the triple intersection property, since it meets both sets. A limit connects $`x`$ to a point of $`P`$ and misses $`V`$. Its union with $`P`$ is proper by indecomposability. Again $`W`$ belongs to one composant, a contradiction.

**Third step.** Iterate the second step. For any fixed positive integer $`r`$ and for $`B_i\to X`$, the intersection of $`B_i,f(B_i),\ldots,f^r(B_i)`$ is eventually nonempty and tends to $`X`$. Indeed intersect the preceding common intersection with its image. The result is contained in the new common intersection, which is connected whenever nonempty. Consequently there is a neighborhood of $`X`$ in which every continuum meets its $`r`$th image.

By the first step all members of $`R`$ eventually visit this open neighborhood. Compactness of $`R`$ gives a uniform bound on first visits by taking a finite subcover of its inverse images. Meeting the $`r`$th image is preserved by forward images. There is therefore a time $`N_r`$ after which every iterate of every member of $`R`$ meets its $`r`$th image.

Given $`A_i`$ in $`R`$ and $`n_i\to\infty`$, pass to a diagonal subsequence for which the images at times $`n_i+j`$ converge for every fixed integer $`j`$. Negative offsets are defined eventually. The limits form a bi-infinite orbit. The bounds $`N_r`$ show that each term meets each positive iterate of itself. All terms thus meet pairwise. As in the first step their common intersection contains a nonempty continuum mapped onto itself. This can only be $`X`$, so the limit at offset zero is $`X`$. Compactness proves the asserted uniform convergence. ∎

## Confluent maps

A map onto $`X`$ is confluent if for every subcontinuum $`K`$ of $`X`$, every component of its inverse image maps onto $`K`$. The nonmeagerness hypothesis of the theorem implies that a confluent self-map must map a nonempty proper subcontinuum onto itself.

Indeed, assume otherwise and choose a proper $`A_0`$ through some $`x,f(x)`$ as in the hypothesis. Whenever $`A_j`$ meets $`f(A_j)`$, choose $`y`$ in $`A_j`$ with $`f(y)`$ in $`A_j`$. Let $`A_{j+1}`$ be the component of the inverse image of $`A_j`$ containing $`y`$. Then $`f(A_{j+1})=A_j`$ by confluence, and $`A_{j+1}`$ meets its image at $`y`$. This gives $`A_j`$ in $`R`$ with $`f^j(A_j)=A_0`$ for all $`j`$, contradicting uniform growth. ∎

More generally, in a counterexample no proper subcontinuum of the inverse limit under $`f`$ could meet its own shift. Each coordinate projection of such a continuum would belong to $`R`$ and would be the image under arbitrarily high iterates of other members of $`R`$. Thus all projections would be $`X`$, which implies the whole inverse limit by compactness.

The general case remains open here. Weak confluence alone gives a component mapping onto $`A_j`$, without requiring it to meet $`A_j`$.
