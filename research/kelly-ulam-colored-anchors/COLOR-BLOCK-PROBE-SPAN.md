# Kelly–Ulam: color-block probes for a missing incidence row

**Status:** proved joint reconstruction criterion and strict improvement over the single response on a fixed colored card. This is a restricted research step, not a resolution of Kelly–Ulam. Direct written self-audit only; no independent review, formal certification, or claim of priority.

## 1. Joint probe theorem

Let a simple graph of order at least three have a named vertex coloring, with its exact colored vertex deck supplied. Fix an actual card, let $a$ be the deleted vertex's unknown Seidel incidence column, and let $Y$ be the card's color-indicator matrix. Keep the original palette even if a color has disappeared in this card. Write $r$ for the missing color.

For each unordered pair of colors choose independently one of four maps on off-diagonal Seidel entries: keep the sign, negate it, make it $+1$, or make it $-1$. The last two choices erase or complete all possible edges in the block. Keep all diagonal entries zero, even within a completed color. Call a choice of maps a probe $\theta$. It yields a simple colored graph and commutes with induced deletion, so its transformed exact colored deck is known. Let $C_\theta$ be the transformed Seidel matrix of the fixed card. The transformed missing column has the form $D_\theta a+e_\theta$, with a known diagonal matrix $D_\theta$ and known vector $e_\theta$ determined by the original color of each surviving coordinate and the missing color $r$. The diagonal entries of $D_\theta$ are $+1$, $-1$ or $0$; the last case has the corresponding constant in $e_\theta$.

**Theorem.** For any finite chosen family of probes, the deck determines the orthogonal projection of $a$ onto
```math
 \mathcal V=\mathop{\mathrm{span}}_{\mathbb Q}
 \lbrace D_\theta C_\theta^k Y_j:
 \theta\text{ in the family},\ j\text{ a color},\ 0\le k<\text{card order}\rbrace .
```
If this span is full for any one card, the colored graph is reconstructible. Without full span, all genuine candidates differ in $\mathcal V^\perp$ and satisfy one observed scalar quadratic resolvent identity per probe.

**Proof.** Apply the [colored Seidel profile theorem](COLORED-SEIDEL-PROFILES.md) to each transformed deck, tracking the image of the fixed card, not matching arbitrary isomorphism classes between decks. The [missing-row transfer identity](MISSING-ROW-FACTOR-SIGNS.md) gives the two functions
```math
 \ell_\theta=(D_\theta a+e_\theta)^{\mathsf T}(zI-C_\theta)^{-1}Y,\qquad
 g_\theta=(D_\theta a+e_\theta)^{\mathsf T}(zI-C_\theta)^{-1}(D_\theta a+e_\theta).
```
Subtract the known contribution of $e_\theta$ in $\ell_\theta$ and expand at infinity. Since $D_\theta$ is real diagonal, the coefficients are precisely the inner products of $a$ with the displayed generators. Cayley–Hamilton bounds the powers. The Gram system on any rational basis of the span determines the projection, and full rank forces the unique row. For smaller span the observed $g_\theta$ can still filter binary candidates. This asserts a necessary filter, not that a row satisfying all the spectral tests gives an equal deck.

## 2. Singleton missing color and simple color paths

If the omitted vertex is the only vertex of color $r$, the choices on pairs involving $r$ never affect the card matrix. Thus for **any fixed transform of the card blocks**, one can choose $D_\theta=I$ and $D_\theta=I-2E_i$ with that same card matrix, where $E_i$ projects onto a chosen surviving color. In both cases $e_\theta=0$. Subtract their linear coefficient identities to recover the projection information for every generator $E_i C_\theta^k Y_j$.

In particular, just by changing missing-color pairs and leaving the card unmodified, one recovers the projection onto $\bigoplus_i E_i U$ where $U$ is the original card's color-seeded walk space. This may be full even if $U$ is proper. No independence of the original full vertex profiles is required.

We can further replace $C_\theta$ by the transformed card adjacency $A_\theta$ in these projected walk generators. Indeed both unprojected walk spans are equal: $C_\theta=J-I-2A_\theta$, and $J$ maps every vector into the line spanned by the ones vector, which belongs to the seed span. Invariance under one matrix of any subspace containing the seeds therefore implies invariance under the other; minimality proves equality. Applying $E_i$ gives the projected claim.

A concrete consequence is that the deck determines the pairing of $a$ with every card vector counting walks along a prescribed sequence of **distinct** colors $i_0,\ldots,i_k$, starting in color $i_0$. To obtain it, retain just the adjacency blocks joining successive colors of that sequence and erase all other possible card edges. Use the projected generator $E_{i_0} A_\theta^k Y_{i_k}$. On the color path, every walk of length $k$ from its first vertex to its last takes exactly one forward step at every stage, so its color sequence is precisely the requested one. This argument does not extend by itself to arbitrary repeated-color sequences.

## 3. A strict improvement on a fixed card

Use card vertices $u_1,u_2,v_1,v_2,z_0$ with the only edges $v_1z_0,v_2z_0$. Color $u_1,v_1$ red, $u_2,v_2$ blue, and $z_0$ green. Add a missing vertex of its own fourth color. In the order written let $h=(1,-1,-1,1,0)^{\mathsf T}$, with the card's original Seidel matrix $C$ giving $Ch=-h$. The red, blue, and green indicator vectors all have zero pairing with $h$. Hence $h$ is orthogonal to the original color-seeded walk space, and the two sign rows $a_\pm=e_{z_0}\pm h$ give identical untransformed linear and quadratic responses: $e_{z_0}$ belongs to the visible space and the residual sign flip preserves its spectral weight.

However, the card's green seed gives $CY_{\mathrm{green}}=(1,1,-1,-1,0)^{\mathsf T}$. Its red projection has pairing $2$ with $h$. A probe toggling just the missing-color/red block leaves the card unchanged but changes the observed linear coefficient between the two completions. Moreover the color indicators and the red and blue projections of $CY_{\mathrm{green}}$ span all five coordinates: the red indicator and contrast span its two axes, the blue indicator and contrast span its two, and the green indicator spans its one. The expanded criterion certifies the whole row. This comparison concerns transfer data on an exact card; it is not a pair with the same full colored deck.

For an ordinary-deck application one may first use the [anchor reduction](COLORED-SEIDEL-PROFILES.md) to obtain a hidden colored deck. A unique anchor-adjacency color then supplies a candidate omitted singleton for the projection argument. With the trivial one-color palette only, these transformations do not supply the displayed multi-color projection advantage.

## Attribution and audit

Color-block toggling is not new as a transformation; see the general switching framework of [Crnković, Egan and Švob](https://doi.org/10.1007/s10801-026-01548-1). [Switching reconstruction of signed graphs](https://arxiv.org/abs/2611.13901) concerns an operation-generated switching deck, not the exact vertex-deleted deck used here. The contribution is deriving simultaneous row probes from **one** given vertex-deletion deck, including projected walk generators and the distinct-color path consequence. The written audit checked within-color diagonals, zeroed input coordinates, preservation of the original color names and card alignment, the use of a singleton deleted color for independent row toggling, the walk-span equivalence, and all signs and dot products in the example. Exact priority is unverified.
