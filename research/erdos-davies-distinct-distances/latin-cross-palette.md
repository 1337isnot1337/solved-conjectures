# A sharp obstruction to fully matched cross-distance blocks

**Partial result** for [Erdős–Davies #657](https://www.erdosproblems.com/657), [tracking issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). It rules out the saturated bipartite blocks of the abstract metric construction without imposing any internal numerical distances on the sites.

**Proposition.** Let $`A,B`$ be disjoint planar point sets of size $`m`$ whose union has no isosceles triangle, including equally spaced collinear triples in that prohibition. If $`m\ge5`$, their cross distances take at least $`m+1`$ values. This cutoff is sharp: there is a rational eight-point set with no isosceles triple whose two four-point parts determine precisely four cross distances.

In fact the obstruction applies to unequal sets: if $`|A|\ge|B|\ge3`$, $`|A|\ge5`$, all the rows indexed by $`A`$ have the same cross-distance multiset, and all the columns have the same mean squared cross distance, then one part contains an isosceles triangle. The common column multiset is not needed.

## Step 1: the row and column moment constraints force concentricity

Write $`a,b`$ for the centroids of $`A,B`$. The mean of $`|p-q|^2`$ over $`q\in B`$ is $`|p-b|^2+|B|^{-1}\sum_{q\in B}|q-b|^2`$; similarly for the columns. Thus $`A`$ lies on a circle about $`b`$, and $`B`$ on a circle about $`a`$. Both radii are positive.

Let $`S=|B|^{-1}\sum_{q\in B}(q-b)(q-b)^T`$. It is positive definite because three distinct points on a circle are not collinear. Substituting $`|q|^2=2a\cdot q+\text{constant}`$ in $`|p-q|^2`$ gives the row variance as $`4(p-a)^TS(p-a)`$. This variance is the same at every $`p\in A`$. With $`p=b+R(\cos\theta,\sin\theta)`$, its difference from that constant is a trigonometric polynomial of degree at most two. It has at least five distinct zeros modulo $`2\pi`$ and hence vanishes identically (multiply by $`e^{2i\theta}`$ and apply the root bound). The degree-one coefficient is zero, so $`S(b-a)=0`$, giving $`a=b`$. The degree-two coefficient also forces $`S`$ to be scalar; this is not needed below.

## Step 2: the first nonzero angular moment

Normalize separately by the two radii and write the resulting unit complex coordinates as $`X,Y`$. For each $`z\in X`$, the multiset of $`\mathop{\mathrm{Re}}(\overline z w)`$ over $`w\in Y`$ is the same by the cosine law. Applying the Chebyshev polynomial $`T_j`$ for every $`j\ge1`$ makes
```math
\mathop{\mathrm{Re}}(\overline z^{\,j}c_j)
\quad\text{constant on } X,\qquad
c_j=\sum_{w\in Y}w^j.
```
Let $`h=|Y|`$. If $`Y`$ is not a regular $`h`$-gon, there is a nonzero $`c_j`$ with $`1\le j\le\lfloor h/2\rfloor`$: otherwise Newton's identities yield $`e_1=\cdots=e_{\lfloor h/2\rfloor}=0`$, for the elementary symmetric coefficients of $`Y`$. On the unit circle $`e_{h-j}=e_h\overline{e_j}`$ (take complements of subsets in each product), so every interior coefficient vanishes. The monic polynomial of $`Y`$ is then $`t^h+(-1)^h e_h`$, giving a regular $`h`$-gon, a contradiction.

A regular $`Y`$ already contains an isosceles triple. Otherwise use the nonzero $`c_j`$ just obtained. The line $`\mathop{\mathrm{Re}}(\overline u c_j)=\text{constant}`$ meets the unit circle in at most two points, so $`X`$ lies in at most two cosets of the $`j`$-th roots of unity. Since $`|X|\ge h\ge2j`$, this is only possible at equality, when both cosets must be full. Since $`|X|\ge5`$, here $`j\ge3`$, and one coset already contains an isosceles triple.

Finally, if exactly $`m`$ cross distances occur, the no-isosceles condition says every row and every column sees each length once; the preceding obstruction applies. The [exact rational checker](verify_latin_cross_palette.py) verifies sharpness on $`A=\{\pm1,\pm u\}`$, $`B=\{\pm v,\pm u/v\}`$ with $`u=(3+4i)/5,\ v=(5+12i)/13`$. The four squared cross lengths are $`4/65,16/13,36/13,256/65`$.

## Scope and next gap

This directly excludes every saturated site-to-site block in the synthetic example when $`m\ge5`$, even after any reassignment of its internal distances or of its distinct cross label values. The searchable cross-distance literature includes the different asymptotic setting of [Pach and de Zeeuw, *Distinct distances on algebraic curves in the plane*](https://arxiv.org/abs/1308.0177); that result leaves concentric circles exceptional. No novelty for the block lemma is asserted here.

The proof does not show that real patches are saturated. Nor can one simply sum an extra required label over local pairs: two pairs may use the same new label, and even an almost fully matched block need not have constant variance. A useful next step would control the loss of the two moment identities when a small fraction of each palette is missing, with constants uniform as the patches shrink. This does not resolve #657.
