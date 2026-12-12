# Sparse deletions with one fewer input than positions

Here we supply the part below the critical window for $`k=r-1`$, $`r\ge5`$. Write
```math
 q=r-1,\quad \lambda=\frac{q^2}{q^2-1}=1+\frac{1}{r(r-2)},\quad
 \alpha=(k-1)\lambda=r-2+1/r,\quad
 A=20r,\qquad m_*=n^{r-\lambda}(\log n)^{q/(q^2-1)}.
```
The target total cost is
```math
 (m_*/n^r)^{1-k}=n^\alpha/(\log n)^{q(k-1)/(q^2-1)} .
```
For steps starting below $`m_*/(\log n)^A`$ we get strictly smaller order. Only a common pattern at each current edge count m is needed. Write $`z=\log_n(n^r/m)`$, so $`z>\lambda`$ in this range.

## A strip with unequal branching numbers

Put $`\rho=1/(4r)`$. For
```math
 \lambda\le z\le z_0=1+1/r+\rho/(2r),
```
set
```math
 \Delta=\min\{\rho,r(z-\lambda)/4\},\qquad
 N=r+\Delta,\qquad v=N(z-1).
```
These satisfy the hypotheses of the [asymmetric ordering lemma](strip-order.md). Indeed $`v\ge 1/(r-2)+4\Delta`$, and for $`z\le1+1/r`$ we have $`v\le1+\Delta/r`$. Above this point $`\Delta=\rho`$ and $`v\le(1+\rho/r)(1+\rho/2)\le 1+\rho`$.

Every n-vertex r-graph with m edges contains the same tree pattern of size
```math
 \gg n^{1-C/N}= n^{2-z-1/N}.
 \tag{1}
```
To see this, use the [conditional point probability construction](https://github.com/1337isnot1337/solved-conjectures/blob/c337a363c3125a9d9aa78808b6692eeec7ad0e0f/research/unavoidable-hypergraphs/embedding.md) with branching exponents $`b_i/N`$ from the ordering lemma. More explicitly, the vertex labels come from the colour classes of an r-partite subgraph retaining a constant fraction of the edges. The corrected weight F for a typical random edge in that construction has total $`z\log n+O(1)`$ and is nondecreasing and supermodular. Apply the lemma to $`W=TF/F(V)`$, where $`T=Nz`$. Thus (1) of the lemma bounds the original conditional point probabilities in position j given the first i positions by
```math
 O\left(n^{-(b_{i+1}+\cdots+b_j)/N}\right).
```
This also holds trivially if the exponent vanishes. All constants are uniform since the parameters stay bounded in terms of r.

Choose one order working for a constant fraction of edges and trim prefixes as in the linked construction. The same probability bounds then hold under sampling conditioned on the surviving prefixes. Independently branching samples with $`\max\{1,\lfloor c n^{b_i/N}\rfloor\}`$ children at level i give a tree, every nonroot node representing a separate vertex. A collision along a random path at position j with a path last sharing its node at level i has probability $`O(c)`$ after the union bound over that split, by the preceding display. Taking c small and pruning to half the children rounded up at every level gives an injection with all paths edges, as proved there. Its size is (1) by the sum of the rates. This pattern depends only on n, r and m.

Consequently m divided by the guaranteed piece size is
```math
 O(n^{r-2+1/N})=O(n^{\alpha-\Delta/(rN)}).
```
When $`\Delta=\rho`$ the saving is a fixed power. Otherwise the saving exponent $`\Delta/(rN)`$ is at least $`(z-\lambda)/(5r)`$. Here
$`n^{z-\lambda}\ge(\log n)^{A-q/(q^2-1)}`$,
so even multiplying the cost by $`O(\log n)`$ for all dyadic intervals gives the claimed strict saving.

## Edges below this strip

Use the [equal-rate strip proof](sparse.md) and the [sunflower theorem of Bradač, Bucić and Sudakov](https://arxiv.org/pdf/2110.11319v2#page=2). With $`u=\lceil r/2\rceil`$ the sunflower gives size $`\gg n^{1-z/u}`$, using single edges as necessary. The cost exponent $`r-1-z(1-1/u)`$ is strictly below $`\alpha`$ when
```math
 z>(1-1/r)/(1-1/u)=
 \begin{cases}
  1+1/r & r\text{ odd},
  \\ 1+1/(r-2) & r\text{ even}.
 \end{cases}
```
For odd r use this throughout $`z\ge z_0`$.

For even $`r\ge6`$ use the equal-rate strip through $`1+1/(r-2)+\eta_r`$ for some fixed small positive $`\eta_r`$, then the sunflower. In the notation of that strip the only needed upper restriction on its parameter $`C=1+(r-1)(z-1)/(2-z)`$ is $`C\le r-3`$. Indeed this suffices for the unique exceptional position bound $`2C\le R-2+C`$, while all the other estimates there use only $`C\ge1`$ and $`R\ge4`$, as the quadratic endpoint checks show. At $`z=1+1/(r-2)`$ its value is $`2+2/(r-3)\lt r-3`$. This proves the needed extension by continuity. The strip gives a cost exponent of
```math
 r-z-(r-2)(2-z)/(r-1)=r-2+(2-z)/(r-1),
```
strictly below $`\alpha`$ by a fixed margin from $`z_0`$ onwards. These estimates finish the dyadic count.
