# Paying for exceptions in both parts of the graph

**Partial theorem for [Erdős problem 1033](https://www.erdosproblems.com/1033), 12 December 2026.** The [two-neighborhood theorem](two-neighborhoods.md) requires a partition with two internal edge bounds. We can violate **both** bounds by using missing pairs in opposite directions. Two disjoint sets of missing pairs suffice. This gives a criterion involving the sizes of degree classes at a largest edge, and a further restriction on [the finite maximizing reduction](top-edge.md).

## Degree-class criterion

Use a finite probability space with symmetric weights $`W_{ij}\in[0,1]`$, normalized degrees $`d_i`$, and edges for positive weights. As usual triangles count repeated positions. Suppose all triangle sums are at most the [optimized coefficient](optimization.md) $`y`$. Suppose an edge of greatest endpoint sum joins a maximum-degree vertex to a vertex $`j`$ of degree $`p`$. Write
```math
 D=\max d,\qquad z=D+p-1,\qquad l=y-D-p .
```
Assume $`z\gt0`$ and $`l\lt p`$. Take the following sets, using positive adjacency in the neighborhoods:
```math
\begin{aligned}
 Z&=\{d\le l\},\qquad S=N(j)\cap\{d=D\},
 \\ U&=\bigcup_{v\in S} N(v),\qquad H=V\setminus(U\cup Z),
 \\ R&=U\cap\{d=p\},\qquad \epsilon=|Z|-z .
\end{aligned}
```
Every common neighbor of the endpoints of a largest edge lies in $`Z`$, so $`\epsilon\ge0`$. We have $`j\in R`$. In particular $`S`$ is independent, since $`D\gt l`$, and $`S\subseteq H`$. All vertices of $`U`$ have degree at most $`p`$. Also $`N(j)\subseteq H\cup Z`$, since any neighbor in $`U`$ would complete a triangle on a largest edge. Thus
```math
 p-|Z|\le |H|\le1-D\lt p .
```

**Theorem.** The mean degree is at most $`1/2`$ if
```math
 |S|\ge 1-D-|H|
 \quad\hbox{and}\quad
 |R|\ge |H|-|S| . \tag{1}
```
In the second inequality one may replace $`|H|-|S|`$ by the maximum weighted degree in the graph of edges in $`H`$ with endpoint sum greater than $`y-p`$. In particular, if every point of $`H`$ sees some point of $`R`$, it suffices to have $`|S|,|R|\ge\epsilon`$. A single edge need not dominate the graph.

Indeed $`1-D-|H|\le\epsilon`$. For the other bound take $`i\in H`$ seeing $`v\in R`$. Choose $`u\in S`$ seeing $`v`$. Every neighbor of $`i`$ in $`H`$ with degree greater than $`y-p-d_i`$ misses $`v`$, and by definition it misses $`u`$ too. The mass missed by both ends of the top edge $`uv`$ is at most $`1-D-p+|Z|=\epsilon`$.

## Proof by signed counts

Take the first part $`A`$ to be $`H`$ plus exactly $`p-|H|`$ of $`Z`$. Split a vertex into identical copies if necessary. Let $`B`$ be the complement. Then $`S\subseteq A`$, $`R\subseteq B`$, and $`d\le p`$ on $`B`$. The constants $`u,g`$ of the [partition theorem](two-neighborhoods.md#two-deficit-distributions) are $`(D-l)/2,(p-l)/2`$, both positive. The neighbors in $`A`$ of any point of $`S`$ all lie in $`Z`$ and have mass at least $`z`$. This supplies the required mass at the largest clipped deficit in $`A`$ and the budget inequality (1) there under the assumption of mean greater than $`1/2`$.

Use the signs $`\phi`$ from [the edge count](two-neighborhoods.md#edge-counting-with-signs), with a separate threshold in each part. Signs on $`S`$ and $`R`$ are always $`-1`$. A negative sum of signs on an internal edge requires an exceptional edge, meaning endpoint sum greater than $`y-p`$ in $`A`$ or $`y-D`$ in $`B`$. No vertex of $`Z`$ is incident with such an edge.

For $`i\in B`$ write $`m_i`$ for the weight missing from $`i`$ into $`S`$. On an exceptional edge $`ih`$ in $`B`$ no member of $`S`$ sees both endpoints, so $`m_i+m_h\ge |S|`$. It follows that
```math
 (-\phi_i-\phi_h)_+
 \le \frac{m_i}{|S|}(1-\phi_i)+\frac{m_h}{|S|}(1-\phi_h).
```
Its endpoint $`i`$ belongs to $`U`$ and thus sees a member of $`S`$. All exceptional neighbors of $`i`$ lie in $`U\setminus Z`$ and miss that member. Their mass is at most $`1-|H|-D`$ since that member has all its neighbors outside $`H`$. Hence summing over exceptional edges, with half weight on loops, the total negative contribution is at most
```math
 \int_B m_i(1-\phi_i).
```
This is precisely the available slack on missing pairs between $`S`$ and $`B`$ when the sign sum on a missing cross pair is bounded above by its positive part.

For exceptional edges inside $`A`$, the same argument uses $`R`$ as witness set. Both endpoints must be in $`H\setminus S`$, since $`Z`$ is excluded and $`S`$ sees no point in $`H`$. The second degree bound suffices to pay the negative contribution out of slack on missing pairs between $`H\setminus S`$ and $`R`$.

The two payments do not overlap. Thus for every pair of thresholds the same inequality as in the partition theorem holds:
```math
 \int_A (D-d-z)\phi+\int_B (p-d)\phi
 \le\int_{A\times B}(\phi_i+\phi_j)_+ .
```
Here an internal edge of weight $`W_{ih}`$ is counted with that weight, and the negative terms just estimated are exactly the possible losses in this inequality. The [rest of the proof](two-neighborhoods.md#choosing-a-threshold), including the [scalar check](two-block-scalar.md), only uses this inequality and the budget and clipping facts above. It gives the contradiction.

## A restriction in the maximizing reduction

Use the [top-edge notation](top-edge.md). To distinguish it from the number $`p`$ above, denote the regularizing probability by $`\pi`$. The ordinary mass in the theorem is the original probability $`x`$. Write
```math
 \alpha=\nu(q=M),\quad C=\nu(Z),\quad v=T/\lambda,\quad
 z_\pi=\pi(Z)=C/T,\quad e=2r-1 .
```
We have $`z\gt0`$ since $`D+p-1=(\lambda e+F-1)/(1+\lambda)`$. Also $`l\lt p`$, and $`Z`$ consists just of the minimum vertex. Assume $`M\gt P`$ and write $`K=\{q=M\}`$. Then $`K`$ is independent. Set
```math
 X=x(Z),\quad \epsilon=X-z,\quad \epsilon_\pi=z_\pi-e .
```
If $`x(K)\gt2\epsilon`$, the following are necessary for a counterexample:
```math
 x(K)+vX\lt 1-D+\epsilon,\qquad
 \pi(K)+C/k\le 1-r+\epsilon_\pi . \tag{2}
```

Indeed every member of $`K`$ missed by $`j`$ also misses its maximum neighbor. Therefore $`x(S)\ge x(K)-\epsilon\gt\epsilon`$, and likewise $`\pi(S)\ge\pi(K)-\epsilon_\pi`$. Every vertex of value $`P`$ paired with a maximum on a tight triangle through $`Z`$ misses at most $`\epsilon`$ of $`K`$ by the same reasoning, so sees some point of $`S`$. These vertices belong to $`R`$. They have $`\nu`$-mass at least $`C`$ and price at most $`k=\lambda^2/T`$. Thus
```math
 \pi(R)\ge C/k,\qquad x(R)\ge\frac{(1+v)C}{1+\lambda}=vX\ge\epsilon .
```
If the first inequality of (2) failed, (1) would follow from $`x(H)\le1-D`$. If the second failed, the $`\pi`$-mass of $`S\cup R`$ would exceed $`1-r`$. Every point of $`H`$ misses $`S`$ and must see some point of $`R`$ by regularity. The last clause of the theorem applies.

In particular if also $`2C\gt\alpha+1/3-M`$, the [top-edge test](top-edge.md#consequences) gives $`\pi(K)\ge\alpha/k`$. Hence a counterexample in this range requires
```math
 \alpha+C\le k(1-r+\epsilon_\pi).
```
These are partial exclusions. No claim is made that the remaining parameter ranges are empty. No Lean verification or independent review.
