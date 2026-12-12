# The maximum class is independent

**Partial theorem for [Erdős problem 1033](https://www.erdosproblems.com/1033), 12 December 2026.** If there is a counterexample to the sharp bound with [optimized coefficient](optimization.md) $`y`$, carry out the [finite maximizing reduction](top-edge.md) including the minimum-vertex merger. Then **no two vertices of maximum degree are adjacent**. In particular every triangle of positive multiplier containing the minimum has three distinct degrees. This leaves the unequal endpoint case open. The proof uses an exact finite certificate, with no independent review or Lean verification.

## The equal endpoint case

Use the [top-edge notation](top-edge.md), with $`\pi`$ denoting the regularizing probability. Here $`W\pi=r\mathbf1`$, $`W\nu=q`$, and $`\nu`$ is the law of a random position in a sampled tight triangle. We have
```math
 t_i=\nu_i/\pi_i,\quad T=t_Z=\max t,\quad v=T/\lambda\ge1,\quad
 k=\lambda/v,\qquad x=(\lambda\pi+\nu)/(1+\lambda).
```
Write $`w_i=W_{iZ}`$. Thus $`w_i=1`$ for $`t_i\lt k`$ and $`w_i=0`$ for $`t_i\gt k`$. Put $`C=\nu_Z`$. For any two positions of a sampled triangle, seeing both from a vertex means positive entries at both. Replacing the third position shows that the vertex has $`q`$ at most that of the third position.

Assume that there is an edge in $`K=\{q=M\}`$. This is equivalent to $`M=P`$. Then all top edges are in $`K`$. Set
```math
 \delta=2M-1,\quad e=2r-1,\quad h=\lambda e,\quad \gamma=1-2y/3 .
```
By the [optimization bounds](optimization.md), $`0.024081\lt\gamma\lt0.024083`$. The mean under $`x`$ is greater than $`1/2`$, so $`h\gt\gamma`$. From $`L=3b-2M`$, $`b=y/3-\lambda(r-y/3)`$,
```math
 L=1/2-\delta-3(\gamma(1+\lambda)+h)/2. \tag{1}
```
The common neighbors of any top pair $`i,j`$ consist of $`Z`$ alone. Outside $`Z`$ the weighted amount missed by both, meaning the integral of $`1-W_{i\cdot}-W_{j\cdot}`$, is
```math
 \begin{array}{c|c}
 \text{measure}&\text{amount missed outside }Z
 \\ \hline
 \nu&C-\delta-D_i-D_j
 \\ \pi&(C-D_i-D_j)/T-e
 \\ T\pi-\nu&\delta-Te
 \end{array}
 \qquad D_i=C(1-w_i).
 \tag{2}
```
In particular $`\delta\ge Te=vh`$. Also the integral of $`M-q`$ against $`T\pi-\nu`$ is nonnegative, so $`T(M-r)\ge M-b`$. Hence
```math
 T(\delta-e)\ge\delta+\gamma(1+\lambda)+h,\qquad
 \delta\ge\gamma(1+2/\lambda).
 \tag{3}
```
Indeed substitute $`T\le\delta/e`$ into the first and then use $`h\ge\gamma`$ and $`e\ge\gamma/\lambda`$ in $`\delta^2\ge e(2\delta+\gamma(1+\lambda)+h)`$.

## Exposure to the maximum class

Let $`\alpha=\nu(K)`$. Call a maximum vertex active if it has a neighbor in $`K`$, and write $`\beta`$ for their $`\nu`$-mass. All are adjacent to $`Z`$, so all have $`t_i\le k`$. The sampled triangles containing two maxima are precisely those through $`Z`$. They have probability $`3C`$. Thus
```math
 2C\le\beta\le\alpha\le1/3+C .
```
Fix a top edge $`ij`$. A sampled triangle with no maximum has at least one position missed by both endpoints, by replacement. These triangles have probability $`1-3\alpha+3C`$. In addition every inactive maximum is missed by both. Using (2),
```math
 C-\delta-D_i-D_j\ge1/3-\alpha+C+(\alpha-\beta),
 \qquad D_i+D_j\le\beta-a,\quad a=1/3+\delta . \tag{4}
```
Consequently each active vertex has $`D_i\le\beta-a`$. The two maximum positions sampled with $`Z`$ give a submeasure of mass $`2C`$ on those vertices. On this submeasure the integral of $`D_i`$ is at most $`C(\beta-a)`$ by (4). Thus
```math
 L\ge\int_{\rm active}w_i\,d\nu(i)
 \ge \beta-\frac{(\beta-C)(\beta-a)}C
 \ge j+\frac{\delta}{3j},\qquad j=\beta-1/3 . \tag{5}
```
For the last step decrease $`C`$ to $`j\ge\delta\gt0`$. In particular
```math
 L\ge2\sqrt{\delta/3},\quad
 C\ge\beta-1/3\ge c=\frac{L-\sqrt{L^2-4\delta/3}}2,\quad
 C\le\frac{\beta(\beta-a)}{2\beta-a-L}.
 \tag{6}
```
Here $`L\lt1/3`$ by (1), (3) and $`0.036\lambda+0.048/\lambda\ge2\sqrt{0.036\cdot0.048}`$. Thus the last expression increases with $`\beta\ge a`$ and decreases with $`a`$.

If some maximum vertex misses $`Z`$, it is inactive and sees zero positions on every sampled triangle through $`Z`$. It sees at most two on each triangle containing one maximum and at most one on each with none. Thus
```math
 M\le1/3+\alpha-3C\le2/3-2C . \tag{7}
```

## Parameter ranges

We have $`1\lt\lambda\lt7`$, $`\delta\lt0.1`$ and $`v\lt4.2`$. Indeed $`\delta\le3L^2/4\lt1/12`$ and $`v\le\delta/h`$. For $`\lambda\ge7`$, (1) would give $`L\lt0.428-0.036\cdot7-0.024`$, contradicting (6).

In fact $`v\ge1.4`$. Otherwise, for $`\lambda\le2.2`$, use $`T\le1.4\lambda`$ in (3). This gives
```math
 \delta\ge\frac{0.024(\lambda+3.4)}{1.4\lambda-1}\gt0.064,\quad
 L\lt0.428-0.036\lambda-\frac{0.024(\lambda+3.4)}{1.4\lambda-1}\lt0.285 .
```
The last bound uses AM–GM on the terms in $`1.4\lambda-1`$ and its reciprocal. This contradicts $`\delta\le3L^2/4`$. For $`\lambda\ge2.2`$, the mass missed by $`Z`$ costs at least $`k`$ per unit, so
```math
 1\ge L+k(1-r)\ge 2\sqrt{\delta/3}+(\lambda-\delta)/2.8 .
```
The right side increases with $`\delta`$ in our range. It exceeds one for $`\lambda\ge2.4`$ using $`\delta\ge0.024`$, and on $`[2.2,2.4]`$ using $`\delta\ge0.044`$ from (3). This proves the claimed bound. In particular $`W_{ZZ}=0`$, since $`T\gt k`$. Now
```math
 L\le kr,\qquad
 1-L\ge k(1-r)+(1-1/v^2)C,\qquad
 2C\le L+k(1-r-C/T) . \tag{8}
```
For the second inequality count the missed vertex $`Z`$ itself at price $`T`$. For the last count the $`2C`$ paired maximum positions by how much $`Z`$ sees and misses. They have price at most $`k`$ and are distinct from $`Z`$.

## A bound from the two sides

Choose a sampled top pair $`ij`$ through $`Z`$ with $`C(w_i+w_j)\le L`$. Such a pair exists by averaging over the paired submeasure of mass $`2C`$. Put $`d_*=D_i+D_j`$. Then $`d_*\ge(2C-L)_+`$ and $`C\le L-\delta`$ by (2). Use the sets
```math
 S=N(j)\cap K,\quad U=\bigcup_{s\in S}N(s),\quad R=U\cap K,\quad
 H=V\setminus(U\cup\{Z\})
```
of the [two-sided count](both-parts.md). Write $`n_i=\sum_{a\in K}W_{ia}\nu_a`$. By (2) and the [maximum test](regularization.md#restrictions-on-the-largest-value),
```math
 n_i+n_j\ge\alpha-C+\delta+d_*,
 \qquad n_i,n_j\le\alpha-M+1/3 .
```
Since $`i\in S`$, both $`\nu(S)`$ and $`\nu(R)`$ are at least $`M-1/3+\delta-C+(2C-L)_+`$. Both sets consist of active vertices, so their $`x`$-masses are at least this much times $`(1+v)/(1+\lambda)`$.

These masses are each at least the error allowance
```math
 \epsilon=x_Z-(2\max(Wx)-1)=
 \frac{(1+1/v)C-\delta-h}{1+\lambda}.
```
Indeed the difference of the bounds is smallest at $`C=L/2`$ since $`v\ge1`$. It suffices that
```math
 v(1/3+3\delta)-(1+v)L+\frac{2v}{1+v}(\delta+h)\ge0 .
```
Decrease $`v`$ to $`1.4`$ using $`L\lt1/3`$. Substituting $`L\le0.428-0.036\lambda-\delta`$, $`h\ge0.024`$, $`\delta\ge0.024(1+2/\lambda)`$, gives a lower bound greater than $`-0.347+0.0864\lambda+0.372/\lambda\gt0`$.

The [two-sided count](both-parts.md#degree-class-criterion) now forces a vertex of $`H`$ missing $`R`$, hence missing $`S\cup R`$. The mass it misses under $`\pi`$ is $`1-r`$, and under $`T\pi-\nu`$ is at most $`T(1-r)+M-1`$. Each vertex of $`K\setminus(S\cup R)`$ is missed by both $`i,j`$. Adding (2) gives
```math
 \pi(K)\le1-r-e+\frac{\min(C,L-C)}{T},\qquad
 T\pi(K)-\alpha\le T(1-r)+M-1+\delta-Te=:\Phi . \tag{9}
```
In particular
```math
 \beta\le\min\left\{k\pi(K),\frac{\Phi}{v^2-1}\right\} . \tag{10}
```
Indeed on active vertices $`T\pi_i-\nu_i\ge(v^2-1)\nu_i`$.

## A finite set of necessary linear inequalities

Sample a root with law $`\pi`$ independently of the tight triangle. At the root use an auxiliary price $`G`$ with conditional mean $`t_i`$. Choose between $`0,k`$ for $`t_i\le k`$ and between $`k,T`$ otherwise, by linear interpolation. Thus
```math
 \Pr(G=0)=\sum_{t_i\lt k}(1-t_i/k)\pi_i=r-L/k .
```
Mark each of the three positions independently with probability the corresponding entry from the root. Do this independently of the auxiliary price given the root and triangle. The following restrictions hold.

* A root at $`Z`$ has price $`T`$. A position at $`Z`$ is marked for price zero and is unmarked for price $`T`$.
* A maximum root with price $`T`$ cannot mark a maximum position by activity, and is impossible altogether when $`2C\gt2/3-M`$ by (7).
* Label every vertex by $`s=(M-q)/(M-L)\in[0,1]`$. The three position labels sum to one. Whenever two positions are marked the omitted label is at most the root label.

Use the bins $`\{1\},(0,1),\{0\}`$, or split the middle at $`1/2`$ into two open intervals and the singleton. Sort positions by bin and within the same bin by mark. Let $`V_i`$ indicate root bin $`i`$, $`U_i`$ the fraction of positions in that bin, and $`w'_i`$ the number of marked positions in it divided by three. Write $`F'`$ for the total number marked. Use subscripts $`Z,K`$ for the two extreme bins. Let $`E`$ indicate any fixed triple of bins, and $`n,o,B`$ count positions, marked positions and the sum of labels in a specified bin of this triple, zero off $`E`$. Write $`s`$ for the root label below and $`Q(s)=M(1-s)+Ls`$.

The following rows have expectation zero.

1. For each root bin and each of the three price **choices**, the product of their indicators with $`F'-3Q(s)`$. This uses the position law $`\nu`$.
2. $`o-rn`$ and $`Go-M(n-B)-LB`$ for each triple and bin. Conditional on the triangle, an unweighted mark has mean $`r`$ and a price-weighted mark has mean the position's $`q`$.
3. For every triple, multiply $`E`$ by each of
   $`G-1`$, $`\mathbf1_{\{G=0\}}-(r-L/k)`$, $`G(s-1/3)`$ and $`Q(s)-r`$. The price-weighted root law is $`\nu`$ and its mean label is $`1/3`$.
4. $`U_i-GV_i`$, $`G(V_i w'_j-V_j w'_i)`$ and $`G(V_i U_j-V_j U_i)`$. The last two identities follow from symmetry of $`W`$ and independence, respectively.

Here are the additional inequalities used by the checker, all understood **in expectation**. Write $`a_0,a_1`$ for lower and upper bounds on $`\alpha`$ from $`1/3+c\le\beta\le\alpha\le1/3+C`$, and $`c_0,c_1`$ for bounds on $`C`$.

* Multiply $`a_0\le U_K\le a_1`$, $`c_0\le U_Z\le c_1`$ by $`V_i`$ or $`GV_i`$. Multiply $`a_0\le GV_K\le a_1`$, $`c_0\le GV_Z\le c_1`$ and $`c_0/T\le V_Z\le c_1/T`$ by $`E`$. These use independence.
* Use $`V_K(w'_K-U_K+M-1/3)\le0`$ by the maximum test. Also
  $`GV_K\mathbf1_{\{G=T\}}\le U_K-a_0`$
  since this price on a maximum can contribute at most $`\alpha-\beta`$. Likewise multiply
  $`GV_K\mathbf1_{\{G\ne T\}}\ge a_0`$ by $`E`$.
* Use $`V_K-V_Z\le1-r-e`$ and $`(T-G)V_K\le\Phi`$ by (9). Multiply $`a_0/k\le V_K\le1-r-e+c_1/T`$ by $`E`$ by (9) and (10).

## Certificate and replay

Run [the checker](check_equal.py) with Python 3.10+ and NumPy installed via `python3 check_equal.py`. It reads [the certificate](equal.tree). The search for multipliers is unnecessary for replay.

The root box has coordinates $`(\lambda,v,\delta,h)`$ with ranges
```math
 [1,7],\quad [1.4,4.2],\quad [0.024081,0.1],\quad [0.024081,0.072] .
```
Here $`h\le\delta/v`$. Bounds use integer units of $`10^{-9}`$. At each node `contract` performs six passes of outward rounding. It uses (1), (3), (6), (8)–(10), $`vh\le\delta`$, $`C\le L-\delta`$ and the definitions of $`T,k,e,r,M`$. In particular it can use the lower bound $`1/3+c`$ and the upper bound (10) on $`\beta`$ to tighten the interval for $`C`$. If the box is thereby empty, no line is read. An integer line splits the indicated coordinate, numbered from zero, at its rounded midpoint after contraction. Both children include the split point. Other lines give the bin choice (0 fine, 1 coarse) and alternating zero-based row indices and nonnegative multipliers. The traversal is depth first, lower child first.

The checker weakens every linear constraint to a row of expectation at most zero. It takes both signs of an equality. Positive and negative parameter coefficients use the corresponding lower and upper bounds. For example, in the first pair of rows $`F'-3Q(s)`$ uses the upper bound on $`Q(s)`$, and the reverse uses its lower bound. For fixed price choice the auxiliary price lies in an interval. The checker uses both endpoints, holding the categorical restrictions fixed. This is sufficient by affinity in that price. Price choices within a column need not satisfy any further common parameter relation, which only weakens the test.

For fixed bins, marks and price endpoint, the rows are affine in all four labels. Intersect their closed bin intervals with the sum equation and all the replacement inequalities. At a vertex of this polytope, the tight restrictions apart from the sum just pin coordinates at endpoints and identify some positions with the root. At most one unpinned group can remain, and if present it contains between one and three position coordinates. Its value is determined by the sum. Thus every vertex lies on the grid of twelfths. The checker enumerates those vertices. It omits an open-bin pattern if any required strict inequality fails on every vertex. Otherwise averaging all vertices makes the required inequalities strict. This accounts for endpoint ties without treating a genuinely intermediate vertex as a maximum.

Row coefficients are integer lower bounds after scaling by $`12\cdot10^9`$. Products with interval endpoints are rounded using Python integers. The arrays used to build the rows have counts at most three, label sums at most 36, and parameter numerators bounded by $`32\cdot10^9`$. All intermediate array entries have magnitude below $`10^{14}`$. The final dot products have a separate bound checked before multiplication. In every leaf with multipliers the weighted sum is **strictly positive in every column**. This contradicts its nonpositive expectation for any probability distribution.

The replay checks the tree to exhaustion, with 121 fine leaves, 42 coarse leaves and 15 scalar exclusions. The result excludes the equal endpoint case in the finite reduction. No claim about covering by the remaining top edges follows.
