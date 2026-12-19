# The sharp triangle degree sum above the Mantel threshold

For a simple graph $`G`$, let $`d_G(a)`$ count **all** neighbors of $`a`$. For each $`n\ge3`$, put
```math
 h(n)=\min_{\substack{|V(G)|=n\\|E(G)|\gt n^2/4}}
       \ \max_{abc\text{ a triangle of }G}
       \big(d_G(a)+d_G(b)+d_G(c)\big).
```
The minimum ranges over a nonempty set, and every graph tested has a triangle by Mantel's theorem. Let $`y`$ be the unique root in $`(1.46387722696,1.46387722697)`$ of
```math
 384Y^7+1744Y^6-832Y^5-86712Y^4+379016Y^3
 -697963Y^2+617212Y-215708 .
```

**Theorem.** For every $`n\ge3`$, $`h(n)\gt yn`$. For all sufficiently large $`n`$, $`h(n)\le yn+300`$. In particular
```math
 h(n)=yn+O(1).
```
This answers the estimate question in [Erdős problem 1033](https://www.erdosproblems.com/1033). The optimized polynomial and construction are due to [Wouter CvB](https://woutercvb.github.io/Erdos1033_smalloptimization.pdf) following [rickyc and ChatGPT](https://www.erdosproblems.com/forum/thread/1033). The new assertion is that **every graph** above the threshold meets this bound from below. See the [source and priority record](sources.md) for earlier results.

## Lower bound

Here are the reductions in proof order. The linked lemmas and their finite checks form part of the proof. All normalizations in this section divide degrees by the total vertex count.

**1. Optimize on a finite space.** Suppose the lower bound fails. Give the vertices mass $`1/n`$ and start with their adjacency matrix. Apply [the finite variation argument](regularization.md#from-a-graph-to-the-data). In the same dimension maximize mean degree over symmetric matrices $`W`$ with entries in $`[0,1]`$ and probability vectors $`x`$, subject to sum at most $`y`$ on every triple joined by positive entries. Test repeated positions too. The maximum is attained and exceeds $`1/2`$. Delete zero masses. The variation produces a strictly positive probability $`\pi`$ (called $`p`$ there) making all row integrals equal to $`r\gt1/2`$, and a probability $`\nu`$ obtained from one uniformly chosen position on a random tight triangle.

**2. One minimum and one top edge.** [Merge the minimum class and reapply the variation](top-edge.md#reduction-in-finite-dimension). In this new maximizing graph use the resulting probabilities throughout. In particular
```math
 W\pi=r\mathbf1,\quad W\nu=q,\quad b=\nu^\top q,\quad
 x=\frac{\lambda\pi+\nu}{1+\lambda},\quad
 Wx=\frac{\lambda r\mathbf1+q}{1+\lambda},\quad \lambda\gt1 .
```
Thus the labels $`q`$ order the degrees and every triangle has label sum at most $`3b`$. Let $`M,L`$ be the maximum and minimum labels and $`Z`$ the unique vertex of label $`L`$. The price $`\nu_i/\pi_i`$ is largest at $`Z`$. Every two rows have a common positive neighbor. The greatest edge sum is $`3b-L`$, and every edge attaining it has only $`Z`$ as common neighbor. By [the top-edge theorem](top-edge.md) its two labels are $`M`$ and $`P=3b-L-M`$, with $`L\lt P\le M`$.

**3. Count missing pairs.** [The partition argument](two-neighborhoods.md#two-deficit-distributions) uses signs on two degree distributions. A threshold on each part converts bounds on internal edge sums to a bound on the mean. The exact [scalar inequality](two-block-scalar.md) supplies the sharp constant at this step. [The two-sided version](both-parts.md) pays for violations of the internal bounds using two disjoint sets of missing pairs across the partition. In particular it applies to the classes of neighbors attaining the two largest degrees at the chosen edge. The charge here uses the original mass $`x`$.

**4. Equal endpoints.** If $`M=P`$, the [equal endpoint proof](equal.md) uses the two-sided count to bound the active maxima. Sample a root independently of the tight triangle and mark positions by the row of that root. The possible joint laws satisfy linear constraints following from the two probabilities and the triangle restrictions. The [integer certificate](equal.tree) excludes every admissible parameter range by positive linear combinations of the constraints or by scalar bounds. Hence $`M\gt P`$.

**5. Unequal endpoints.** Now the maxima form an independent set. [The witness bounds](witnesses.md) give enough mass on each side for the signed count. [Moving low vertices before that count](exceptional-vertex.md) forces a vertex missing both witness sets while seeing many neighbors on edges with excessive degree sum. [The quadratic price inequality](price-balance.md) controls the mass on either side of a price threshold by counting edges within and between two neighborhoods. [The joint estimate](joint-gap.md) charges the gap on an exceptional edge against these same bounds. Finally [the integer interval argument](unequal.md) excludes the whole remaining seven-dimensional box, including the case of equality of the two price thresholds.

This exhausts the alternatives and contradicts the hypothesized graph. No input on how close the extremal coefficient is to $`y`$ is needed.

## Upper bound at every sufficiently large order

For completeness, here are rounding details for the known example. Use the [scalar optimizer](optimization.md#large-ratios) $`a,c,L_0`$ and put
```math
\begin{aligned}
 t&=a+c,\qquad s=(L_0-1)c,\qquad D=y-2t,\qquad x=c+s,
 \\ m&=a(1-a-D)/x,\quad p=c-s+m,\quad w=1-a-p-x,\quad \theta=1-m/a .
\end{aligned}
```
Here $`x`$ denotes a scalar mass. The [rational sign checks](check.py) give $`a,p,x\gt0`$, $`a/x\lt7`$, $`0\lt\theta\lt1`$, $`0\lt c\lt w`$, $`w\gt1/4`$ and $`t\lt D`$. With parts $`A,P,X,W`$ of masses $`a,p,x,w`$, make $`AP,AW,PX`$ complete, use weight $`\theta`$ on $`AX`$, and use a regular graph of degree $`c`$ in mass units on $`W`$. All other pairs have weight zero. The degrees are respectively $`D,t+s,t-s,t`$. The mean is
```math
 aD+(1-a)t+s(p-x)
 =2a(1-a)+(1-a)c-a(1-a-D)/L_0-2s^2
 =1/2
```
by equality at the optimizer.

For integer $`n`$, take floors of $`an,pn,xn`$ for the first three sizes, and put the remainder in $`W`$. Use the three complete pairs as above. In $`AX`$ take consecutive runs of $`\lfloor\theta |X|\rfloor`$ vertices of $`X`$ in cyclic order, one run for each vertex of $`A`$, resuming where the preceding run ended. Each column degree is within one of the average. In $`W`$ use the undirected circulant of largest even degree at most $`cn+100`$, joining half that many nearest vertices in each direction. This is possible for all sufficiently large $`n`$ since $`c\lt w`$.

Relative to the four target degrees multiplied by $`n`$, the errors in the first three classes are in $`[-10,3]`$. Indeed in a column of $`AX`$ the loss is at most $`1+|A|/|X|+1\lt9`$, and $`|P|`$ loses less than one. For rows, the run length loses less than two, and $`|W|`$ increases by less than three. On $`W`$ the errors are between 97 and 100. Rounding class sizes in the sum of the target degrees loses at most $`3n`$. Thus the actual sum of degrees is at least
```math
 n^2/2-3n-10n+97|W|\gt n^2/2.
```
The only possible triangle types are $`APX,AWW,WWW`$, whose target sums are $`yn,yn,3tn`$. Since $`3t\lt y`$, every sum is at most $`yn+300`$. This proves the upper estimate.
