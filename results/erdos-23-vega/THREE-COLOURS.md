# A sharp cut in every three-colourable triangle-free graph

**Theorem.** Let $G$ be a finite simple triangle-free graph admitting a proper colouring with at most three colours. Give the vertices nonnegative masses $w_x$ with sum $M$. Some bipartition misses edges of total weight at most $`M^2/25`$, each edge $xy$ having weight $w_xw_y$. In particular one can make any such $N$-vertex graph bipartite by removing at most $`\lfloor N^2/25\rfloor`$ edges.

This proves the three-colourable case of [Erdős Problem 23](https://www.erdosproblems.com/23). No class-size, degree or density conditions enter the statement. For sharpness take an equally weighted five-cycle. Any cut misses at least one edge and alternating around a path of four edges misses just one. For ordinary graphs the same ratio occurs on balanced blow-ups. The unrestricted problem remains open.

The proof uses a published density bound and a finite certificate. The key extra information in the colouring is that a vertex has just two possible neighbour colours. Switching vertices between sides of a cut then controls the second and fourth moments of the difference in the two degrees. Six independent samples suffice to combine those estimates with cuts determined by four roots and conditional squares.

- [Switching inequalities and proof](THREE-COLOUR-IMBALANCE-MOMENTS.md)
- [Integer certificate](three_colours.json) and [standalone checker](check_three_colours.py)
- [Sources, checks and scope](THREE-COLOUR-AUDIT.md)

## Constraints at a smallest counterexample

Drop zero masses and normalize to $M=1$, the zero-total case being immediate. Put $B=1/25$. Write $W(x,y)$ for the adjacency indicator with $W(x,x)=0$, $d(x)$ for weighted degree and $p$ for twice the edge mass. The cost of a cut counts unordered edges with both ends on the same side. Write $\beta$ for minimum cost.

Suppose $\beta>B$. Among all such examples take one of smallest order. Keeping that graph and a proper colouring fixed, maximize $\beta$ over the closed simplex of weights. This maximum exists by continuity of the minimum of finitely many quadratic functions. All coordinates are positive by minimality.

There is a probability law on optimal cuts for which the expected monochromatic degree at each vertex is $2\beta$. Indeed the gradient of each cut cost is its vector of monochromatic degrees. Project the gradients of the active cuts onto the subspace of vectors with coordinate sum zero. Their convex hull contains zero. Otherwise strict separation gives a feasible direction increasing all active costs to first order, and the finitely many inactive costs start strictly higher. The resulting increase of $\beta$ contradicts maximality. The convex combination with zero projection gives a constant vector. Taking its scalar product with the mass vector gives $2\beta$, since every missed edge is counted twice.

Flipping a single vertex in an optimal cut shows its monochromatic degree is at most half its degree. Also, in an independent set the sum of mass times monochromatic degree counts each missed edge at most once. Averaging both facts gives
```math
 d(x)\ge 4\beta>4B,\qquad
 2\beta\,w(I)\le\beta\quad\text{for every independent set } I.
```
In particular every colour class has mass at most $1/2$, and so does every neighbourhood by triangle-freeness. Write $e_{ij}$ for unordered edge mass joining the classes $i,j$. Putting those two classes together opposite the third gives $e_{ij}\ge\beta$ for each pair.

Finally $p\le8/25$. In fact [Balogh, Clemen and Lidický, Theorem 2(b)](https://arxiv.org/pdf/2103.14179#page=2) give the desired bound for all sufficiently large triangle-free graphs with at least $`0.3197\binom{n}{2}`$ edges. If $p\ge8/25$, approximate the weights by positive rationals preserving $p>0.3197$ and $\beta>B$. Replace each vertex by an independent class of proportional size, making the indicated pairs complete. Arbitrarily large such blow-ups exist. Their edge counts are $pn^2/2$ for the rational weights. Their normalized minimum costs are exactly the weighted minimum. Cuts constant on classes give one direction. For the other, given any cut of the blow-up, choose one representative from each class independently and uniformly. The expected cost on the weighted graph is the cut cost divided by $n^2$. This contradicts the cited theorem.

## What is averaged

Draw six vertices independently with replacement, numbered 0 through 5, and independently apply one uniform permutation to the three colour names. Write $c_i$ for the resulting colours in $`\{0,1,2\}`$ and $W_{ij}$ for sampled adjacencies. The distribution is invariant under all permutations of the positions and of the colour names. A repeated vertex causes no loop or improper edge. In proving expectation inequalities below we can first fix the permutation of the colours.

The certificate defines a score on the labelled coloured graph on these positions. Each of the next three groups of summands has nonnegative expectation under the counterexample assumptions. The checker will find a strictly negative mean on every orbit, a contradiction.

### Switching moments

Use $H,J,V,Q,D$ as in the [switching proof](THREE-COLOUR-IMBALANCE-MOMENTS.md), with $h_{ij}=e_{ij}-B$ and $a_i$ the mass of class $A_i$. Define the following sample variables, where brackets denote indicators.
```math
\begin{aligned}
 P &= W_{01},\qquad R=[c_0=c_2][c_1=c_3],\qquad L=P W_{23} R,
 \\ T &= P W_{02}(2[c_1=c_2]-1),
 \\ U &= T W_{03} W_{04}(2[c_3=c_4]-1),
 \\ \widehat H &= P/2-3B,\qquad
 \widehat J = L/2-BP+3B^2.
\end{aligned}
```
The two orientations of each link give $`\mathbb E L=2\sum_{i\lt j}e_{ij}^2`$ and $`\mathbb E(PR)=2\sum_{i\lt j}a_i a_j e_{ij}`$. Thus the hatted variables have means $H,J$. Conditional on vertex 0, each pair of neighbours in the formula for $U$ contributes the square of the difference of the two neighbour-colour masses, with non-neighbours contributing zero. Hence $T,U$ have means $V,Q$ and $`\mathbb E(T[c_0=c_3])=\sum_i a_i\int_{A_i}D^2`$.

The field `second` multiplies
```math
 W_{45}\left(\frac{PR-B[c_0\ne c_1]}{2}
         +2\widehat J-T[c_0=c_3]\right).
```
The mean of the parenthesis is the slack in (1) of the switching proof. The extra factor is independent and nonnegative. For each `fourth` entry $[i,k,m]$, set $v=i/10$, $s=k/50$, $\lambda=v^3$ and $`t=2s(1+v+v^2)/(3(1+v))`$. Add
```math
 m\left((1+\lambda)\widehat H+
 \frac{2(1-\lambda)}{t^2}\widehat J
 -\frac{3T}{2s}+\frac{U}{2s^3}\right).
```
This uses (2) of the switching proof. Only $v=1/2$ and $s=18/50,19/50$ occur.

### Cuts from four roots

Fix the first four draws. An entry in `cuts` applies only if their ordered graph and colours have its specified code. It assigns a sign $f(x)$ in $`\{-1,0,1\}`$ using only the colour of $x$ and its adjacencies to the four roots. Put $f_i=f(x_i)$. Add the entry's nonnegative weight times
```math
 [ (f_4,f_5)\ne(0,0) ]\big(W_{45}(1+f_4 f_5)-4B\big).
```
To see why, leave the zero set of mass $z$ unassigned. If $z=1$ the expression vanishes. Otherwise by minimality there is a cut on this smaller induced subgraph costing at most $Bz^2$ in the original weights, also true for the empty set. Orient it by a fair coin relative to the two prescribed sides. Every edge with exactly one unassigned end is missed with probability one half. Thus
```math
 \beta\le Bz^2+\frac14\mathbb E\left[
 [(f_4,f_5)\ne(0,0)] W_{45}(1+f_4f_5)
 \,\middle|\, x_0,\ldots,x_3\right].
```
The indicator has conditional mean $1-z^2$. This proves nonnegativity of the conditional score. There are 26 ordinary cut rules and one using the residual set.

### Conditional squares

Fix the first $r$ roots. A row of a `squares` block specifies an integer function of the colours and induced graph of those roots extended by $k$ further draws. Use it on the next $k$ positions and again on the following $k$ positions. Multiply the values and restrict to the specified ordered root code. Conditional on the actual roots the extensions are independent and identically distributed. The product has conditional mean equal to a square. Sum over all rows. The checker evaluates this sum as a dot product of the corresponding columns.

Multiply by the factor in the table. Each uses only the roots and spare draws, so its conditional mean multiplies the squared mean. Nonnegativity follows from the constraints above.

| Tag | Root count $r$ | Extension size $k$ | Factor |
| --- | --- | --- | --- |
| `1` | 0, 2, 4 | $(6-r)/2$ | $1$ |
| `density` | 0, 2 | $(4-r)/2$ | $8/25-W_{45}$ |
| `pair` followed by $i$ | 0 | 2 | $`W_{45}[c_4\ne i][c_5\ne i]-2B`$ |
| `class` | 1 | 2 | $`1/2-[c_5=0]`$ |
| `max` | 1 | 2 | $1/2-W_{05}$ |
| `min` | 1 | 2 | $W_{05}-4B$ |

In the pair row the mean is twice the excess $h_{jk}$ on the two other colours. Fixing the names of the colours before conditioning is important because the two extensions use the same names.

## Encoding and finite check

Use the [data](three_colours.json) as follows.

1. The first $r$ vertices have graph mask $g$ with bit $`j(j-1)/2+i`$ for each edge $i\lt j$. The root code is $`3^r g+\sum_{i=0}^{r-1}3^i c_i`$.
2. For an ordered extension, start at zero. Append binary adjacency digits first from each root in turn to all free positions in order, then for pairs of free positions in lexicographic order of their indices in this extension. Finally append the free colours in order as base-three digits. Appending a digit multiplies by the base and adds the digit. Minimize over all orders of the free positions. This is the flag code.
3. A cut entry lists the four-root code, the flag codes receiving $+1$, those receiving zero, and the weight. Other flags receive $-1$. A square block lists the tag, $r$, root code, ordered flag codes and the integer rows on these columns. The checker requires a column for every flag encountered in an applicable block.
4. Use every length-six colour string sorted into consecutive classes with nonincreasing sizes, allowing empty classes, one per possible size triple. For each string enumerate every edge subset between unlike colours, discarding triangles. For each unvisited mask generate all images under vertex and colour permutations, keeping distinct labelled images and marking every mask reached with that starting string. This exhausts the orbits exactly once because the sorted sizes determine the starting string. Every distinct image in an orbit has the same probability by invariance.

Run `python3 check_three_colours.py` in this directory using the standard library. The checker uses a common integer denominator, evaluates all summands on each labelled image, and averages with exact fractions. It checks 30 blocks with 79 rows in total, and prints

```text
orbits 307 labelled states 622995
largest average -16135989855478977257/16204387500
```

Every orbit therefore has negative mean. Any distribution invariant under both permutation groups is a mixture of uniform orbit distributions. This contradicts the nonnegative expected score proved above and proves the theorem.

## Equality in the middle range

For a graph in the theorem with positive total mass and normalized ordered density $p\le8/25$, the bound is strict. Indeed, if $\beta=B$ after normalization, the theorem just proved makes these weights global maximizers on their positive support. The first-order argument yields the same constraints with $d(x)\ge4B$, which is sufficient. The theorem also bounds every residual cost by $Bz^2$, so the cut argument needs no minimality now. All terms still have nonnegative expectation, contradicting the same strict orbit bound.
