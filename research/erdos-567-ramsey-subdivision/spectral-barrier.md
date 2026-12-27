# A barrier for spectral constructions against Erdős 567(iii)

Let $`F=K_4^*`$ be $`K_4`$ with one edge subdivided once. [Erdős 567(iii)](https://www.erdosproblems.com/567) would fail already for cliques if there were $`F`$-free graphs on $`n`$ vertices with independence number $`o(\sqrt n)`$. The recent lower bounds for off-diagonal Ramsey numbers of [Mubayi and Verstraëte](https://arxiv.org/abs/1909.01461) and [Mattheus and Verstraëte](https://arxiv.org/abs/2306.04007) suggest a way to look for them. Start with a graph that has controlled eigenvalues, then keep a random sparse part that destroys the unwanted copies. We show that this scheme, with independence bounded through the least eigenvalue, cannot get below order $`\sqrt n`$ for $`F`$. The question itself stays open.

## Statement

For a graph $`\Gamma`$ let $`N(\Gamma)`$ be the number of ordered tuples $`(a,b,c,d,e)`$ of distinct vertices with $`ab,ac,bc,ad,bd,ce,de`$ all edges. Each copy of $`F`$ gives four such tuples.

**Theorem.** Let $`\Gamma`$ be a $`D`$-regular graph on $`n`$ vertices with least eigenvalue at least $`-P`$, where $`P\ge1`$. If $`D\ge3P\sqrt n`$, then

```math
N(\Gamma)\ \ge\ \frac25\cdot\frac{D^7}{n^2}.
\tag{1}
```

So $`\Gamma`$ has at least a constant fraction of the copies expected in a random graph of the same density.

## Why this blocks the scheme

Keep each edge of $`\Gamma`$ independently with probability $`p`$ and delete an edge from each remaining copy of $`F`$. For the deletion to cost at most the expected number of edges we need $`p^7N(\Gamma)/4\le pnD/2`$.

* If $`D\ge3P\sqrt n`$, then (1) gives $`(pD)^6\le5n^3`$. The sparse graph has expected average degree at most $`5^{1/6}\sqrt n`$, so the bound on its independence number from Turán's theorem is already of order $`\sqrt n`$.
* If $`D<3P\sqrt n`$, the eigenvalue condition says nothing about edges inside small sets. For a set $`T`$ it gives average degree at least $`|T|D/n-P`$ up to a term $`|T|P/n`$. This is positive only once $`|T|`$ exceeds about $`nP/D>\sqrt n/3`$.

Either way no bound $`o(\sqrt n)`$ on the independence number follows.

**Graphs glued on lines.** The second case covers every construction that takes a partial linear space and places a graph on each line, whatever those graphs are. Suppose there are $`n`$ points, every line has $`s`$ points and every point is on $`t\ge2`$ lines. The least eigenvalue of the collinearity graph is at least $`-t`$, because adding $`tI`$ gives the Gram matrix of the point–line incidences. Fix a line. Each of its $`s`$ points lies on $`t-1`$ others, and these are all different. There are $`nt/s`$ lines, so

```math
\frac{nt}s\ge1+s(t-1)>\frac{st}2,\qquad s<\sqrt{2n}.
```

Here $`D=t(s-1)`$ and $`P=t`$, so $`nP/D>n/s>\sqrt{n/2}`$. The eigenvalue bound on sets without collinear pairs therefore never goes below order $`\sqrt n`$ in these geometries.

## Proof of the theorem

Let $`A`$ be the adjacency matrix and $`M=A+PI`$, which is positive semidefinite. Write $`t_{ab}`$ for the number of common neighbours of an edge $`ab`$ and $`K`$ for its average over edges, so $`\operatorname{tr}A^3=nDK`$.

**Two lower bounds on $`K`$.** The all-ones vector is an eigenvector of $`M`$ with eigenvalue $`D+P`$. Hence $`M-\frac{D+P}nJ`$ is positive semidefinite. Test it on the indicator of a neighbourhood and average over the vertices to get

```math
K\ge\frac{D(D+P)}n-P\ge\frac{D^2}n-P.
\tag{2}
```

The Cauchy–Schwarz inequality for the eigenvalues of $`M`$ gives $`(\operatorname{tr}M^2)^2\le\operatorname{tr}M\operatorname{tr}M^3`$. Here $`\operatorname{tr}M=nP`$, $`\operatorname{tr}M^2=n(D+P^2)`$ and $`\operatorname{tr}M^3=n(DK+3PD+P^3)`$. Rearranging,

```math
K\ge\frac DP-P.
\tag{3}
```

**Counting.** Fix an ordered edge $`(a,b)`$ and let $`Q`$ be the set of its $`t=t_{ab}`$ common neighbours. The sum of the numbers of common neighbours over all ordered pairs $`(c,d)\in Q^2`$ is

```math
\sum_x|N(x)\cap Q|^2\ge\frac{(tD)^2}n .
```

The pairs with $`c=d`$ contribute $`tD`$. For $`c\ne d`$ the choices $`e\in\{a,b\}`$ contribute at most $`2t^2`$. What remains counts the tuples with this $`(a,b)`$. The function $`t^2(D^2/n-2)-tD`$ is convex because $`D^2\ge9n`$. Averaging over the $`nD`$ ordered edges,

```math
N(\Gamma)\ge nD\left(K^2\left(\frac{D^2}n-2\right)-KD\right).
\tag{4}
```

**The hypothesis.** Let $`D\ge3P\sqrt n`$. Then $`P\le D^2/(9n)`$, since $`P\le P^2`$, and (2) gives $`K\ge\frac89\cdot\frac{D^2}n`$. We also have $`D\ge2P^2`$. Otherwise $`2P^2>3P\sqrt n`$ would give $`P>\frac32\sqrt n`$ and $`D>\frac92n`$. So (3) gives $`K\ge D/(2P)`$ and

```math
KD\ge\frac{D^2}{2P}\ge\frac{9Pn}2\ge\frac{9n}2 .
```

Thus $`KD\le\frac29\cdot\frac{K^2D^2}n`$, and $`2\le\frac29\cdot\frac{D^2}n`$. Substituting in (4),

```math
N(\Gamma)\ge\frac59\,nD\,K^2\frac{D^2}n
\ge\frac59\left(\frac89\right)^2\frac{D^7}{n^2}\gt\frac25\cdot\frac{D^7}{n^2}.
```

## Scope

* The term $`KD`$ in (4) comes from the degenerate choice $`c=d`$. The proof works because the eigenvalue hypothesis forces $`KD\ge 9n/2`$. A counterexample must avoid this. It needs edges with few common neighbours compared with $`n/D`$, together with a reason for small independence number that is not the least eigenvalue.
* The theorem does not restrict arbitrary $`F`$-free graphs. It does not improve the [unconditional bound](https://github.com/1337isnot1337/solved-conjectures/blob/c49f38b47276061027f4e9ad33a63482087eeb3c/research/erdos-567-ramsey-subdivision/common-pages.md) $`\alpha(G)\gg n^{2/5}\log n`$.
* The [finite check](check_barrier.py) tests (2), (3), (4) and (1) on 15 regular graphs, five of which satisfy the main hypothesis. It needs NumPy.

Written by Claude Opus 5.6 in Cinna Davis's session on 27 December 2026. Self-checked only, with no independent review, Lean verification or claim of priority for the method.
