# Uniform polynomial estimates on sparse inputs

This supplies the matrix sequence used in the [lower bound](lower.md). All vectors and matrices in this argument are real. Vector norms without a subscript are Euclidean. Matrix norms without a subscript are operator norms. All constants may depend on the fixed exponents and polynomial degrees.

## 1. The variance graph

Fix $`m\ge2`$, $`\rho=1/m`$, $`d=n^\rho`$. We can choose a simple graph with adjacency matrix $G$ and $`P=G/d`$ satisfying all of the following. Here $J$ is the all-ones matrix.

```math
\begin{aligned}
\deg(i)&=d+O(\sqrt{d\log n}) &&\text{uniformly in }i,
\\ \|P-J/n\|&=O(\sqrt{\log n/d}),
\\ \sum_{i\in S,j\in T}P_{ij}
&\le C\left(\frac{|S||T|}{n}+\frac{\log n}{d}(|S|+|T|)\right)
&&\text{for all }S,T.
\end{aligned}
```

Indeed take independent edges of probability $`d/n`$. The first bound follows by scalar concentration and a union bound. For the second, the centered adjacency matrix is a sum of independent centered symmetric matrices of norm at most one, with sum of expected squares at most $`dI`$. The [matrix Bernstein inequality, Theorem 6.1.1](https://arxiv.org/abs/1501.01571) gives the estimate with high probability, since $`d/\log n\to\infty`$. The omitted diagonal contributes $`1/n`$ after division. For the third bound, at fixed sizes $s,t$ the count before division is at most twice a binomial count with at most $st$ trials and probability $`d/n`$. The expectation of the exponential of that binomial count is at most $`\exp((e-1)std/n)`$. Markov's inequality with a sufficiently large $C$ makes the failure probability at most $`n^{-3(s+t)}`$ for nonempty sets. Sum over at most $`n^{s+t}`$ choices at each size.

Fix the graph. Independently on each unordered edge put a standard normal variable divided by $`\sqrt d`$, symmetrically in both positions of a matrix $W$. All other entries are zero. Regard $W$ as a function of the independent standard normal vector $g$.

For all large $n$, $`\mathbb E\|W\|`$ is bounded by an absolute constant by [Bandeira and van Handel, Theorem 1.1](https://arxiv.org/abs/1408.6185). The maximum row variance sum tends to one and the largest entry standard deviation is $`1/\sqrt d`$. The matrix map in Frobenius norm is $`\sqrt{2/d}`$-Lipschitz. In particular for a sufficiently large fixed $`K\ge3`$,

```math
\Pr(\|W\|> K)\le e^{-cd},\qquad
\sup_n\mathbb E\|W\|^p\lt\infty\quad\text{for each fixed }p>0.
```

Here and below we use the standard [Gaussian concentration inequality](https://tropp.caltech.edu/notes/Tro21-Probability-High-LN-corr.pdf#page=36), which bounds the probability of deviation by $s$ from the mean of an $L$-Lipschitz function by $`2\exp(-s^2/(2L^2))`$.

## 2. Fixed-degree moments

Let $`\mu`$ and $`Q_j`$ be as in the [lower bound](lower.md#input-and-notation). For fixed polynomial $p$,

```math
\mathbb E p(W)=\left(\int p\,d\mu\right)I+O_p(\sqrt{\log n/d})
```

in operator norm. Indeed independent sign changes at vertices preserve the distribution by diagonal conjugation, so the expectation is diagonal. For a fixed starting vertex the expected odd walk moments vanish. In a closed walk of length $`2h`$ contributing to the expectation every edge must occur at least twice. A pattern with $v$ vertices has at most $`(2d)^{v-1}`$ labelings by growing a spanning tree. There are only constantly many patterns for fixed $h$ and each expectation is at most $`C_h d^{-h}`$. Thus $`v\le h`$ contributes $`O_h(1/d)`$. For $`v=h+1`$ the walk traverses each edge of a tree twice. Its successive discoveries and returns give a Dyck path, with one pattern per path. Each pattern has $`d^h(1+O_h(\sqrt{\log n/d}))`$ labelings by the degree bounds, since at most $h$ previous vertices are forbidden per discovery. Each labeling contributes $`d^{-h}`$. This gives the Catalan moments of $`\mu`$.

For later use, $`n^{-1}\mathop{\mathrm{tr}}p(W)`$ converges in probability to $`\int p\,d\mu`$. For example, the Gaussian Poincaré inequality bounds its variance by $`O_p(1/(nd))`$, since the Frobenius gradient in the matrix variable is $`p'(W)/n`$ and the linear map from $g$ has norm $`\sqrt{2/d}`$.

Write $`H_{i\ell}=\mathbb E[Q_j(W)_{i\ell}^2]`$ for fixed $`j\ge1`$. The diagonal is $`O_j(\log n/d)`$. In fact the mean of the diagonal entry before squaring is $`O_j(\sqrt{\log n/d})`$ by orthogonality to $`Q_0`$. Its variance is $`O_j(1/d)`$ by Gaussian Poincaré, because the derivative of a fixed polynomial matrix entry in a Frobenius unit direction is bounded by $`C_j(1+\|W\|)^j`$.

For $`i\ne\ell`$,

```math
H_{i\ell}\le C_j\sum_{a=1}^j(P^a)_{i\ell}.
```

Indeed by Cauchy–Schwarz it suffices to check the square of a single monomial entry $`(W^h)_{i\ell}`$, $`1\le h\le j`$. In two walks of length $h$ from $i$ to $`\ell`$ giving nonzero expectation the union is connected with at most $h$ edges. In each pattern choose a simple path of length $`a\le h`$ joining the two fixed vertices. It has at most $`(G^a)_{i\ell}`$ labelings. Growing the remaining vertices costs at most $`(2d)^{h-a}`$ choices. The expectation for each labeling is bounded by $`C_h d^{-h}`$, which proves the bound.

## 3. Clipping a fixed input

Hereafter take parameters

```math
t\in\{\rho,2\rho,\ldots,1\},\qquad 0\lt4\eta\lt\varepsilon\lt t.
```

The admissible vectors $u$ have norm at most a fixed $M$, support size at most $`n^{t-\varepsilon}`$ and $`\|u\|_\infty^2\le n^{-t+\rho+\eta/2}`$. Put $`a_i=u_i^2`$. We have

```math
\|a\|_1\le M^2,\qquad \|a\|_2^2\le M^2 n^{-t+\rho+\eta/2},
\qquad \|Pa\|_2^2=O(n^{-1}+n^{-t+\eta/2}\log n).
```

The last estimate follows by splitting off $`J/n`$. Conjugation by vertex signs gives $`\mathbb E[(Q_j(W)u)_i^2]=(Ha)_i`$. Section 2, the bounded norm of $P$ and the estimates on $a$ give

```math
\|Ha\|_2^2\le C_j\left(\|Pa\|_2^2+(\log n/d)^2\|a\|_2^2\right)
= O_j(n^{-1}+n^{-t+\eta/2}\log n).
```

Let $C$ denote coordinate clipping at magnitude $`n^{-(t-\eta)/2}`$. Each coordinate of $`Q_j(W)u`$ is a polynomial of degree at most $j$ in standard normals. Gaussian hypercontractivity in the form $`\mathbb E F^4\le 9^j(\mathbb E F^2)^2`$ for such polynomials yields

```math
\begin{aligned}
\mathbb E\|Q_j(W)u-C(Q_j(W)u)\|_2^2
&\le n^{t-\eta}\sum_i\mathbb E[(Q_j(W)u)_i^4]
\\ &\le 9^j n^{t-\eta}\|Ha\|_2^2=o(1).
\end{aligned}
```

Here is a short derivation of the fourth moment bound. For a multilinear polynomial $F$ of degree at most $j$ in independent random signs, separate the last sign $s$ and write $`F=A+sB`$. The fourth moment is $`\mathbb E(A^4+6A^2B^2+B^4)`$. Cauchy–Schwarz bounds this by $`(\|A\|_4^2+3\|B\|_4^2)^2`$. Induction on the number of signs, with degrees at most $j$ and $`j-1`$ respectively, gives $`\|F\|_4^2\le 3^j(\mathbb E A^2+\mathbb E B^2)`$. Constants are immediate. Replace each standard normal by a normalized sum of independent signs, using disjoint sets of signs, and reduce squared signs to one. The degrees do not increase. Moments of each fixed order converge to the Gaussian moments by expanding the powers of the normalized sums, with only pairings surviving in the limit. This proves the asserted inequality.

For the clipped recurrence $`y_0=u`$, $`y_1=C(Wu)`$, $`y_{j+1}=C(W y_j-y_{j-1})`$, this implies $`\mathbb E\|y_j-Q_j(W)u\|_2^2=o(1)`$. Indeed on $`\|W\|\le K`$ subtract the two recursions, using nonexpansiveness of $C$ and induction at fixed depth. The exceptional event contributes $`o(1)`$ by the moment and tail bounds. It follows that

```math
\mathbb E\langle y_j(u),y_k(v)\rangle
=\delta_{jk}\langle u,v\rangle+o(1)
```

by the polynomial moment formula of Section 2. The errors are uniform for fixed admissible inputs.

## 4. Uniformity for inputs depending on the matrix

First, for any two admissible vectors the centered Gaussian $`\langle Wu,v\rangle`$ has variance at most

```math
2\sum_{i,\ell} P_{i\ell}u_i^2 v_\ell^2
=O(n^{-1}+n^{-t+\eta/2}\log n).
```

For the estimate integrate the set bound of Section 1 over the level sets of $`u_i^2`$ and $`v_\ell^2`$. The term with the product of set sizes gives $`O(M^4/n)`$. The other terms are at most a constant times $`(\log n/d)M^2(\|u\|_\infty^2+\|v\|_\infty^2)`$.

For the clipped inner products we require a Lipschitz estimate. In the first step only, replace $`C(Wu)`$ by the same vector with coordinates in

```math
B(u)=\{i:(Pa)_i>n^{-t+2\eta}\}
```

set to zero. This set depends on the fixed input and graph alone. From Section 3,

```math
|B(u)|\le n^{2t-4\eta}\|Pa\|_2^2
=O(n^{t-7\eta/2}\log n).
```

After clipping, the squared norm of the removed entries is at most $`|B(u)|n^{-t+\eta}=o(1)`$. Propagating this change a fixed number of steps on $`\|W\|\le K`$ changes the vectors by $`o(1)`$ in norm, uniformly. Call the modified vectors $`\widetilde y_j`$.

For two Gaussian inputs with difference $`\Delta g`$ write $`\Delta W`$ for the resulting matrix difference. For any fixed vector $z$ and row set $I$ we have

```math
\sum_{i\in I}|(\Delta W z)_i|^2
\le 2\|\Delta g\|_2^2\max_{i\in I}\sum_\ell P_{i\ell} z_\ell^2.
```

This is rowwise Cauchy–Schwarz, counting each edge at most twice. With $`z=u`$ and the exceptional rows removed, the maximum is at most $`n^{-t+2\eta}`$. At every subsequent step, $z$ is a clipped vector, so the maximum over **all** rows is at most $`2n^{-t+\eta}`$ by the degree bound. Thus on the good set $`\|W\|\le K`$, the modified vectors are $`O_j(n^{-t/2+\eta})`$-Lipschitz in $g$. To see this inductively, split a difference of products into the matrix difference acting on one clipped vector and a matrix of norm at most $K$ acting on the vector difference. The recurrence also bounds the norms at each fixed step by a constant. Hence the same Lipschitz estimate, with a degree-dependent constant, holds for the modified inner products.

Extend each of these real Lipschitz functions to the whole Gaussian space with unchanged Lipschitz constant and clip its values at the constant bounds on the good set. One extension before clipping is the infimum over good inputs of the function there plus its Lipschitz constant times distance. The expectation of the extension differs from that of the original inner product by $`o(1)`$, using the bound on removed entries on the good set and the moment and tail bounds on its complement.

For each fixed pair of inputs, Gaussian concentration now gives failure probability at most

```math
2\exp(-c_\tau n^{t-2\eta})
```

for deviation of the extension by a fixed $`\tau>0`$ from its expectation. The same bound holds for the bilinear estimate above. Take a Euclidean net of admissible inputs of fixed small radius on each support, with net points in the admissible set. The logarithm of the total number of pairs is $`O_\tau(n^{t-\varepsilon}\log n)`$ by the volume bound for a ball and the count of supports. The failure probability summed over this net tends to zero.

Intersect with the single event $`\|W\|\le K`$. Return first to the **unmodified** inner products at net points, using the uniform removal bound. The original clipped recurrence is Lipschitz in the vector input on this event with constant depending only on $K$ and depth. Thus using sufficiently small net radius and then arbitrary fixed tolerance proves, in probability, both uniform estimates of the [lower bound](lower.md#input-and-notation). No continuity of the exceptional row sets as the input changes is needed.

Finally the fixed thresholds, rational choices of the positive gaps, positive integer norm bounds, polynomial degrees and pairs of recursion indices form a countable list. For every finite initial segment all the estimates simultaneously hold to any fixed accuracy with probability tending to one. By increasing the initial segment and decreasing the accuracy tolerance sufficiently slowly, choose deterministic matrices for every sufficiently large $n$ with all the required convergences.
