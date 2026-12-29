# A joint bound for equilateral sets using small cuts

**Partial theorem, 12 December 2026.** Write $`e(\ell_1^d)`$ for the maximum size of an equilateral set in real Manhattan space. With natural logarithms,

```math
 \limsup_{d\to\infty}\frac{e(\ell_1^d)}{d\log d}
 \le \frac{1+\sqrt5}{8}.
```

The coefficient is about $0.40451$. The [individual coordinate estimate](chain.md) used separately gives $1/2$ in this normalization. The order $`O(d\log d)`$ is due to [Alon and Pudlák, Theorem 1.3](https://web.math.princeton.edu/~nalon/PDFS/l12.pdf). The proof below is a joint estimate for all coordinate orders. It does not remove the logarithm or settle [Kusner's proposed value](README.md) of $2d$.

The idea is to split off the smaller sides of cuts of size well below the square root of the number of points. On a vector supported on one of these sets, subtracting the mean has little cost, even summed over all small cuts. Before subtracting the mean the other coordinates give matrices with nonnegative entries. Their diagonals reduce the allowance for each individual chain of small sets.

## Equilateral identity and chain bound

Normalize all distances between distinct points to one. There are $m$ points. Each gap between consecutive distinct values of a coordinate gives a cut of the labels, with weight $w$ equal to twice the gap. Denote its smaller side by $S$, breaking ties either way. We sum with multiplicity. Write $`s=\lvert S\rvert`$, let $P$ be orthogonal projection off the all-ones vector, and set $`v_S=P\mathbf{1}_S`$. Then

```math
 \sum_S w_S v_S v_S^{\mathsf T}=P,
 \qquad
 \sum_S w_S s(1-s/m)=m-1.
 \tag{1}
```

Indeed, apply $P$ on both sides of the distance matrix. Its diagonal is zero and all other entries are one. Each cut distance matrix becomes $`-2v_Sv_S^{\mathsf T}`$ under these projections. The second identity is the trace. Within a coordinate, the smaller sides from the low end form one chain by inclusion, and those from the high end form another. Thus there are at most $2d$ chains. This is the nested-cut description of [Koolen, Laurent and Schrijver](https://ir.cwi.nl/pub/1171/1171D.pdf), with the frame normalization related to [Gallinger's estimates](https://doi.org/10.5281/zenodo.22984024).

We use one elementary chain estimate twice. Suppose unit vectors $u_1,\ldots,u_k$ have inner products $`\langle u_i,u_j\rangle=\exp(-\lvert h_i-h_j\rvert/2)`$ with increasing $h_i$. If $`\sum_i a_i u_i u_i^{\mathsf T}\preceq I`$ with $a_i\ge0$, then

```math
 \sum_i a_i \le 1+\tfrac14(h_k-h_1).
 \tag{2}
```

For $i>1$ let $`\rho_i=\exp(-(h_i-h_{i-1})/2)`$. The vector $`u_i-\rho_i u_{i-1}`$ is orthogonal to all preceding vectors. Starting at $z=u_1$, add $`(u_i-\rho_i u_{i-1})/(1+\rho_i)`$ successively. This keeps the old inner products equal to one and makes the next one equal to one. Testing on the final $z$ gives

```math
 \sum_i a_i\le\|z\|^2
 =1+\sum_{i>1}\frac{1-\rho_i}{1+\rho_i}
 =1+\sum_{i>1}\tanh\frac{h_i-h_{i-1}}4
 \le1+\frac{h_k-h_1}{4}.
```

For nested $S$ the normalized $v_S$ have exactly these inner products with $`h_S=\log(s/(m-s))`$. This follows by taking the inner product for two sizes $s\le t$, before normalization, which gives $s(1-t/m)$. Applying (2) to each whole chain and using (1) gives $`m-1\le 2d(1+\tfrac14\log(m-1))`$.

## A finite inequality

Fix an integer $`1\le b\lt m/2`$ and any $`\epsilon>0`$. Define

```math
 A=\left(1+\frac{b}{\sqrt{m-b}}\right)^2,\qquad
 U=A+\epsilon,\qquad
 Z=2d\left(1+\frac14\log\frac{bU}{\epsilon}\right).
```

Write $`M=\sum_{s\le b} w_S s`$ for the uncentered trace of the small cuts. We claim both

```math
\begin{aligned}
 m-1 &\le M+2d\left(1+\tfrac14\log\frac{m-b}{b}\right),
 \\ M^2 &\le Z\left(UM-\frac{M^2}{m}+4dA^2\right).
\end{aligned}
\tag{3}
```

The first follows from (2) applied to the cuts with $s>b$ in each chain. The second requires the interaction between chains.

For every real vector $z$ supported on at most $b$ labels,

```math
 \sum_{s\le b} w_S\left(\sum_{i\in S}z_i\right)^2
 \le A\|z\|^2 .
 \tag{4}
```

To see this, split $`\mathbf{1}_S=v_S+(s/m)\mathbf{1}`$ and take the square root of the left side. By the triangle inequality and (1) it is at most

```math
 \|z\|+\sqrt b\,\|z\|\left(\sum_{s\le b} w_S(s/m)^2\right)^{1/2}.
```

The sum here is at most $`bM/m^2\le b/(m-b)`$, since (1) gives $`(1-b/m)M\le m-1`$. This proves (4).

Index chains by $r$. In the rest of the proof take only their small sets. Let $d_{ri}$ be the sum of weights on sets in chain $r$ containing label $i$, and $D_i=\sum_r d_{ri}$. Then $`\sum_i D_i=M`$, and $D_i\le A$ by (4) on the corresponding unit vector.

Fix a nonempty small chain $r$ and support $z$ on its largest set. For $z$ nonnegative every other chain contributes at least its diagonal in (4), by nonnegativity of all cross terms. Subtract these diagonals. Enlarging $A$ to $U$ gives

```math
 \sum_{S\in r} w_S\left(\sum_{i\in S}z_i\right)^2
 \le\sum_i c_{ri}z_i^2,\qquad
 c_{ri}=U-D_i+d_{ri}.
 \tag{5}
```

It holds for signed vectors as well, since replacing each entry by its absolute value only increases the left side. We have $`\epsilon\le c_{ri}\le U`$.

Change variables to $`\sqrt{c_{ri}}z_i`$. The vectors on the left of (5) now have entries $`\mathbf{1}_{i\in S}/\sqrt{c_{ri}}`$ and squared lengths $`L_S=\sum_{i\in S}1/c_{ri}`$. By nesting, their inner product is the smaller squared length. Thus their unit normalizations satisfy (2) with $`h_S=\log L_S`$. Here $`1/U\le L_S\le b/\epsilon`$. Applying (2) and summing over chains proves

```math
 \sum_{r,i}\frac{d_{ri}}{c_{ri}}\le Z .
 \tag{6}
```

Within each chain, order its labels by first inclusion, breaking ties arbitrarily. For the label of rank $k$, every set containing it contains the first $k$ labels. Apply (4) to the indicator of these $k$ labels to get $`k^2d_{ri}\le Ak`$. Consequently $`\sum_{r,i}d_{ri}^2\le 4dA^2`$, using $`\sum_{k\ge1}1/k^2\le2`$.

By Cauchy–Schwarz and (6),

```math
\begin{aligned}
 M^2
 &\le\left(\sum_{r,i}\frac{d_{ri}}{c_{ri}}\right)
       \left(\sum_{r,i}d_{ri}c_{ri}\right)
 \\ &\le Z\left(UM-\sum_i D_i^2+\sum_{r,i}d_{ri}^2\right).
\end{aligned}
```

Since $`\sum_i D_i^2\ge M^2/m`$, this proves (3).

## Taking the limit

Take $`m=e(\ell_1^d)`$. The signed coordinate vectors give $m\ge 2d$. The whole-chain estimate after (2) gives $`m=O(d\log d)`$ and hence $`\log m/\log d\to1`$. For example, $`m/\log m=O(d)`$ first gives $`m=O(d^2)`$ using $`\log m\le\sqrt m`$, after which substitution gives the stated bound.

Take $`b=\lfloor\sqrt m/\log m\rfloor`$, $`\epsilon=1/\log m`$ and $`B=d\log m/4`$. Then $`A,U\to1`$, $`Z/B\to1`$, and the term added to $M$ in the first line of (3) is $`(1+o(1))B`$.

Along a subsequence with $`m/B\to c>0`$, pass to a further subsequence with $`M/B\to x`$, possible by (1). Divide the two inequalities in (3) by $B$ and $B^2$ respectively. The limits give

```math
 c\le x+1,\qquad x^2\le x-\frac{x^2}{c}.
```

Thus $`x\le c/(c+1)`$, including when $x=0$. It follows that $`c^2-c-1\le0`$. This proves the asserted coefficient. $\square$

The proof is written and author-checked. No numerical search, independent review or Lean verification is used. The [full problem](https://github.com/1337isnot1337/solved-conjectures/issues/1401) has a negative answer according to [the counterexamples reported by Chalmers and Ziegler](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kusner-l1/README.md).
