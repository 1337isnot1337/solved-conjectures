# The Fallat–Xing spread problem near the upper endpoint

**Theorem.** Let $`n\ge21`$, $`0<\beta\le7/50`$, $`d=4-\beta`$ and $`M=1/d`$. Among real symmetric matrices of order $`n`$ with entries in $`[1-\beta,1]`$, including the diagonal, the maximum squared spread **after division of the matrix by** $`n`$ is

```math
\max_{0\le k\le n,\ k\in\mathbb Z} F(k/n),\qquad
F(p)=4M-\beta d(p-M)^2 .
```

The point of keeping track of the integer $`k`$ is that two equal complete blocks can be much closer to the continuous bound than the worst rounding loss. We compare to real blocks first, then charge a quantitative loss for replacing an irregular block.

We give every vertex mass $`1/n`$. Thus a kernel acts by summation with factor $`1/n`$. We also use real block masses. For a block-constant kernel its nonzero spectrum is the nonzero spectrum of the matrix of values multiplied on each side by the diagonal matrix of square roots of block masses. Zero masses may be omitted.

## 1. Two sign classes

A mask $`H`$ equal to one on a principal square of mass $`p`$ and zero elsewhere gives squared spread $`F(p)`$ for $`J-\beta H`$, by its trace and squared Frobenius norm. This proves the lower bound, which is greater than 1 by rounding $`Mn`$. Assume a maximizing matrix has larger spread $`s`$. Take top and bottom unit eigenfunctions $`x,y`$. The top eigenvalue $`\lambda`$ satisfies $`1-\beta\le\lambda\le1`$ and $`x>0`$. The bottom eigenvalue is negative, say $`-\beta t`$.

The Rayleigh difference is maximized entry by entry with the mask

```math
H_{ij}=\mathbf1_{\{y_i y_j>x_i x_j\}},\qquad A=J-\beta H .
```

Replacement by this mask preserves the maximizing value and both extreme eigenfunctions, by equality in both Rayleigh bounds. Also $`t\le1`$ by the norm bound on $`H`$. Write $`P,N`$ for the positive and negative sets of $`y`$, of masses $`\alpha,\nu`$, and $`K_+,K_-`$ for their masks. Both sets are nonempty by orthogonality. All remaining rows vanish in $`H`$ and there are no edges between the two sets. Each mask is a threshold mask with loops, since within a set two vertices meet when the product of their $`|y_i|/x_i`$ exceeds 1. Looped vertices form a clique and unlooped ones are mutually nonadjacent. There is a universal vertex on the active part, by taking the largest ratio. In particular one can build the mask by adding isolated vertices and vertices adjacent to all earlier vertices and themselves, removing an isolated or a universal vertex recursively in reverse.

Set $`\delta=\beta/\lambda<.163`$. Use $`U,w,U_c,w_c`$ as in [the block estimates](irregular.md), evaluated at $`\delta,t`$. For brevity $`U(H)=U(K_+)+U(K_-)`$. Normalizing the positive eigenfunction to have integral $`\lambda`$ gives $`x=(I+\delta H)^{-1}\mathbf1`$ and

```math
\lambda(1-\lambda)=\beta U(H).
\tag{1}
```

## 2. The first block can be replaced by a clique

Orient $`y`$ to have nonnegative integral. First suppose this integral is positive. Then there are no zero coordinates of $`y`$ since a zero coordinate would have a zero mask row. Divide $`y`$ by $`\int y/(\beta t)`$ and call the resulting positive and negative magnitudes $`f`$ on $`P`$ and $`b`$ on $`N`$. The eigenvalue equation gives

```math
K_+ f=t(f+\mathbf1),\quad K_- b=t(b-\mathbf1),
\qquad \int_P f-\int_N b=\beta t .
```

In particular $`\rho(K_-)<t`$ by taking the inner product with a nonnegative Perron function. We have $`\int_N b=\nu+w(K_-)`$. Put $`R=\int_P f`$, $`u=R/t-1`$. The first equation gives $`0<f\le u`$. Hence $`p_*=R/u=t(1+1/u)\le\alpha`$, and the Rayleigh quotient of $`f`$ gives

```math
\rho(K_+)\ge t\left(1+\frac{R}{\int_P f^2}\right)\ge p_* .
```

As $`R+\alpha=1+\beta t+w(K_-)`$, it follows that

```math
\frac{p_*^2}{p_*-t}=R+p_*\le 1+\beta t+w(K_-) .
```

For **any** replacement $`K'`$ on the second side with mass at most $`\nu`$, $`\rho(K')<t`$ and $`w(K')\ge w(K_-)`$, we may therefore choose $`t<p\le p_*`$ such that

```math
\frac{p^2}{p-t}=1+\beta t+w(K') . \tag{2}
```

Indeed the left side tends to infinity at $`t`$ from above. Use a clique of mass $`p`$ on the first side, $`K'`$ on the second, and fill out the space by isolated vertices. The new matrix still has bottom eigenvalue $`-\beta t`$. For clarity, the rank-one secular equation for its mask $`H'`$ is $`\langle\mathbf1,(H'-tI)^{-1}\mathbf1\rangle=\beta`$, equivalent to (2) by multiplying by $`t`$ and adding 1. There is just one eigenvalue of $`H'`$ above $`t`$, so interlacing puts this root at the bottom. The first-side cost satisfies $`U(K_+)\ge U_c(p)`$ by (1) of [the block estimates](irregular.md) and monotonicity.

If $`\int y=0`$ instead, the two magnitudes are strictly positive eigenfunctions with eigenvalue $`t`$ on their respective sets. Thus both radii are $`t`$. Replace them by two cliques of masses $`p=q=t`$, which fit since a radius is at most the mass. The contrast of the cliques gives bottom eigenvalue $`-\beta t`$ and both costs can only decrease at the fixed $`\delta`$. This case goes directly to Section 4.

## 3. The second block has two possible replacements

Continue with positive integral. A zero $`K_-`$ needs no change and is regarded as a clique of mass $`q=0`$. Otherwise discard isolated vertices from this mask for now. The remaining threshold word ends in a vertex adjacent to everybody, including itself. Denote its mass by $`j`$.

We use [López-Alfonso, Theorem 7.1 and Lemmas 3.8–3.9](https://doi.org/10.5281/zenodo.24731131), the reachability theorem on sheet zero. Sections 3 and 7 up through this reduction hold on the entire positive range, as distinguished from the parameter restriction on the main theorem of that paper. Here are the variables and details of this use. For a word with mask $`K`$ and mass $`j`$ put

```math
u=1-\delta j+\delta^2 U(K),\qquad v=1+j/t+w(K)/t .
```

These are the two resolvent states of that paper. Its parameters $`(\gamma,\alpha,\beta)`$ are here $`(\beta,n\lambda,n\beta t)`$. The letter $`Y`$ adding isolated mass $`y`$ subtracts $`\delta y`$ from $`u`$ and adds $`y/t`$ to $`v`$. The letter $`X`$ adding dominating mass $`x`$ adds $`\delta x`$ to $`1/u`$ and subtracts $`x/t`$ from $`1/v`$, by the Schur complement. Start with $`u=v=1`$. These same formulas hold for real masses by the block quotient.

The state is positive since $`u\ge1-\delta j>0`$, and on sheet zero since the mask radius is below $`t`$. The regularity condition $`n\lambda>\beta n/2`$ holds. If $`nt`$ is not rational nonintegral as required in Definition 3.2, approximate $`t`$ by values for which it is, keeping the radius strictly below them. The representations below persist by passing to a subsequence with fixed order of the two letters and converging masses in $`[0,j]`$. All final state coordinates are finite and positive and in the two formulas the denominator at a possible pole is bounded away from zero by finiteness of $`v`$ in the limit.

Put $`m=u+\delta t v`$, $`L=1/u+\delta t/v`$. The theorem gives a word with the **same** $`u,v`$ of total real mass $`j'\le j`$, of one of the following forms.

- For $`m\ge L`$, add a clique and then isolated vertices.
- For $`L\ge m`$, add isolated mass $`y`$ and then dominating mass $`x`$. In this case $`x\ge1/n`$. Indeed the last original $`X`$ preserves $`L`$, and the prefix before this last letter lies on the same $`X`$-line with $`m\ge1+\delta t`$. Lemma 3.9(i) represents the prefix by the same initial $`Y`$ mass followed by a nonnegative $`X`$ mass. This is also the last-letter argument of Lemma 7.3.

Write $`K'`$ for this shorter mask. It has radius below $`t`$ by the sheet-zero formulas. Equality of the states gives

```math
U(K')=U(K_-)-(j-j')/\delta,\qquad
w(K')=w(K_-)+j-j' .
```

In the first case reduce the clique further to the unique mass $`q<t`$ satisfying $`w_c(q)=w(K_-)`$. Its cost is at most $`U(K_-)`$. Also $`q\ge\rho(K_-)\ge1/n`$ by (2) of [the block estimates](irregular.md) and the presence of a loop.

In the second case we need $`y\ge2x`$. To see it, let $`A=1-\delta y`$, $`B=1+y/t`$. Immediately after the initial $`Y`$ the state is $`(A,B)`$ with $`m=1+\delta t`$. The $`X`$ step preserves $`L`$ and increases $`m`$ by

```math
\delta x\left(\frac{B^2}{1-xB/t}-\frac{A^2}{1+\delta x A}\right)
\ge \delta x(B^2-A^2) .
```

The increase is strictly positive since $`x>0`$, so $`y>0`$ by $`L\ge m`$. This same condition bounds the increase above by $`1/A+\delta t/B-1-\delta t=\delta(1+\delta t)y^2/(tAB)`$. Therefore $`y\ge x AB(A+B)\ge2x`$, since $`AB\ge1`$ and $`A+B\ge2`$ by $`\delta(t+y)<1`$. The radius of this split block is $`(x+\sqrt{x^2+4xy})/2\ge2x`$. As $`p>t`$ in (2), we have $`p>2x`$ as well.

## 4. Comparing top eigenvalues and paying for rounding

In every replacement the bottom eigenvalue stays fixed and the cost at $`\delta`$ decreases weakly. Write $`\lambda_0`$ for the top eigenvalue of the replacement and $`s_0=\lambda_0+\beta t`$. To compare costs computed at the same parameter, use $`U_\eta`$ for $`U`$ with argument $`\eta`$. For the replacement mask $`H'`$,

```math
U_{\beta/\lambda_0}(H')-U_{\beta/\lambda}(H')
=\frac{\beta(\lambda_0-\lambda)}{\lambda\lambda_0}\,C,\qquad
0\le C\le(1-.163)^{-2}.
```

Indeed $`C`$ is the inner product of $`H'(I+\beta H'/\lambda_0)^{-1}\mathbf1`$ and its counterpart for $`\lambda`$. In an eigenbasis the summands are nonnegative, and both top eigenvalues are at least $`.86`$. From (1),

```math
\beta\big(U(H)-U(H')\big)
=(\lambda_0-\lambda)
\left(\lambda_0+\lambda-1+\frac{\beta^2 C}{\lambda\lambda_0}\right).
\tag{3}
```

Thus $`s_0\ge s`$. In the split case the [four-block estimate](split.md) now gives

```math
s^2\le4M-\beta x^2\le4M-\beta/n^2\le\max_k F(k/n),
```

a contradiction.

For two cliques $`C\le p^3+q^3\le1`$ in (3), since both nonzero mask eigenvalues are positive. The same holds if $`q=0`$. By the [two-clique identity](two-cliques.md) we have $`s_0^2=4M-\beta d V`$, setting $`V=(p-M)^2`$ for $`q=0`$. Since $`s^2>4M-\beta d/(4n^2)`$, necessarily $`V<1/(4n^2)`$. Put $`u=2n\sqrt V`$. The cost difference, a sum of nonnegative differences for the two sides, satisfies

```math
n^2\big(U(H)-U(H')\big)
<\frac{d}{8}(1+.14^2/.86^2)(1-u^2)
<.514(1-u^2)
```

by (3) and $`s+s_0>2`$.

The first side has radius at least $`p>.216`$ by the [localization lemma](two-cliques.md) when $`q>0`$, or directly from $`|p-M|<1/(2n)`$ otherwise. It thus has at least five active vertices. If its active part were not a clique, (1) and (4) of [the block estimates](irregular.md) would force a scaled cost difference of at least $`(1-.163)\cdot.68>.514`$. In the zero-integral case the same argument applies on the second side, where $`q=t=p`$ and $`q\ge1/n`$ by a loop. In the positive-integral case with $`q>0`$, inequality (5) of those estimates rules out an irregular second side since its mass is at most $`1-p`$.

It follows that the **original** mask consists of one or two complete blocks and isolated vertices. The original block masses are multiples of $`1/n`$, whether or not the replacement masses were. The single-block formula or the weighted average in (3) of [the two-clique calculation](two-cliques.md) contradicts the assumed strict excess. This proves the theorem.
