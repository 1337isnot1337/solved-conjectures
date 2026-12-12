# The straight-shape mixture and the variance of its center

Let $`D=\lambda/\mu`$ have $`n`$ cells, in English notation. Write $`f^D`$ for its number of standard tableaux. All tableaux sampled below are uniform unless a condition is specified.

## The random partition

There is a coupling of a standard tableau $`T`$ of shape $`D`$ with a random partition $`V`$ of $`n`$ and a standard tableau $`Q`$ of shape $`V`$ with the following properties.

1. The descent sets of $`T`$ and $`Q`$ agree. Given $`V`$, the tableau $`Q`$ is uniform.
2. With $`s_D=\sum_\nu c_\nu s_\nu`$ the skew Schur expansion, $`\Pr(V=\nu)=c_\nu f^\nu/f^D`$. For the transposed diagram the law is that of $`V'`$.
3. Read the row numbers of $`1,\ldots,n`$ in $`T`$, numbering rows **from the bottom**. Then $`V_1+\cdots+V_k`$ is the maximum total size of $`k`$ disjoint weakly increasing subsequences of this word.

Here are details fixing the conventions. For the symmetric-function and insertion facts see [Stanley, *Enumerative Combinatorics* 2, Chapter 7](https://doi.org/10.1017/CBO9780511609589.006), [Knuth](https://doi.org/10.2140/pjm.1970.34.709) and [Greene](https://scholarship.haverford.edu/mathematics_facpubs/172/). Apply ordinary row insertion to the word, bumping the first strictly larger entry. Take $`V`$ to be the resulting shape and $`Q`$ the recording tableau. The row-bumping lemma gives a descent in $`Q`$ exactly at a strict drop in the word, which means moving down in $`T`$. The last assertion is Greene's theorem. Equivalently, standardize repeated letters from left to right to use the permutation version.

For a word of the prescribed multiplicities there is only one possible filling, since each row increases. Validity requires that adjoining the boxes of every prefix to $`\mu`$ give a partition. For two adjacent letters $`l\lt u`$ this bounds the maximum prefix excess of $`l`$ over $`u`$ by the difference between the inner lengths in the upper and lower rows. This maximum, including the empty prefix, is invariant under the Knuth relations

```math
 x z y \longleftrightarrow z x y\quad(x\le y\lt z),
 \qquad y x z \longleftrightarrow y z x\quad(x\lt y\le z).
```

Indeed the projection onto the pair stays unchanged unless the swapped letters are $`l,u`$. In that case the first relation compares $`lul`$ with $`ull`$, both with maximum one. The second compares $`ulu`$ with $`uul`$, both with maximum zero. The net excess is unchanged. Thus validity depends only on the insertion tableau. Every valid insertion tableau admits all recording tableaux of its shape, equally often.

To identify the multiplicities, use the standardization expansion $`s_D=\sum_T F_{n,\mathrm{Des}(T)}`$, where $`F_{n,S}`$ sums the monomials on weakly increasing index sequences of length $`n`$, strict at positions in $`S`$. This follows by standardizing equal entries of a semistandard tableau from left to right. Grouping the summands by insertion tableau gives one $`s_\nu`$ per valid insertion tableau of shape $`\nu`$. This proves the asserted Schur weights. Transposition complements the descent set, for skew and straight standard tableaux alike. Applying that operation to both sides of the descent-set count gives $`s_{D'}=\sum_\nu c_\nu s_{\nu'}`$. Thus it also gives the asserted law on transposing.

## An estimate for the first row

If every row of $`D`$ has length at most $`w`$ and $`1\le k\le n`$, then

```math
 \Pr(V_1\ge k)\le {n\choose k}\frac{w^k}{k!}
       \le \left(\frac{e^2nw}{k^2}\right)^k. \tag{1}
```

In a straight shape $`\nu`$ with $`\nu_1\ge k`$, the probability that the first $`k`$ labels occupy the start of the first row is $`f^{\nu/(k)}/f^\nu\ge1/{n\choose k}`$. Indeed any tableau is determined by the label set in those fixed cells and the standardized remainder. That event is equivalent to having no descents among positions $`1,\ldots,k-1`$.

In a skew tableau, condition on the cells $`H`$ of the first $`k`$ labels. Their filling is uniform. For no descents, the unique possible order fills each row from left to right, taking the rows from bottom to top. This requires $`H`$ to have at most one cell per column. If so, the rows have no mutual constraints, so that the probability is $`\prod_i h_i!/k!\le w^k/k!`$ for row sizes $`h_i`$ of $`H`$. Compare the two probabilities in the coupling to obtain (1).

## A second-moment identity

Define the content sum $`C(\nu)=\sum_{(i,j)\in\nu}(j-i)`$ with row indices now starting at the top. We prove, for **every** skew shape,

```math
 \mathrm{Var}\,C(V)\le {n\choose 2}-\mathbb E C(V)\le n(n-1). \tag{2}
```

Use the same number of parts in $`\lambda,\mu`$, padding with zeroes. Set $`r_i=\lambda_i-i`$, $`s_i=\mu_i-i`$, $`R=\mathrm{diag}(r_i)`$ and $`S=\mathrm{diag}(s_i)`$. Put

```math
 (A_k)_{ij}=\frac{1}{(r_i-s_j-k)!},\qquad
 A=A_0,\qquad T_k=A^{-1}A_k,\qquad M=T_1,
```

with reciprocal factorial zero for a negative argument. For $`B=[S,M]=SM-MS`$ the exact formulas are

```math
 2\mathbb E C(V)=\mathrm{tr}(M^2)-n,\qquad
 2\mathrm{Var}\,C(V)=n^2-\mathrm{tr}(M^2)-\mathrm{tr}(B^2). \tag{3}
```

### Extracting the two moments

Regard $`F=s_D`$ as a polynomial in power sums $`p_j`$. All evaluations in this computation are at $`p_1=1`$, $`p_j=0`$ for $`j>1`$. The Jacobi–Trudi determinant has entries $`h_{r_i-s_j}`$, with complete homogeneous functions specified by

```math
 \sum_{m\ge0} h_m z^m
 =\exp\left(\sum_{j\ge1}p_j z^j/j\right).
```

It specializes to $`A`$, with $`\det A=f^D/n!>0`$. For example, the coefficient of the squarefree monomial on $`n`$ distinct variables in $`F`$ is $`f^D`$ and only $`p_1^n`$ contributes to it.

For a cycle type $`\rho`$ write $`K_\rho`$ for the class sum, omitting fixed points. The Frobenius characteristic formula for $`s_\nu`$ gives the ratios $`(\partial_{p_2}F)/F`$, $`(\partial_{p_3}F)/F`$ and $`(\partial^2_{p_2}F)/F`$ as the expectations of the scalars of $`K_2,K_3,2K_{22}`$ on the irreducible indexed by $`V`$. Indeed the coefficient of $`p_\rho`$ in $`s_\nu`$ is the class size times the character value divided by $`n!`$. The second derivative contributes a factor two. Absent classes contribute zero. By the [transposition character formula](https://arxiv.org/pdf/1209.5557#page=32) the scalar of $`K_2`$ is $`C(\nu)`$. Pairing transpositions by equal, intersecting or disjoint support gives

```math
 K_2^2={n\choose 2} I+3K_3+2K_{22}.
```

Thus $`\mathbb E C(V)=\partial_{p_2}\log F`$ and $`\mathrm{Var}\,C(V)={n\choose2}+3\partial_{p_3}\log F+\partial^2_{p_2}\log F`$. The generating series above gives entrywise derivatives $`A_2/2,A_3/3,A_4/4`$, respectively for one $`p_2`$ derivative, one $`p_3`$ derivative and two $`p_2`$ derivatives. Logarithmic determinant differentiation yields

```math
 \mathbb E C(V)=\tfrac12\mathrm{tr}(T_2),\qquad
 \mathrm{Var}\,C(V)={n\choose2}+\mathrm{tr}(T_3)
    +\tfrac14\mathrm{tr}(T_4-T_2^2). \tag{4}
```

### Cancellation and sign

Since $`A_{k+1}=RA_k-A_kS-kA_k`$, we have $`M=A^{-1}RA-S`$, $`\mathrm{tr}(M)=n`$ and

```math
 T_{k+1}=(M-kI)T_k+[S,T_k].
```

Write $`P_j(M)=\prod_{i=0}^{j-1}(M-iI)`$. Then $`T_2=P_2(M)+B`$. The trace of $`B`$ times any polynomial in $`M`$ vanishes by cyclicity. Consequently

```math
 \begin{aligned}
 \mathrm{tr}(T_2)&=\mathrm{tr}(P_2(M)),
 \\ \mathrm{tr}(T_3)&=\mathrm{tr}(P_3(M)),
 \\ \mathrm{tr}(T_2^2)&=\mathrm{tr}(P_2(M)^2)+\mathrm{tr}(B^2),
 \\ \mathrm{tr}(T_4)&=\mathrm{tr}(P_4(M))-\mathrm{tr}(B^2).
 \end{aligned}
```

In the last line the extra trace is $`\mathrm{tr}((M-3I)[S,T_2])=-\mathrm{tr}(BT_2)`$. Substitution in (4) gives (3), using $`4P_3(x)+P_4(x)-P_2(x)^2=2x-2x^2`$.

By Cramer's rule, $`M_{ij}`$ is a ratio with numerator obtained by replacing the column at $`s_i`$ by the column at $`s_j+1`$. If two coordinates coincide this determinant vanishes. Otherwise, on sorting the new coordinates into decreasing order, the determinant is nonnegative. Indeed, if they are $`t_1>\cdots>t_h`$ then $`t_i+i`$ form a partition since the smallest coordinate is at least $`-h`$. If $`t_i\le r_i`$ for every $`i`$, the sorted determinant again counts skew tableaux divided by a factorial. If some $`t_i>r_i`$ the first $`i`$ columns vanish from row $`i`$ down.

For $`i\lt j`$ a nonzero replacement for $`M_{ij}`$ crosses $`j-i-1`$ columns, while that for $`M_{ji}`$ crosses $`j-i`$. Hence $`M_{ij}M_{ji}\le0`$ and

```math
 \mathrm{tr}(B^2)=-\sum_{i,j}(s_i-s_j)^2 M_{ij}M_{ji}\ge0.
```

This proves (2) by (3) and the elementary bound $`C(\nu)\ge-{n\choose2}`$.
