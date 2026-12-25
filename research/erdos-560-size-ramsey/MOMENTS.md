# A growing second-order saving for the diagonal size Ramsey number

For an absolute $`c>0`$ and all sufficiently large $`n`$ we obtain

```math
\widehat r(K_{n,n})\le
\frac{e}{2} n^3 2^n
\left(1-c\sqrt{\frac{\log n}{n}}\right).
```

Here $`\widehat r`$ counts the fewest edges of a host in which every red–blue edge coloring has the indicated monochromatic subgraph. The leading term in the classical upper bound is due to Erdős, Faudree, Rousseau and Schelp, as discussed after Proposition 2.1 of Conlon, Fox and Wigderson at https://arxiv.org/pdf/2111.05420#page=4. This estimate leaves the Conlon–Fox–Wigderson conjectured lower bound of order $`n^3 2^n`$ open.

We use a complete bipartite host. After fixing most of the rows of a prospective rectangle, we examine intersections on the remaining rows. Their sizes have upper bounds because any partial choice can be completed at random. A signed combination of these intersections gives vectors with large norms. We bound an odd absolute moment of their inner products using the upper bounds alone, then contradict a lower bound for the preceding even moment. The signs in the combination let us repeat the argument when two samples share rows.

All logarithms are natural. Constants in the estimates below are absolute.

## Fixing the first rows

Let $`p`$ be the largest odd integer at most $`(\log n)/100`$, and put $`s=\lceil n^{1/3}\rceil`$. Take $`D=\xi\sqrt p`$ with $`0<\xi\le1`$ an absolute constant to be chosen. Set

```math
q=2\lfloor n^2/4\rfloor,\qquad m=q/2,\qquad
P=\binom mn/\binom qn,\qquad
B=\left\lceil (n-D\sqrt n)/P\right\rceil .
```

Suppose a matrix of $`q`$ rows and $`B`$ columns has two colors and no constant $`n`$ by $`n`$ rectangle. In each column retain each color class of size at least $`m-n`$. Write $`t_0=n-2s`$. The sum of $`\binom{|A|}{t_0}`$ over the retained classes of one column is at least $`2\binom m{t_0}`$. This follows by convexity if both survive. Otherwise the larger class alone suffices since $`\binom{m+n}{t_0}/\binom m{t_0}\ge(1+n/m)^{t_0}`$ and the lower bound tends to $`e^4`$.

Averaging over a uniform $`t_0`$-set and a fair choice of color gives at least

```math
B\binom m{t_0}/\binom q{t_0}
=B P\prod_{j=t_0}^{n-1}\frac{q-j}{m-j}
\ge 2^{2s}(n-D\sqrt n)
```

columns containing the chosen set in the chosen retained color, for some choice. Fix those rows and color. Keep exactly $`M=\lceil 2^{2s}(n-D\sqrt n)\rceil`$ such columns. On the remaining $`N=q-t_0`$ rows use one for membership in the chosen color and zero otherwise. Each column has at least $`N/2-O(n)`$ ones. No $`2s`$ rows have $`n`$ common ones.

For any set $`T`$ of at most $`2s`$ remaining rows let $`X_T`$ be the vector of length $`M`$ indicating their common ones, including the all-ones vector for the empty set. Write $`L_T`$ for its coordinate sum. Define

```math
e_T=\frac{\left|2^{|T|-2s}L_T-n\right|}{\sqrt n}.
```

Uniformly in the size of $`T`$ we have

```math
2^{|T|-2s}L_T\le n+O(s),
\qquad
\mathbb E e_T\le D+1
```

where the first bound is pointwise and the second uses a uniform set of the given size. Indeed, at every draw without replacement up to draw $`2s`$, a still eligible column survives with probability at least $`1/2-O(1/n)`$. Completing a fixed set to $`2s`$ rows and using the cap $`n-1`$ gives the first bound. Starting from the empty set gives mean normalized load at least $`n-D\sqrt n-O(s)`$. The positive part above $`n`$ is at most $`O(s)`$, proving the absolute deviation bound since $`s=o(\sqrt n)`$.

## Coefficients that cancel restrictions

A sample is an ordered injection of $`2s`$ positions into the $`N`$ rows. Group the positions into $`s`$ pairs. A transversal chooses one position from each pair. Denote the set of transversals by $`\mathcal A`$. Let $`\mu_i`$ be the uniform law on transversals choosing the second position in precisely $`i`$ pairs. Call transversals with at most two such choices primary.

We use real coefficients $`c_A`$ with

```math
\sum_A|c_A|\le5,\qquad
\sum_{A\supseteq J}c_A=0\quad (|J|\lt p),\qquad
\sum_{A\ \mathrm{not\ primary}} |c_A|=o(n^{-1/2}).
```

Put $`h_0=p-2`$, $`l=\lfloor s/p^2\rfloor`$ and take the $`p`$ distinct integer nodes

```math
I=\{1,2\}\cup\{l j^2:1\le j\le h_0\}.
```

All lie between 1 and $`s`$ for large $`n`$. Let $`\lambda_i`$ be the Lagrange interpolation weights at zero on these nodes. Define the signed measure of coefficients by $`c=\mu_0-\sum_{i\in I}\lambda_i\mu_i`$. For a fixed set $`J`$ requiring $`a`$ first and $`b`$ second positions in distinct pairs, its containment probability under $`\mu_i`$ is $`(s-i)_a(i)_b/(s)_{a+b}`$, with falling factorials. This is a polynomial of degree at most $`|J|`$ in $`i`$. If both positions of a pair are required the probability is zero. Interpolation proves the cancellations.

For the square nodes alone the absolute weight at $`lj^2`$ is

```math
\prod_{1\le r\le h_0,\ r\ne j}\frac{r^2}{|r^2-j^2|}
=\frac{2(h_0!)^2}{(h_0-j)!(h_0+j)!}\le2.
```

Adding 1 and 2 multiplies it by $`2/((lj^2-1)(lj^2-2))`$. Thus the total absolute weight at the square nodes is $`O(l^{-2})=o(n^{-1/2})`$. The weights at 1 and 2 are $`2+O(1/l)`$ and $`-1+O(1/l)`$ since the additional factors are $`\prod_j(1-i/(lj^2))^{-1}=1+O(1/l)`$ for $`i=1,2`$. This proves the stated bounds on the coefficients.

Two independent draws from $`\mu_i,\mu_j`$ with $`i,j\le2`$ choose disjoint sets of second positions with probability $`1-O(1/s)`$. On this event their intersection has size $`s-i-j`$. It follows that

```math
v=\sum_{A,B\in\mathcal A}c_Ac_B 2^{|A\cap B|-s}
=(1-2\cdot 2^{-1}+2^{-2})^2+o(1)=1/16+o(1).
```

## Selecting samples

For a sample $`W`$ we also write $`X_A(W)`$ and $`e_A(W)`$ for the quantities on the rows in the indicated positions. Put $`b_A=|c_A|`$ and $`F=D+1`$. Call a sample good if the following sum is at most $`2000F`$:

```math
\sum_A b_A e_A+
\sum_{A,B} b_A b_B e_{A\cup B}
+\sum_{A,B\ \mathrm{primary}} b_A b_B
\sum_{U\subseteq B\setminus A} e_{A\cup U}.
```

In the last sum both transversals are primary, so $`|B\setminus A|\le4`$. Each fixed position set gives a uniform row set. The expectation of the display is at most $`(5+25+16\cdot25)F`$. Thus a uniform injection is good with probability at least one half.

For every set of positions $`J`$, a good sample satisfies

```math
\sum_{A,B} b_A b_B e_{A\cup(B\cap J)}=O(F).
```

For the primary pairs this follows from the last sum in the definition. All other pairs have total weight $`o(n^{-1/2})`$ and every error is $`O(\sqrt n)`$ by the pointwise load bound. The implied constant is independent of $`J`$.

Let $`\rho=2^{-s}`$. On good samples put

```math
h(W)=\rho^{-1/2}\sum_A c_A X_A(W).
```

Set $`h=0`$ on bad samples. On every good sample

```math
\frac{\|h(W)\|^2}{M}
=\frac{2^{2s}n}{M}\left(v+O(F/\sqrt n)\right)\ge1/32
```

for large $`n`$. Indeed $`X_A\cdot X_B=L_{A\cup B}`$, so the second sum in the goodness condition bounds the error since $`2^{|A\cap B|-s}\le1`$.

## Shared rows and the moment estimate

For two samples write $`H(W,W')=h(W)\cdot h(W')/\sqrt M`$. For $`0\le j\le 2s`$ let $`A_j`$ be the largest value of $`\mathbb E |H|^p`$ when the samples have the same $`j`$ fixed positions with the same prescribed distinct rows, and the remaining positions are filled independently between samples by uniform injections avoiding those rows. The maximum ranges over positions and prescribed rows. We never condition on goodness.

We show that for an absolute $`C`$,

```math
A_j\le n^{2j/3}(C F)^p\qquad(0\le j\le 2s).
```

First suppose there are exactly $`t`$ further shared rows, which may occur in different positions. Each pair of transversals then has a union of at least $`2s-j-t`$ rows. The uniform upper bound on loads and $`\rho\sqrt M\sim\sqrt n`$ give

```math
|H|\le C_1 2^{j+t}\sqrt n.
```

The probability of at least $`t`$ additional matches is at most $`(C_2s^2/N)^t`$. Specify the matched positions in both samples, using at most $`(2s)^{2t}`$ possibilities, and use the probability $`1/((N-j)\cdots(N-j-t+1))`$ of the resulting requirements. Consequently for $`j\ge p`$ we have

```math
A_j\le 2(C_1 2^j\sqrt n)^p\le n^{2j/3}
```

for large $`n`$. Indeed $`2^p\le n^{1/100}`$, so the sum over $`t`$ is geometric with ratio at most $`C_2 2^p s^2/N=o(1)`$. Also $`n^{p/2}\le n^{j/2}`$ and $`C_1^p\le n^{j/100}`$ for large $`n`$.

Now let $`J`$ denote the fixed positions with $`j\lt p`$. For good samples put

```math
g_A(W)=\rho^{-1/2}
\left(X_A(W)-2^{-|A\setminus J|}X_{A\cap J}(W)\right).
```

Set each $`g_A`$ to zero on bad samples. We still have $`h=\sum_A c_A g_A`$. The subtracted vector depends only on $`A\cap J`$ and the prescribed rows, and the sum of coefficients for each exact intersection with $`J`$ is zero by inclusion-exclusion.

Write $`G_{AB}=g_A(W)\cdot g_B(W')/\sqrt M`$. When there are no further matches, put $`P=A\cap J`$, $`Q=B\cap J`$ and $`r_0=|P\cap Q|`$. Using position sets in their respective samples, the numerator $`\rho\sqrt M\,G_{AB}`$ on good samples is

```math
L_{A\cup B}-2^{-|B\setminus J|} L_{A\cup Q}
-2^{-|A\setminus J|} L_{P\cup B}
+2^{-|A\setminus J|-|B\setminus J|} L_{P\cup Q}.
```

The first union means $`W(A)\cup W'(B)`$ across the two samples. The next two unions belong entirely to the first and second sample respectively, since positions in $`J`$ agree. Replacing each load by $`2^{2s-|T|}n`$ makes all four unsigned terms $`2^{r_0} n`$, which cancel. Apply the upper estimate to the positive terms and the absolute errors to the negative ones. We obtain

```math
(G_{AB})_+\le C_3 2^j
\left(1+e_{A\cup Q}(W)+e_{B\cup P}(W')\right).
```

If there are $`t\ge1`$ further matches, simply drop both negative terms to obtain $`(G_{AB})_+\le C_4 2^{j+t}\sqrt n`$. It follows that each of the sums

```math
\sum_{A,B} b_A b_B(G_{AB})_+,
\qquad \sum_A b_A(G_{AA})_+
```

is bounded by $`C_5 F 2^j`$ when there are no further matches, and by $`C_5 2^{j+t}\sqrt n`$ otherwise. In the diagonal sum $`A\cup(A\cap J)=A`$, so the first term of the goodness condition suffices.

The matrix $`R_{AB}=\mathbb E[G_{AB}H^{p-1}]`$ is positive semidefinite. Up to a common positive factor it is the Gram matrix of the vectors

```math
\mathbb E\left[g_A(W)\otimes h(W)^{\otimes(p-1)}\right].
```

This uses independent completions under the same law. Since $`p-1`$ is even and $`|G|=2G_+-G`$, we have

```math
\begin{aligned}
\mathbb E|H|^p
&\le \sum_{A,B} b_A b_B\mathbb E[|G_{AB}|H^{p-1}]
\\ &\le 2\sum_{A,B} b_A b_B\mathbb E[(G_{AB})_+H^{p-1}]
+5\sum_A b_A\mathbb E[(G_{AA})_+H^{p-1}].
\end{aligned}
```

Here $`|R_{AB}|\le(R_{AA}+R_{BB})/2`$. This is the step that avoids needing a pointwise lower bound on loads across two samples.

For an additional specified matching of $`t`$ positions, condition on the actual shared row values. The remaining completions are independent but their fixed positions in the two samples can differ. The conditional expectation of $`H^{p-1}`$ is an inner product of the two mean tensors of order $`p-1`$, scaled by $`M^{-(p-1)/2}`$. By Cauchy–Schwarz it is bounded by the geometric mean of the corresponding expectations with each completion law paired with itself. Hölder bounds each by $`A_{j+t}^{1-1/p}`$. This argument allows further matches. Since $`H^{p-1}`$ is nonnegative, we can drop the exclusion of further matches after bounding the coefficient for exactly $`t`$.

Summing the matching bounds yields

```math
A_j\le C_6 F 2^j A_j^{1-1/p}
+C_6 2^j\sqrt n\sum_{t=1}^{2s-j}
\left(\frac{C_7s^2}{N}\right)^t A_{j+t}^{1-1/p}.
```

To finish by descending induction, suppose the desired bounds hold at larger indices. The second term divided by $`n^{2j/3}(C F)^p`$ is at most

```math
C_6 2^j\sqrt n\sum_{t\ge1}(C_7s^2 n^{2/3}/N)^t=o(1),
```

uniformly for $`j\lt p`$, since $`2^j\le n^{1/100}`$ and the series has ratio $`O(n^{-2/3})`$. If $`A_j>n^{2j/3}(CF)^p`$, the first term divided by $`A_j`$ is at most $`(C_6/C)(2n^{-2/(3p)})^j\le 1/2`$ by taking $`C\ge\max(1,2C_6)`$. This contradiction proves the induction.

## The opposite moment bound

For independent unrestricted samples we now have $`\|H\|_p\le C(D+1)`$. Write $`2r=p-1`$. The lower bound on the norm of $`h`$ on at least half the samples gives

```math
\mathbb E H^{2r}\ge
\frac{(2r-1)!!\,(\mathbb E\|h\|^{2r})^2}
{M^r M(M+2)\cdots(M+2r-2)}
\ge \frac{(2r-1)!!}{4\cdot 32^{2r}}
\prod_{i=0}^{r-1}(1+2i/M)^{-1}.
```

For the first inequality, take the tensor $`\mathbb E h^{\otimes 2r}`$ and test it against the sum of the coordinate-pairing tensors over the $`(2r-1)!!`$ pairings. This sum is the moment tensor of a standard Gaussian vector in dimension $`M`$, by expanding its moment generating function. Its inner product with $`h^{\otimes 2r}`$ is $`(2r-1)!!\,\|h\|^{2r}`$. Its squared norm is $`(2r-1)!!`$ times the Gaussian radial moment $`M(M+2)\cdots(M+2r-2)`$, by conditioning on one of two independent Gaussian vectors. Apply Cauchy–Schwarz and divide by $`M^r`$.

As $`r^2/M=o(1)`$, the product tends to one. Taking roots, we get $`\|H\|_p\ge\|H\|_{p-1}\ge c_0\sqrt p`$ for an absolute $`c_0>0`$. This contradicts the upper bound for any fixed $`0<\xi< c_0/(2C)`$ with $`\xi\le1`$ and sufficiently large $`n`$.

Thus the stated host forces a monochromatic rectangle. The product formula gives $`\log(2^nP)=-n(n-1)/(2q)+O(n^3/q^2)=-1+O(1/n)`$. Substituting in $`qB`$ and decreasing the absolute constant to absorb rounding proves the result.

## Status

OpenAI Codex developed this argument for Cinna Davis on 25 December 2026. It is a written research result on https://www.erdosproblems.com/560. The agent who proposed the interpolation checked the derivation. A separate Codex agent audited the full argument, including the matching probabilities, the weighted moment bound and its induction. These are internal checks without Lean verification or a claim of priority.

The Python 3 script at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-560-size-ramsey/check_interpolation.py uses exact fractions for 2,238 containment patterns over eight odd orders. It also checks the square-node products and the primary contribution to the norm at those sample parameters. The asymptotic estimates above are proved on paper.

The earlier fixed-coefficient proof at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-560-size-ramsey/UPPER.md is independent of the interpolation and higher moments here.

If you use this result, please cite https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-560-size-ramsey/MOMENTS.md and https://itsdavis.com/.
