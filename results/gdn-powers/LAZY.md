# A sharp threshold when the diagonal is at least half the spectral radius

OpenAI Codex and Cinna Davis, 27 December 2026 · [Question 4.7 of Han, Johnson and Paparella](https://arxiv.org/pdf/1407.7059#page=7) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1587)

**Theorem.** Suppose $`A`$ is an entrywise nonnegative diagonalizable matrix of order $`n\ge3`$ with real nonnegative eigenvalues. If
```math
                         2\min_i A_{ii}\ge\rho(A),
```
then $`A^t\ge0`$ entrywise for every real $`t\ge n-2`$. This threshold is sharp within the class, even for triangular matrices with simple positive spectrum.

This is partial progress on the general question, whose proposed threshold is $`2n-4`$. The [diagonal dominance result](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gdn-powers/DOMINANCE.md) reaches that larger threshold for matrices that are row diagonally dominant after positive diagonal similarity and their limits. Here we obtain the lower threshold for a subclass by distinguishing simple paths of length $`n-1`$ from all shorter paths.

## Removing returns

The zero matrix is immediate. Otherwise divide by $`c=\rho(A)/2`$ to write $`A/c=I+P`$ with $`P\ge0`$ and $`\rho(P)=1`$, by Perron–Frobenius. It suffices to prove the assertion for $`I+Q`$ with $`Q`$ nonnegative and all row sums at most one, using the binomial series. Indeed for $`0<r<1`$, the vector $`v=(I-rP)^{-1}\mathbf1`$ is positive and $`rPv\le v`$. Conjugation by the diagonal matrix of $`v`$ makes $`rP`$ substochastic. Undo the similarity and take $`r\uparrow1`$ in the fixed eigenbasis of $`A`$.

Put $`m=n-1`$. Integer powers are immediate, so by multiplication it suffices to treat $`t=m-1+\theta`$ for $`0<\theta<1`$. The series
```math
                         \sum_{k\ge0}\binom tk Q^k
```
converges absolutely in the maximum row sum norm since $`|\binom tk|=O_t(k^{-1-t})`$. For the strict spectral radii used above it gives the conventional power by the scalar binomial theorem.

Fix a start and an end vertex. Each walk from one to the other has weight the product of its entries of $`Q`$. Keep its first vertex, skip to the last visit there, then keep the next vertex and continue in this fashion until the walk ends. This gives a simple path $`S=(x_0,\ldots,x_l)`$ of length $`l\le m`$, possibly zero.

Let $`V_i`$ be the set of vertices other than $`x_0,\ldots,x_{i-1}`$, and write $`Q_i=Q[V_i,V_i]`$. Recover all the walks giving $`S`$ by inserting at each $`x_i`$ an arbitrary closed walk there in $`V_i`$, including the empty walk. Later insertions cannot revisit that vertex. This is a bijection. Apart from the weight of $`S`$, the total weight at length $`l+j`$ is the coefficient $`R_j`$ in
```math
 R(z)=\prod_{i=0}^l \left[(I-zQ_i)^{-1}\right]_{x_i x_i}
     =\sum_{j\ge0}R_jz^j .
```
Every factor has constant term one and coefficients in $`[0,1]`$ because the restricted matrix is substochastic. Thus
```math
                 R_0=1,\qquad 0\le R_j\le\binom{l+j}{l}.
```
We need only paths of positive weight. Absolute convergence permits grouping by such paths.

## Shorter paths

For $`l<m`$ retain just the first, positive, contribution and bound all terms beyond degree $`m`$ in absolute value. The intervening binomial coefficients are positive. The total discarded absolute tail, divided by the path weight and $`\binom tl`$, is at most
```math
 \sum_{j>m-l}\left|\binom{t-l}{j}\right|
   =\left|\binom{t-l-1}{m-l}\right|\lt1.
```
Indeed the estimate uses $`\binom{t}{l+j}\binom{l+j}l=\binom tl\binom{t-l}j`$. For $`q=m-l\ge1`$ the exponent $`t-l=q-1+\theta`$ is positive. The alternating binomial series at one sums to zero, and the signed terms $`(-1)^j\binom{t-l}j`$ have constant sign beyond $`q`$. Summing the initial terms gives the displayed equality by Pascal's identity. The strict bound follows from the product for $`\binom{q-2+\theta}q`$, including $`q=1`$.

## Paths visiting every vertex

For $`l=m`$ the preceding absolute estimate fails. Instead let $`U`$ have the beta distribution with parameters $`1-\theta`$ and $`m+\theta`$. Its moments satisfy
```math
 \frac{\binom{t}{m+j}}{\binom tm}
   =(-1)^j\prod_{a=0}^{j-1}\frac{1-\theta+a}{m+1+a}
   =\mathbb E[(-U)^j].
```
The normalized path contribution is therefore $`\mathbb E[R(-U)]`$. The exchange with expectation is justified by absolute convergence of the grouped path series, since the same moment identity gives the absolute coefficients on removing the signs.

For $`0<u<1`$, every $`I+u Q_i`$ and every principal submatrix of it has positive determinant. Indeed the spectral radius of each corresponding restriction of $`uQ`$ is less than one, so each determinant remains nonzero along the segment from the identity. Cramer's rule now gives $`R(-u)>0`$. In fact the successive minors cancel to leave $`1/\det(I+uQ)`$ in this case. This proves the desired sign for every path.

## Sharpness

Take $`A`$ upper bidiagonal with ones just above the diagonal and successive diagonal entries $`1,1+\epsilon,\ldots,1+(n-1)\epsilon`$ for $`0<\epsilon<1/(n-1)`$. For each fixed $`n-3<t<n-2`$, the top right entry of $`A^t`$ tends to $`\binom{t}{n-1}<0`$ as $`\epsilon\downarrow0`$. Indeed in the limit the strictly upper shift is nilpotent of order $`n`$, and the Taylor expansion of $`x^t`$ at one gives this entry. Continuity follows from holomorphic functional calculus on a fixed circle about one of radius less than one for all sufficiently small $`\epsilon`$. This gives negative entries at exponents arbitrarily close to $`n-2`$ from below. ∎
