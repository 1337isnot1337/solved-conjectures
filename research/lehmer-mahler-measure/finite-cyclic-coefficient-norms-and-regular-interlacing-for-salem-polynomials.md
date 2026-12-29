# Finite cyclic coefficient norms and regular interlacing for Salem polynomials

Let $`P\in\mathbb Z[X]`$ have degree $`n`$. For $`q\ge2`$, form the mean on all $`q`$-th roots of unity
```math
 A_q(P)=\frac1q\sum_{j=0}^{q-1}|P(e^{2\pi i j/q})|.
```
If $`q=O(n)`$, the excess degree $`(n-q)_+`$ is bounded and $`A_q(P)`$ is bounded, then $`P`$ has an **integral multiple of degree $`O(n)`$ with boundedly many terms**. The number of terms gives an upper bound for its coefficient-correlation cost, regardless of coefficient heights. A sequence of irreducible nontorsion polynomials with logarithmic Mahler measure tending to zero must therefore have $`A_q(P)\to\infty`$ throughout this range of periods.

For a Salem polynomial of degree $`q+2`$, bounded measure and interlacing of its compact conjugates with **any rotated regular $`q`$-gon** imply this certificate at the native period $`q`$. The interlacing permits each compact conjugate to occupy its entire cell, with arbitrary variation between cells. For this special interlacing the Mahler gap itself also follows from a monic integral trace interlacer. The finite cyclic argument supplies the bounded-support multiple and applies without interlacing whenever the sampled mean is bounded.

## A multiple from the finite-group idempotent theorem

Write $`S`$ for the unique representative of $`P\bmod(X^q-1)`$ of degree less than $`q`$. Its coefficients, read on $`\mathbb Z/q\mathbb Z`$, are integers. Their Fourier algebra norm is exactly $`A_q(P)`$ by finite Fourier inversion. Sanders' quantitative idempotent theorem, refining the result of Green and Sanders, gives
```math
  [X^j]S=\sum_{\nu=1}^K\epsilon_\nu\mathbf{1}_{j\equiv a_\nu\bmod m_\nu},
  \qquad \epsilon_\nu\in\{-1,1\},\quad m_\nu\mid q,\quad 0\le a_\nu\lt m_\nu ,
```
where $`K`$ depends only on $`A_q(P)`$. One can take $`K\le\exp(A_q(P)^{4+o(1)})`$ as the norm grows. The zero folded function uses an empty sum. [Sanders, *Bounds in Cohen's idempotent theorem*](https://arxiv.org/abs/1610.07092) · [Green and Sanders, original quantitative theorem](https://annals.math.princeton.edu/wp-content/uploads/annals-v168-n3-p09.pdf).

Let $`D=\prod_{\nu=1}^K(1-X^{m_\nu})`$. Each coset polynomial is $`X^{a_\nu}(1-X^q)/(1-X^{m_\nu})`$. Thus $`DS`$ has at most $`K2^K`$ terms. With $`P=S+(X^q-1)W`$, the polynomial $`W`$ has at most $`w=1+(n-q)_+`$ terms. The nonzero integral multiple $`Q=DP`$ satisfies
```math
 \deg Q\le n+Kq,\qquad \#\mathop{\mathrm{supp}}Q\le (K+2w)2^K .
 \tag{1}
```
Coefficient heights of the wrap term $`W`$ never enter. Its number of terms can replace $`w`$ if known. For a polynomial with $`r`$ terms, Cauchy–Schwarz gives $`\ell(QQ^\dagger)/\|Q\|_2^2\le\ell(Q)^2/\|Q\|_2^2\le r`$, where $`Q^\dagger(X)=\overline{Q(1/\bar X)}`$ and $`\ell`$ denotes coefficient length. The same construction preserves the Mahler measure since $`M(D)=1`$. It consequently gives a gap for the entire polynomial when the term bound is fixed, even with cyclotomic factors. [Dobrowolski's fixed-term theorem](https://www.impan.pl/shop/publication/transaction/download/product/83526).

For inputs with no zero or root-of-unity root, put $`h=\log M(P)>0`$. The coefficient-ratio inequality $`h\ge n/(64\deg Q\,r^2)`$ applied to (1) shows, uniformly for $`q\le Bn`$ with fixed $`B`$,
```math
 \log(1/h)\le 2\log(1+w)+O_B(1+K).
 \tag{2}
```
For instance if $`w\le h^{-1/2+\eta}`$ for a fixed $`\eta>0`$, then along any sequence with $`h\to0`$ the means at **all** corresponding periods obey
```math
                    A_q(P)\ge\big(\log\log(1/h)\big)^{1/4-o(1)} .
```
For prime $`q`$, only the entire group and singletons occur. The single multiplier $`1-X`$ clears the whole-group part, leaving at most $`2+2K+4w`$ terms in $`(1-X)P`$. In particular for bounded $`w`$, or $`w\le h^{-1/2+\eta}`$, this improves the right hand side to $`(\log(1/h))^{1/4-o(1)}`$. Bounds involving prime periods apply whenever the chosen interval contains such a prime. [Coefficient-ratio inequality, (1)](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md).

## The native grid of a Salem polynomial

Let $`P=(X-\lambda)(X-\lambda^{-1})C`$, where $`\lambda>1`$ is Salem, $`q=\deg C`$ is even and all compact roots are simple. If a rotated regular grid interlaces them, start in the gap of the compact roots about angle zero and choose the representative $`\theta`$ of the first grid point there, in turns centered at zero. The reflected grid also interlaces: its first point in the same gap is $`-\theta`$ on this lift. Order the remaining gaps consecutively. In the $`j`$-th lifted gap lie both $`\theta+j/q`$ and $`-\theta+j/q`$, since the compact roots are conjugation invariant. The midpoint $`j/q`$ is in that gap. Closed interlacing gives the same conclusion by closed intervals, or by displacing the conjugate pairs an arbitrarily small distance into their assigned intervals before taking the limit. In the resulting grid a Salem root cannot coincide with a grid point, since it is conjugate to $`\lambda`$.

Write $`\zeta_j=e^{2\pi i j/q}`$. The real function $`e^{-i q\theta/2}C(e^{i\theta})`$ changes sign between consecutive native grid points. Since $`\zeta_j^{q/2}=(-1)^j`$ and $`C(1)>0`$, it follows that $`C(\zeta_j)>0`$ at all of them. The constant and leading coefficients of $`C`$ are both one. Hence
```math
 \frac1q\sum_j C(\zeta_j)=2,\qquad
 A_q(P)\le2(2+\lambda+\lambda^{-1}).                              \tag{3}
```
Equations (1) and (3) prove the bounded-support linear-degree assertion for bounded $`\lambda`$. More generally the same argument works for any monic integral polynomial whose reciprocal compact part interlaces this grid and which has at most a fixed number $`k`$ of other roots, with bounded total Mahler measure. Indeed the supremum of the other factors on the circle is at most $`2^k M(P)`$. Repeated off-circle roots are allowed.

The sign criterion also measures failure of interlacing. Without any angular restriction the same mean identity for $`C`$ holds, and
```math
 A_q(P)\le(2+\lambda+\lambda^{-1})
       \left(2+\frac2q\sum_{j:C(\zeta_j)<0}|C(\zeta_j)|\right).
 \tag{4}
```
Thus on a hypothetical sequence with $`\lambda\to1`$ the **normalized total of the negative samples** of the compact product diverges at least as $`(\log\log(1/h))^{1/4-o(1)}`$, where $`h=\log\lambda`$. This permits arbitrarily irregular compact roots. Proving that this mass remains bounded would settle the Salem gap.

## Recovering shorter consecutive periods

Let $`r=\lfloor n/q\rfloor+1`$ and assume that the means at the $`r`$ periods $`q,q+1,\ldots,q+r-1`$ are at most $`M`$. Write $`K\ge1`$ for the corresponding coset bound at norm $`M`$. There is an integral multiple $`Q`$ with
```math
 \begin{split}
 \deg Q&\le n+O(r^3)+rK(q+r),
 \\ \#\mathop{\mathrm{supp}}Q&\ll (1+r)^7(K+1)2^{rK}.
 \end{split}                                                        \tag{5}
```
In particular, if $`2\le q\le n`$ and $`r^3\le n`$, then
```math
                         \log(1/h)\ll rK+\log(2r)                     \tag{6}
```
for input polynomials without root-of-unity or zero roots. For each fixed $`\delta>0`$ at least one of every $`\lfloor n/q\rfloor+1`$ consecutive periods starting at $`\delta n\le q\le n`$ therefore has mean at least $`(\log\log(1/h))^{1/4-o(1)}`$ as $`h\to0`$. The maximum mean still diverges when $`q\le n`$ and $`n/q=o(\log(1/h))`$. Indeed Dobrowolski's estimate implies $`(\log(1/h))^3=o(n)`$ if $`h\to0`$, by applying the bound to any nontorsion irreducible factor. These statements hold in every reciprocal signature. [Dobrowolski–Voutier degree bound](https://doi.org/10.4064/aa-74-1-81-95).

Split the native coefficients into polynomials $`U_j`$ of degree less than $`q`$, so that $`P=\sum_{j=0}^{r-1}X^{jq}U_j`$. For each $`0\le i<r`$, put $`S_i=P\bmod(X^{q+i}-1)`$ in its degree-less-than-$`q+i`$ representation. Then
```math
                \sum_{j=0}^{r-1}X^{-ij}U_j
                   =S_i+(X^{q+i}-1)V_i .
```
The Laurent quotient $`V_i`$ is supported in $`[-i(r-1),-1]`$: the expression on the left has minimum exponent at least $`-i(r-1)`$ and maximum less than $`q+i`$. The matrix of this system is Vandermonde on the distinct monomials $`X^{-i}`$. Its determinant is a signed Laurent monomial times a product of binomials $`1-X^m`$ with positive $`m`$. Its determinant and every entry of its adjugate have exponents in $`[-r(r-1)^2,0]`$, from their permutation expansions.

Clear all coset denominators of the $`S_i`$ by a single product $`D`$ of at most $`rK`$ binomials. Each $`DS_i`$ has at most $`2K2^{rK}`$ terms and each $`D(X^{q+i}-1)V_i`$ at most $`2r^2 2^{rK}`$. Multiplication of the system by the adjugate, followed by recombination of the $`U_j`$, gives (5) after clearing the determinant's monomial using a shift. In particular the integer coefficients of the $`V_i`$ may have any height. The degree-ratio bound and the support estimate imply (6), since $`rK(q+r)/n\ll K(1+r^2/n)`$ for $`q\le n`$. Different choices of nearby periods yield related reconstruction and density estimates. [Reconstruction from several folded grids](sparse-multiples-from-several-folded-frequency-grids.md).

## A bound that permits crossing the native cell boundaries

Order the compact angles in turns in $`(0,1)`$ and write them as $`(i+1/2+v_i)/q`$ for $`0\le i<q`$. In fact the proof allows any conjugation-symmetric assignment of the labels. Put
```math
  \epsilon_i=(|v_i|-1/2)_+,\qquad
  H=\max_{0\le j\lt q}\sum_{i=0}^{q-1}
              \frac{\epsilon_i}{1+\mathop{\mathrm{dist}}_q(i,j)},
```
where $`\mathop{\mathrm{dist}}_q`$ is cyclic distance in integer steps. There is an absolute constant $`C_0`$ such that
```math
              A_q(P)\le2(2+\lambda+\lambda^{-1})\exp(C_0 H).         \tag{7}
```
Consequently bounded $`H`$ suffices for a bounded-cost integral certificate of linear degree at bounded Salem measure, even with an unbounded number of failed cells. In particular, if all deviations beyond the cell edges are at most $`\eta`$ grid steps, then $`H\ll\eta\log(2q)`$. An overshoot of $`O(1/\log q)`$ grid steps is allowed at every site. More generally, bounded overshoots are allowed on a set whose intersection with every interval of $`m`$ labels has size $`O(m^\gamma)`$ for any fixed $`\gamma<1`$. Summation over dyadic distance shells bounds $`H`$ in that case.

To prove (7), keep the sites in their own cells. If $`0<\epsilon_i\le1/4`$, reflect the site back into its cell across the crossed boundary. If $`\epsilon_i>1/4`$, put it at the cell center instead. These replacements respect complex conjugation. Call the new compact product $`C'`$. Each root moves by at most $`3\epsilon_i/q`$ turns. A grid point at cyclic index distance $`k\ge2`$ from the label has reference chord at least $`c k/q`$, so its original chord is at most the reference chord times $`1+C_0\epsilon_i/(1+k)`$. At the two boundaries of a cell, a small reflection exactly preserves distance to the crossed boundary, and the other reference distance is at least $`c/q`$. Moving a site all the way to the center likewise leaves both reference distances at least $`c/q`$. All other nearby grid points obey the same estimate, with a larger absolute constant. If a site had stayed exactly on a grid point the product there would vanish also; for a Salem polynomial this cannot occur. Multiplying the estimates gives
```math
 |C(\zeta_j)|\le C'(\zeta_j)
         \exp\!\left(C_0\sum_i\frac{\epsilon_i}{1+\mathop{\mathrm{dist}}_q(i,j)}\right).
```
One can retain the product of $`1+C_0\epsilon_i/(1+\mathop{\mathrm{dist}}_q(i,j))`$ for a sharper bound on large isolated oversteps. The reference values are nonnegative and have mean two by (3), proving (7). In particular every hypothetical near-one Salem sequence must satisfy $`H\gg\log\log\log(1/h)`$ eventually, by (2), even without any prior bound on the displacements.

For comparison, in the strict native-grid case divide $`X^q-1`$ by $`X^2-1`$ and pass to its monic reciprocal trace polynomial. Its $`q/2-1`$ traces interlace the $`q/2`$ compact traces of $`P`$. Appending the trace root $`2`$ supplies a monic integral interlacer for the entire Salem trace polynomial, including its one root above two. More general published constructions represent every Salem number by interlacing quotients, and allow polynomial data beyond a single regular grid. They do not assert native-grid interlacing of every Salem polynomial. [Trace interlacer and its integral cost](interlacers-and-the-exact-cyclic-denominator-of-a-crossing.md) · [McKee and Smyth, *Salem numbers and Pisot numbers via interlacing*](https://arxiv.org/abs/1008.0731).

The [exact verifier](verify_native_cyclic_correlation_certificates.gp) reconstructs the Laurent blocks and checks native Salem samples on the whole group.
