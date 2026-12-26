# A uniform gap for factors of signed five-term polynomials

Let $`P\in\mathbb Z[T]`$ have at most five nonzero coefficients, all in $`\{-1,1\}`$. Remove any initial power of $`T`$ and write $`N=\deg P`$ for the remaining exponent width. Every irreducible noncyclotomic factor $`f`$ of this normalized polynomial satisfies
```math
   \deg f\ge N/70,\qquad M(f)\ge1+\frac{31}{840000}.
```
There are at most seventy such factors counted with multiplicity. The exponents and the other factors are arbitrary. Dobrowolski’s sparse-factor inequality supplies the measure bound once the degree fraction is known. [Dobrowolski, Lemma 1](https://www.impan.pl/shop/publication/transaction/download/product/83526#page=3). [Exact constant and residue checks](verify_sparse_end_gap_bounds.gp).

## The top three exponents

Suppose the three highest exponents are $`N,N-s,N-t`$ with $`0<s<t`$. We prove $`d=\deg f\ge t/35`$. One or two terms alone have only torsion roots. Let $`f(T)=g(T^K)`$ for the largest such power of two $`K`$. The squares of the conjugates of a root $`y`$ of $`g`$ are distinct, since otherwise irreducibility and its nonzero constant coefficient make $`g(T)=g(-T)`$. We have $`e=\deg g=d/K`$ and $`y`$ is a nontorsion unit.

For any root $`x`$ of $`f`$, Fourier inversion on $`\zeta^K=1`$ applied to $`P(\zeta x)=0`$ shows that each residue class of the exponents modulo $`K`$ separately sums to zero at $`x`$. In particular $`g`$ divides the polynomial given by the exponents congruent to $`N`$, after subtracting the common residue and dividing the exponents by $`K`$. If $`K\nmid s`$, its top degree exceeds all others by at least $`t/K`$. At any exterior conjugate of $`y`$ with modulus $`R`$, the triangle inequality gives $`R^{t/K}\le3`$. Dimitrov gives $`e\log R\ge(\log2)/4`$ for some conjugate, hence $`d\ge t/35`$. [Dimitrov, Theorem 1](https://arxiv.org/abs/1912.12545).

If $`K\mid s`$, put $`m=s/K`$, $`U=t/K`$. The two highest terms of the residue polynomial differ in degree by $`m`$. The remaining at most three terms are each at least $`U`$ below the highest. Thus, for some $`\lambda\in\{-1,1\}`$ and every exterior conjugate of $`y`$,
```math
 R^{U-m}|y^m-\lambda|\le3,\qquad R^U(1-R^{-m})\le3 .
```
The second inequality gives $`U\log R\le\log(10U/m)`$. Indeed if $`m\log R\ge1`$ then $`R^U\le3/(1-e^{-1})<10`$. Otherwise $`1-R^{-m}\ge m\log R/2`$, and $`(U\log R)R^U\le6U/m`$. For $`U\le40m`$ the house bound gives $`e\ge U/35`$, using $`400^4<2^{35}`$.

For $`U\ge40m`$ one has $`|y^m|<5/4`$ on exterior conjugates, since $`(5/4)^{40}(1-4/5)>3`$. Factoring $`1-z^j`$ at $`z=\lambda`$ for $`j=2,4`$ gives
```math
 R^{U-m}|1-y^{jm}|\le3(1+5/4)(1+(5/4)^2)<32 .
```
Apply the deformed slit inequality with $`\varepsilon=4/(U+3m)`$. Its endpoint expression equals $`R^{j(U-m)/4}|1-y^{jm}|`$, bounded by 32 for exterior conjugates and by two for $`R\le1`$. Consequently
```math
 \frac{\log4}{2(e+m)}\le\frac{4\log32}{U+3m},\qquad
 e\ge\frac{U-17m}{20}\ge\frac{23U}{800}>\frac U{35}.
```
This proves the claim for the top three exponents. [Integral series and the slit inequality](factor-degrees-on-tempered-curves-and-dehn-filling-trace-fields.md#removing-conjugate-opposites).

## Passing to the larger end gap

The same bound applies at the bottom by reversing $`P`$ and $`f`$. At most five exponents occur, so the third from the bottom is at least the third from the top. The sum of their distances from the bottom and top, respectively, is at least $`N`$. At one end the distance is at least $`N/2`$, proving $`d\ge N/70`$. Dobrowolski’s Lemma 1 gives $`M(f)\ge1+0.31d/(5!N)`$, as claimed.

More generally, assume $`P`$ has at most $`L`$ nonzero coefficients, all of modulus one. The same residue argument gives $`\deg f\gg_L t`$ at either end. In the two-term case the maximum of $`R^m`$ is at most $`1+L`$, so the endpoint bound may be taken to be $`C_L=\max(2,L(2+L)(1+(1+L)^2))`$. Equation (1) of the linked proof gives $`e\ge(U+3m)\log4/(8\log C_L)-m`$, while the house bound gives $`m\le4e\log(1+L)/\log2`$. Together these imply $`e\gg_L U`$. If the residue lacks the second term, the ordinary house bound suffices. Thus along any such sequence with $`M(f)\to1`$, Dobrowolski forces $`\deg f/N\to0`$. Both the bottom three exponents and the top three exponents must lie in intervals of width $`O_L(\deg f)=o(N)`$.
