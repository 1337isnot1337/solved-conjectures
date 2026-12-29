# Which moving integral-Mahler polynomials force almost all binary words apart?

For independent uniform binary words $`B,B'`$ of length $`m`$ set $`W(T)=\sum_{i=0}^{m-1}(B_i-B_i')T^i`$. For a prime $`p`$ and $`x\in\mathbb F_p^\times`$, write $`u_m(x)=\Pr(W(x)=0)`$, $`E_m(x)=-\ln u_m(x)`$, $`Q=\ln p`$ and $`n=\lceil\log_2p\rceil`$. Fix an integer $`J\ge2`$. Allow the integer polynomial $`C`$ to depend on both $`p`$ and $`x`$, subject to $`\deg C\le D`$ and its **multiplicative** Mahler measure being an integer in $`[1,J]`$. Delete its content, its initial power of $`T`$ and its cyclotomic factors to obtain $`C_0`$. We consider roots $`C_0(x)=0\bmod p`$. This includes every root $`C(x)=0`$ of order greater than $`2D^2`$ when $`p>J`$: a root contributed by $`\Phi_l`$ has order dividing $`l`$, and $`\varphi(l)\ge\sqrt{l/2}`$. In particular the distinction disappears for orders above $`\sqrt p`$ and degrees polynomial in $`n`$.

## A collision bound uniform in the choice of polynomial

For fixed $`J`$ and integer $`a\ge2`$ there is a density-one set of primes on which, simultaneously for all $`1\le D,m\le n^a`$ and all such roots,
```math
 \begin{gathered}
 0\le u_m(x)-2^{-m}\le p^{-1}\exp[K_J(D)+B_{J,a}\ln(2n)],
 \\ K_J(D)=A_J(D+1)^{2/3}\ln^{4/3}(2D+2).
 \tag{1}
 \end{gathered}
```
In particular $`E_m(x)`$ differs from $`\min(m\ln2,Q)`$ by at most $`K_J(D)+B_{J,a}\ln(2n)+\ln2`$. At the original width, $`D=o(Q^{3/2}/(\ln Q)^2)`$ gives $`E_n(x)=(1-o(1))Q`$. A deficit $`E_n(x)\le(1-\eta)Q`$ at fixed $`\eta>0`$ therefore forces **every** such certificate to have degree $`\gg_{J,\eta}Q^{3/2}/(\ln Q)^2`$. For example, at degrees $`D=O(n)`$ the entropy deficit is at most $`O_J(n^{2/3}\ln^{4/3}(2n))`$, with a constant also depending on the degree multiplier.

The same estimate describes recovery of the individual binary word. Put $`L=K_J(D)+B_{J,a}\ln(2n)`$. If $`m\ln2\le Q-L-s`$, the proportion of words whose endpoint also belongs to a different word is at most $`e^{-s}`$. Indeed the number of such words is at most the number of ordered distinct colliding pairs, which is $`4^m(u_m-2^{-m})`$. If $`m\ln2\ge Q+s`$, even an optimal decoder from that endpoint succeeds with probability at most $`p2^{-m}\le e^{-s}`$.

To prove (1), first observe that no nonzero signed difference has a noncyclotomic factor in common with $`C_0`$ over the rationals. Write $`C(T)=b\prod_i(T-\beta_i)`$. The product of its exterior roots, counted with multiplicity, is rational: its absolute value is $`M(C)/|b|`$, and complex conjugation fixes this product. Every Galois automorphism therefore preserves the exterior multiset. Indeed among selections with its cardinality the exterior multiset uniquely maximizes the product of the absolute values. An irreducible unit factor cannot have any exterior conjugate, since then all its conjugates would be exterior, contrary to its norm. Kronecker's theorem makes such a factor cyclotomic. On the other hand, stripping the initial monomial and leading sign from a nonzero signed difference gives a monic polynomial $`W^\sharp`$ with constant coefficient $`\pm1`$. This argument allows nonmonic noncyclotomic irreducibles with all roots on the unit circle, for instance $`2T^2+T+2`$. The classification by irreducible factor is also given by Dubickas. [Dubickas, Proposition 1.5](https://nyjm.albany.edu/j/2024/30-37p.pdf#page=4)

For $`W\ne0`$ the resultant $`R=\mathop{\mathrm{Res}}(W^\sharp,C_0)`$ is thus a nonzero integer. The product over the roots of $`C_0`$, including its leading coefficient, gives
```math
 \ln |R| \le D\ln m+(m-1)\ln J .                                      \tag{2}
```
At each prime the number of distinct common residue roots is at most $`v_p(R)`$. Indeed multiplication by $`C_0`$ on $`\mathbb Z[T]/(W^\sharp)`$ has determinant $`R`$, and evaluation at the distinct common roots gives independent functionals killing its image modulo $`p`$. Integral row and column reduction now gives the claimed valuation. A monomial difference has no nonzero residue root. Averaging over the actual word differences, and subtracting their all-zero probability, gives for every fixed $`C`$ and $`n\ge2`$
```math
 \sum_{\substack{2^{n-1}\lt p\lt 2^n\\x\in\mathbb F_p^\times,\ C_0(x)=0}}
 \bigl(u_m(x)-2^{-m}\bigr)
 \le\frac{D\ln m+(m-1)\ln J}{(n-1)\ln2}.                              \tag{3}
```
Multiplicity or coincident roots in a reduction do not require a separability assumption.

For each fixed positive integer $`j`$, Dubickas bounds the number of integer polynomials of degree $`d`$ and Mahler measure *equal to* $`j`$ by $`\exp[11(jd)^{2/3}\ln^{4/3}(jd)]`$ for all sufficiently large $`d`$. The finitely many initial degrees have bounded coefficients. Summing over $`j\le J`$ and $`d\le D`$ gives the bound $`\exp K_J(D)`$ for the present catalogue. For each $`D,m\le n^a`$, sum (3) over that catalogue. Each violating prime contributes at least $`2^{-n}\exp[K_J(D)+B_{J,a}\ln(2n)]`$. The right hand side of (3) is polynomial in $`n`$ uniformly over these parameters, so the union over the at most $`n^{2a}`$ choices leaves $`O_{J,a}(2^n/n^3)`$ exceptional primes in the dyad upon increasing $`B_{J,a}`$. This proves (1). [Dubickas, Theorem 1.1](https://nyjm.albany.edu/j/2024/30-37p.pdf#page=3)

## What holds at each reducing prime

For every prime, (2) gives an injective binary prefix whenever $`1\le t\le n`$ and $`D\ln t+(t-1)\ln J<Q`$. A collision between two different prefix words would have $`p\mid R`$. Conditioning on all later bits preserves the resulting upper bound $`2^{-t}`$ for every atom of the word sum, so $`E_n(x)\ge t\ln2`$. In particular
```math
 E_n(x)\ge \frac{\ln2}{\ln J}(Q-D\ln n)-\ln2 .                         \tag{4}
```
Thus for integer Mahler measure two and $`D=o(Q/\ln Q)`$, the entropy is $`(1-o(1))Q`$ at every reducing prime and every indicated residue root.

There is also a short signed return with controlled inverse roots for a subclass at measure two. Suppose $`C`$ is monic of degree $`d`$, all of its roots are strictly outside the unit circle, $`|C(0)|=2`$, and its other coefficients have absolute value at most one. At any nonzero root $`x\bmod p`$ for any odd prime, there is a nonzero signed return of width at most $`2n+d`$ whose only complex nonzero inverse pairs are roots of unity. Here an inverse pair means that the signed return vanishes at both $`z`$ and $`1/z`$. [Definition of the signed return test](one-signed-return-and-its-reversal-at-a-high-order-multiplier.md)

Put $`b=2n-1+d`$. Among the $`2^n>p`$ palindromic binary polynomials $`\sum_{i<n}B_i(T^i+T^{b-i})`$ two agree at $`x`$. Their nonzero signed difference $`U`$ obeys $`U(T)=T^bU(1/T)`$. Let $`j`$ be its largest occupied left-hand index. The next $`d`$ digits are zero because $`b-j\ge j+d+1`$. Choose the sign in $`F=U\pm T^j C`$ to flip its digit at $`j`$ using the constant coefficient of magnitude two. All other changes occupy those zero sites, so $`F`$ is a nonzero signed return. A common nonzero root of $`F(T)`$ and $`F(1/T)`$ satisfies $`C(z)=z^{b-2j-d}C^*(z)`$, with $`C^*(T)=T^d C(1/T)`$ and $`b-2j-d\ge1`$. For $`|z|>1`$ each exterior root $`\beta`$ satisfies $`|z-\beta|<|1-\overline\beta z|`$. Multiplying over the conjugation-stable roots rules out such a common root. After removing any initial zeros from $`F`$, every remaining root is an algebraic unit; an inverse pair at a nontorsion unit would also give a common root outside the circle by conjugation and Kronecker's theorem. This proves the asserted width.

## How soon a power can reach a rational of small height

For $`x\ne0,1,-1`$, define $`\mathcal C(p,x)`$ as the minimum of $`k\max(|a|,|b|)`$ over integers $`k\ge1`$ and coprime nonzero integers $`a,b`$ with $`p\nmid b`$ and $`x^k=a/b\bmod p`$, excluding the two residues $`x^k=\pm1`$. On a density-one set of primes, simultaneously for every such $`x`$,
```math
 u_n(x)-2^{-n}\le n^{C_1}\frac{\mathcal C(p,x)^2}{p},
 \qquad \mathcal C(p,x)\le\lceil\sqrt p\rceil .                      \tag{5}
```
Here $`C_1`$ is absolute. This prime set can be intersected with the one in (1). Consequently any sequence of these primes and marks satisfying $`E_n(x)=o(Q)`$ has $`\ln\mathcal C(p,x)=(1/2+o(1))Q`$. In particular, for fixed $`\eta,\rho\ge0`$ with $`\eta+\rho<1/2`$, no such slow sequence can eventually hit a rational of height at most $`p^\rho`$ at any exponent at most $`p^\eta`$, except for the excluded residues. The same conclusion for any fixed rational such as 2 holds for every $`\eta<1/2`$.

For the upper bound on the minimum, place the $`\lceil\sqrt p\rceil+1`$ residues $`jx\bmod p`$, starting at zero, in $`\lceil\sqrt p\rceil`$ intervals of length $`p/\lceil\sqrt p\rceil`$. Two in the same interval give $`a/b=x\bmod p`$ with both absolute values at most $`\lceil\sqrt p\rceil`$. Reducing the fraction preserves this congruence. Thus it suffices to sieve dyadic intervals $`K\le k<2K`$ and $`A\le\max(|a|,|b|)<2A`$ with $`K,A\le 2^{n/2}+1`$, which allows both ranges to grow with the prime. Each block contains $`O(KA^2)`$ binomials $`bT^k-a`$. They have no algebraic unit roots when $`|a|\ne|b|`$, since a rational algebraic unit is $`\pm1`$. Their Mahler measures are at most $`2A`$. Applied separately to each binomial, the charge in (3) at width $`n`$ is at most $`[2K\ln n+(n-1)\ln(2A)]/[(n-1)\ln2]`$. The total charge over the block is therefore $`O(n(KA)^2)`$. For a violating mark with a minimizing representative in this block, the excess collision probability exceeds $`2^{-n}n^{C_1}(KA)^2`$. Summing over $`O(n^2)`$ blocks excludes $`O(2^n/n^3)`$ primes in the dyad for sufficiently large $`C_1`$. This proves (5); the exceptional primes may depend on the dyad, while the conclusion covers all choices of rational representative and exponent at each retained prime.

At every prime, the number of marks with $`\mathcal C(p,x)\le Y`$ is $`O(Y^2\ln(2Y))`$ for $`Y\ge1`$. For each $`k\le Y`$, the $`O((Y/k)^2)`$ possible ratios give at most $`k`$ roots each. Hence almost every multiplier also has $`\ln\mathcal C(p,x)=(1/2+o(1))Q`$ in the sense of convergence in proportion, independently of its collision probability. The extremal score in (5) is a necessary restriction on slow marks.
