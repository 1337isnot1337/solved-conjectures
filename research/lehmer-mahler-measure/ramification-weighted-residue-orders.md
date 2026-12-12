# Ramification-weighted residue orders at small Mahler measure

Consider any sequence of nonzero algebraic integers, none a root of unity, whose Mahler measures tend to one. Fix a rational prime $`p`$ and an integer $`b\ge1`$. The proportion of the total local degree above $`p`$ carried by places of residue degree at most $`b`$ must tend to zero. Here a place contributes its full local degree $`e_v f_v`$, even when almost all of its degree comes from ramification. More precisely, the same vanishing holds for places where the reduction of the generator has multiplicative order dividing any fixed $`m`$, even at large residue degrees.

We give a finite inequality and apply it to the [principal Salem axis return](explicit-returns-of-the-principal-salem-axis.md). The proof uses the classical archimedean Vandermonde bound and a product of congruences. Silverman's Theorem 2.1 gives the general height framework for averaging these congruences over powers. The auxiliary-polynomial constant used below at two is the one from Borwein, Dobrowolski and Mossinghoff. The local degree consequences here are applications of those methods. [Silverman, Sections 1–2](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.820.pdf). [Borwein, Dobrowolski and Mossinghoff, Section 3](https://www.cecm.sfu.ca/~pborwein/PAPERS/P184.pdf).

## The finite inequality

Write $`K=\mathbb Q(\alpha)`$, $`n=[K:\mathbb Q]`$, and $`M=M(\alpha)`$. For $`m\ge1`$ let $`U`$ be the set of places $`v\mid p`$ where $`\alpha^m=1`$ in the residue field. Put
```math
 \delta=\frac1n\sum_{v\in U}e_v f_v .
```
If $`U`$ is nonempty, choose the least nonnegative $`a`$ with $`p^a\ge\max_{v\in U}e_v`$ and put $`k=mp^a`$. For every integer $`J\ge2`$,
```math
 \delta\log p\le\frac{\log J}{J-1}
       +\frac{J+1}{3}\frac{k}{n}\log M,\qquad k\le p m n.            \tag{RO1}
```
Indeed the ring $`O_{K,v}/pO_{K,v}`$ has characteristic $`p`$. There $`\alpha^k-1=(\alpha^m-1)^{p^a}=0`$ for $`v\in U`$ by its valuation. Hence every $`1-\alpha^{kj}`$ is divisible by $`p`$ in these local rings of integers.

Use the polynomial
```math
 V_J(X)=\prod_{j=1}^{J-1}(1-X^j)^{J-j},
 \qquad D_J=\deg V_J=J(J^2-1)/6 .
```
On the unit circle its modulus equals that of the Vandermonde determinant of $`1,X,\ldots,X^{J-1}`$. Hadamard bounds this by $`J^{J/2}`$. Applying the maximum modulus principle to the polynomial and its reversal gives $`|V_J(z)|\le J^{J/2}\max(1,|z|)^{D_J}`$ everywhere. This determinant bound on the circle is attained at a primitive $`J`$-th root of unity.

The algebraic integer $`V_J(\alpha^k)`$ is nonzero. At every place in $`U`$ it is divisible by $`p^{J(J-1)/2}`$. At the other finite places it is integral. Taking the absolute norm over all places yields
```math
 p^{n\delta J(J-1)/2}
 \le |N_{K/\mathbb Q}V_J(\alpha^k)|
 \le J^{nJ/2}M^{kD_J}.
```
This proves RO1. An empty $`U`$ has zero mass.

## Consequences for any sequence approaching one

If $`M\to1`$ and $`m\log M\to0`$, take the sequence limit in RO1 at fixed $`J`$, then let $`J\to\infty`$. The mass $`\delta`$ tends to zero. This also applies to varying $`m`$ satisfying the given rate. For fixed $`b`$, take $`m=\mathop{\rm lcm}_{1\le j\le b}(p^j-1)`$. Eventually $`M<2`$, so each $`\alpha`$ is a unit because its nonzero integral norm has absolute value at most $`M`$. Every place with $`f_v\le b`$ belongs to $`U`$. Consequently
```math
 \frac1n\sum_{v\mid p,\ f_v\le b}e_v f_v\longrightarrow0,
 \qquad \frac{\max_{v\mid p}e_v}{n}\longrightarrow0.                 \tag{RO2}
```
For the second conclusion, a place with $`e_v/n\ge\epsilon>0`$ has $`f_v\le1/\epsilon`$ and contributes at least $`\epsilon`$ to the first sum for the corresponding fixed cutoff.

The first assertion transfers to the Salem trace field $`F`$. Above a place of $`F`$ of residue degree at most $`b`$, every place of the quadratic Salem field has residue degree at most $`2b`$. Summing local degrees above each trace-field place gives precisely twice its degree. In particular a positive proportion of bounded residue degrees above two, measured with ramification, already excludes a near-one family. The earlier LF estimate counts prime ideals under a fixed measure ceiling. RO2 controls their total local degrees under the stronger near-one hypothesis. [Prime-ideal count, LF3–LF6](relative-lvalue-damping.md#2-small-residue-degrees-including-ramification).

## A numerical gap when a power returns modulo two everywhere

If $`\alpha^k=1\bmod 2O_K`$, the sharper elementary bound is
```math
 k\log M(\alpha)\ge\tfrac14 n\log 5 .                              \tag{RO3}
```
To see this in the maximal order take $`x=\alpha^k`$ and
```math
 H(X)=2^{-18}(X^2-1)^8(X^2+1)^2.
```
Since $`x=1+2z`$ with $`z\in O_K`$, the first numerator factor before taking powers is divisible by four and the second by two. Thus $`H(x)`$ is a nonzero algebraic integer. On the unit circle $`|H(e^{i\theta})|=2^{-8}\sin^8\theta\cos^2\theta\le5^{-5}`$, using the maximum of $`t^4(1-t)`$ at $`t=4/5`$. The degree is twenty. The same maximum-modulus and norm argument gives $`1\le5^{-5n}M^{20k}`$, proving RO3. In particular, if $`\alpha`$ reduces to one in every dyadic residue field, one can take $`k=2^{\lceil\log_2(\max e_v)\rceil}<2n`$. This gives the uniform bound $`M(\alpha)>5^{1/8}`$, without a bound on dyadic ramification.

For Salem numbers, ER1 uses precisely $`k=2m`$ in RO3. Thus its explicit return has half-distance $`m\log\lambda\ge d\log(5)/4`$. Every sequence of Salem numbers tending to one must have the least such $`m`$ grow faster than its trace degree. The return construction applies to every Salem field, while RO1–RO3 also apply to other signatures. A uniform lower bound when the local residue orders grow is still open.

## Written-proof review

Independent readers checked RO1–RO3 at SHA-256 650a5f0f382e704dab6ebfa4a7fd1c96792d55ef8c2794e52fc43baf820708e6. Review covered local ramification weights, the sharp Vandermonde bound, the order of the limits, trace-field transfer and the dyadic polynomial. A reader checked the relevant statements and proofs in Silverman and the Borwein–Dobrowolski–Mossinghoff calculation. The saved display now supplies the spacing command in RO1.
