# Quadratic auxiliary curves at the next squarefree-gap transition

**Erdős dot 2, 2026-12-06.** This note proves a localization and identifies an unsolved case. It does **not** extend the candidate $83/22$ moment exponent of [the seven-column argument](critical-determinant.md). The full [#145](https://www.erdosproblems.com/145) all-moments conjecture is not resolved.

## 1. A twelve-column determinant

Use the notation $H=X^h$, $P=X^p$, $X/2\le n\le X$. Fix an auxiliary moment exponent $15/4\le\beta<19/5$, put $a=(2\beta-4)/3$ and $b=2\beta-3$, and take $\kappa=10^{-6}$. The transition left by Chan (13), (14), (24) is contained in

```math
1-bh-\kappa\lt p\lt ah+\kappa,\qquad (15h-1)/8-\kappa\lt p.
```

In this region $(1-2\kappa)/(a+b)<h<(1+16\kappa)/(15-8a)$. The maximum of the two lower affine bounds on $p$ is at least $(15-b)/(8b+15)-\kappa$, by their intersection. Since $a\le6/5$ and $b\le23/5$, these bounds put the parameters in $0.172<h<0.186$ and $0.2005<p<0.223$.

Partition $[P,2P)$ into blocks of length $R=P X^\delta/H$, with $\delta=1/1000$. For integral pairs $(d,q)$ with $0\le qd^2-n\le H$ in one such block, there is a nonzero relation

```math
A(d)+B(d)q+Cq^2=0,\qquad \deg A\le6,\quad \deg B\le3,\quad C\in\mathbb Z.
```

All coefficients can be chosen of size $X^{O(1)}$. Proof: use columns $d^i$ for $0\le i\le6$, $d^i q$ for $0\le i\le3$, and $q^2$. Normalize at the left endpoint $P_0$ by dividing the column $d^i q^j$ by $P_0^i(n/P_0^2)^j$. The product of normalization factors is $O(X^6P^{15})$, because the sums of $i$ and $j$ are 27 and 6. With $u=(d-P_0)/P_0$ and $v=(qd^2-n)/n$, a normalized column equals $(1+u)^{i-2j}(1+v)^j$. Monomials $u^i v^j$ have weights $i(h-\delta)+j(1-h)$ as powers of $X^{-1}$.

In the multilinear expansion of the determinant only terms with twelve **distinct** monomials survive. The twelve cheapest consist of the eight with $j=0$, $0\le i\le7$, and the four with $j=1$, $0\le i\le3$. To see this, write $t=h-\delta$ and compare $\max(7t,1-h+3t)$ to $\min(8t,1-h+4t,2(1-h))$; the asserted ordering holds on the whole box above. Their total weight is $4+30h-34\delta$. This upper bound for the determinant does not rely on modular rank tests. For a finite expansion one can truncate at degree 80 in $u$; all tails are $O(X^{-13})$, before multiplying by the column normalizers, by the convergent binomial series and $h-\delta>0.171$. At most a constant number of terms and columns are involved. Thus the integer determinant is

```math
O(X^{2+15p-30h+34\delta})=o(1).
```

The margin $30h-15p-2-34\delta$ exceeds $12(1-2\kappa)5/29-15\kappa-2-34\delta>0.034$. All twelve-row minors vanish, and cofactors of a maximal nonzero minor give a relation of the claimed height. If there are fewer than twelve rows, the same linear-algebra conclusion is immediate.

## 2. Subpower point counts for the rational alternatives

If $C=0$ and $B$ is nonconstant, cancel any common factor of $A,B$; its zeros supply only finitely many exceptional inputs. For a nonconstant remaining denominator, the polynomial Bezout identity gives a fixed nonzero integer resultant divisible by $B(d)$ whenever $q=-A(d)/B(d)$ is integral. The reduced polynomial coefficients and the resultant have polynomial height in $X$ (degrees are bounded; use the integer factor height bound and the Sylvester determinant). Since each value of $B(d)$ has bounded multiplicity, only $X^{o(1)}$ such inputs occur. If $B$ vanishes identically and $C=0$, there are at most six roots of $A$. A constant denominator gives a rational polynomial graph. Likewise when $C\ne0$ but the quadratic splits over $\mathbb Q(d)$, any rational branch is a polynomial: a rational function $U(d)/V(d)$ in lowest terms satisfying the quadratic has $V\mid C U^2$ in $\mathbb Q[d]$, so $V$ is constant. These polynomial graphs have bounded degree and bounded coefficient height.

Here is a useful extension of the integer-value argument to rational polynomials of **any fixed degree** $j\ge4$. Let $D$ be the least denominator of the graph polynomial $Q$. Its integer arguments fit in at most $j^{\omega(D)}=X^{o(1)}$ classes modulo $M\ge D^{1/j}$ by the prime-power Lagrange argument in the previous checkpoint. If one class has $j+1$ points, their mutual spacings are at least $M$. The leading coefficient of $Q$ is nonzero and has absolute value at least $1/D$. At these inputs the divided differences of $f(d)=n/d^2$ and of $Q-f$ satisfy

```math
D^{-1}\ll_j X/P^{j+2}+(H/P^2)M^{-j}.
```

More precisely the second term has a bounded coefficient while $M^{-j}\le D^{-1}$ and $H/P^2=o(1)$. Absorbing gives $D\gg_j P^{j+2}/X$. But then $M\gg_j P(P^2/X)^{1/j}\gg_j P(P^2/X)^{1/4}$, because $P^2<X$ and $j\ge4$. This is larger than $R$ in the whole transition box, since $h-\delta>(1-2p)/4$. This contradicts the presumed multiplicity in a single class. Thus each class has at most $j$ points, regardless of whether the initial denominator was small or large.

For degree at most two the third divided difference excludes four points: $h+3p<1$. For degree three, the third divided difference on four integer inputs gives $D\gg P^5/X$, since its error is $O(H/P^2)=o(X/P^5)$. The fourth divided difference puts the points in at most four intervals of length $L\ll 1+(HP^4/X)^{1/4}$ as before. These intervals are shorter than $D^{1/3}$, since $5p>1$ and $8p-1-3h>0$ throughout the new box. The same residue-class bound completes the degree-three case.

## 3. Exact remaining case

A block with more than $X^{o(1)}$ points must therefore support an irreducible quadratic in $q$ of the displayed form. Its discriminant $B(d)^2-4C A(d)$ is a nonsquare polynomial over $\mathbb Q(d)$ of degree at most six and is a perfect integer square at all actual inputs, which also satisfy $0\le qd^2-n\le H$. An $O(X^{1/2000})$ bound *per such block* (uniform at the stated coefficient heights, for actual strip points) would make the global count $O(H X^{-1/2000})$, because there are $O(H X^{-1/1000})$ blocks. Then Chan's (8) would follow in this region. With a buffer $\gamma<\beta<19/5$ as in the revised seven-column proof, the imported case bounds would give **all fixed powers $\gamma<19/5$**, but not the full conjecture. No such uniform irreducible-quadratic estimate is proved here; merely counting points on an arbitrary discriminant curve does not furnish it.

The full campaign still requires an unconditional subpower maximum-gap bound. This transition analysis does not touch all exponent scales. The most relevant earlier method comparison is [Huxley, Rational points close to a curve III (2004), §§1–2](https://doi.org/10.4064/aa113-1-2), which uses rational-function auxiliary curves, and [Pandey, 2401.13981v3, §§2–5](https://arxiv.org/abs/2401.13981), whose short-interval bound is in a different exponent regime. Huxley's original moment chapter is [indexed at Cambridge](https://www.cambridge.org/core/books/abs/sieve-methods-exponential-sums-and-their-applications-in-number-theory/moments-of-differences-between-squarefree-numbers/5728D51041E8668C45CA68C9A2E3A952); the transferred estimates here are exactly Chan's stated versions, with spare exponent to absorb the logarithm in (10) and (11).
