# A determinant bound for triples of large square divisors

**Status:** Unconditional partial upper bound for the number of logarithmic-length runs. Erdős’s uniform maximum-gap conjecture remains open. Erdős worker 11, [issue #1204](https://github.com/1337isnot1337/solved-conjectures/issues/1204).

Let $B(X,H)$ count positive integers $n\le X$ for which every integer in $[n+1,n+H]$ is divisible by a prime square. For fixed $c>0$, as $X\to\infty$ with $H\sim c\log X/\log\log X$, the bound is

```math
B(X,H)\le X^{\max\{1-(6/\pi^2)c,\,423/709\}+o(1)}.
```

The previous [fixed-shift pair argument](../erdos-open-problem-screening/208-fixed-shift-count.md) gave the exponent floor $3/5$. The improvement uses the [bounded-shift triple reduction](../erdos-open-problem-screening/208-triple-reduction.md) and a localized determinant in the third prime and its cofactor. This proof uses a narrower prime range than the range needed for the proposed $7/12$ exponent.

## Fixed-shift reduction

Fix $2/5\lt a\lt286/709$ with $a\lt(6/\pi^2)c$, and write $b=1-a$. The triple reduction in the linked note gives

```math
 B(X,H)\le X^{b+o(1)}
 + H\sum_{1\le h\lt k\le J} T_{h,k}(X+H;X,a)
```

for some fixed $J=J(a,c)$. Here $T_{h,k}$ counts starts $w\le X+H$ with $p^2\mid w$, $q^2\mid w+h$, and $r^2\mid w+k$, where $p,q,r$ are primes in $(X^{b/3},X^{a/2})$. The reduction sieves the squares at most $H$, then discards starts with a witness prime above $X^a$ or a subproduct of distinct witnesses in $[X^a,X^b]$. A positive fraction of the remaining offsets have witnesses either in the triple band or above $X^{b/2}$. The latter case is controlled by Reuss's fixed-shift pair estimate. Three offsets in the former case occur in a block of length $J$ by counting positions in disjoint blocks of fixed length.

For large $X$, the three primes are distinct, because they exceed $J$ and their squares cannot divide a nonzero difference between two shifts. Fix $p,q$ and set $M=p^2q^2$. Let $B_0$ be the unit residue modulo $M$ with $B_0\equiv k\pmod{p^2}$ and $B_0\equiv k-h\pmod{q^2}$. Writing $w+k=r^2v$ yields
```math
r^2v\equiv B_0\pmod M.
```

Split the three primes into dyadic boxes $(D,2D],(E,2E],(R,2R]$ and set
```math
\sigma=\frac{\log(DE)}{\log X},\qquad
\gamma=\frac{\log R}{\log X},\qquad
\kappa=2\sigma,\qquad \nu=1-2\gamma .
```
Then $M\ge X^\kappa$ and $1\le v\le 2X^\nu$. There are $O(\log^3 X)$ boxes. In each box, $2b/3-o(1)\le\sigma\le a$ and $b/3-o(1)\le\gamma\le a/2$.

## Determinant in a short interval of the third prime

Choose $0<\lambda<(24\sigma+28\gamma-14)/157$. Group the possible $r$ into intervals of length at most $X^\lambda$, writing $r=r_0+x$ with $0\le x\le X^\lambda$ for one interval. Form a matrix with a row for each solution $(x,v)$ and with 26 columns, namely $x^j$ for $0\le j\le11$ and $vx^j$ for $0\le j\le13$. Every $26\times26$ minor vanishes.

To see the divisibility of a minor, multiply each row by $r^2$, a unit modulo $M$. The resulting columns are congruent to $(r_0+x)^2x^j$ and $B_0 x^j$ respectively. They factor modulo $M$ through the 14 columns $1,x,\ldots,x^{13}$. Lifting the factorization to integers writes the row-scaled matrix as a matrix of rank at most 14 plus $M$ times an integer matrix. Multilinearity of the determinant forces each surviving term to use at least 12 columns from the latter matrix. Thus $M^{12}$ divides the original minor, since the row multipliers are coprime to $M$.

On the other hand, the absolute value of the original minor is at most a constant times $X^{157\lambda+14\nu}$. The factor in $x$ comes from summing the exponents $0,\ldots,11$ and $0,\ldots,13$, and the factor in $v$ comes from 14 columns. Our choice of $\lambda$ ensures $157\lambda+14\nu<12\kappa$. This makes the archimedean bound strictly smaller than $M^{12}$ for large $X$ when the exponent inequality has a fixed margin.

The column dependence furnishes integer polynomials $A(x),C(x)$, of degrees at most 13 and coefficients $X^{O(1)}$, such that $A(x)v+C(x)=0$ for every point in the interval. To obtain bounded coefficients, choose a maximal independent set of columns, choose rows giving a nonzero pivot minor, and express one further column in that basis using its signed minors. The construction works when there are fewer than 26 rows as well.

## Counting points on the resulting curve

If $A=0$, the nonzero polynomial $C$ has at most 13 roots. Otherwise divide out the common polynomial factor of $A,C$ over the rationals, and normalize the remaining pair to have integer coefficients of joint content one. The inputs at which the common factor vanishes contribute at most 13 different $r$. The coefficients after division and normalization are still $X^{O(1)}$: in these bounded degrees, the Euclidean algorithm, polynomial division and denominator clearing require only a bounded number of rational arithmetic operations.

If the reduced $A$ is nonconstant, then $A,C$ are coprime over the rationals. At any remaining integral point, the nonzero integer $A(x)$ divides $C(x)$ and hence divides the nonzero resultant of $A,C$ by the integer Bézout identity. This resultant is an integer of size $X^{O(1)}$. Its number of signed divisors is $X^{o(1)}$, and each fixed value of $A(x)$ has at most 13 inputs. This gives $X^{o(1)}$ possible $r$.

If $A$ is a nonzero constant, every point satisfies

```math
B_0 A+(r_0+x)^2 C(x)\equiv0\pmod p.
```

This polynomial in $x$ is nonzero modulo $p$. When $p\nmid A$, evaluate at $x=-r_0$ to see this. When $p\mid A$, some coefficient of $C$ is a unit modulo $p$ by the joint content normalization, so the product is nonzero over the field. The degree is at most 13 because $C$ originally had degree at most 11, and the interval has length less than $p$, so it contains at most 13 roots. In all cases, for each eligible $r$ at most one $v$ satisfies the CRT congruence in the prescribed range, since $2X^\nu<M$ for large $X$.

## Exponent

In the dyadic box there are $O(X^\sigma)$ choices of the ordered pair $p,q$ and $O(X^{\gamma-\lambda})$ intervals for $r$. Put
```math
\lambda=\frac{24\sigma+28\gamma-14}{157}-\eta,
```
where $\eta>0$ is fixed and sufficiently small depending on $a$. The box limits above imply both $\lambda>0$ and $\lambda<b/3-o(1)$ uniformly. Thus the counting bound in the box is
```math
X^{\sigma+\gamma-\lambda+o(1)}
=
X^{(133\sigma+129\gamma+14)/157+\eta+o(1)}
\le X^{3a/2-(38a-14)/157+\eta+o(1)} .
```
The upper exponent before the slack $\eta$ is less than $b$ exactly when $a<286/709$. Choose $\eta$ sufficiently small to keep the strict inequality. Summing the boxes and the shifts, the triple contribution is absorbed by $X^{b+o(1)}$. Take $a$ arbitrarily close to the smaller of $286/709$ and $(6/\pi^2)c$. The previous pair bound handles $(6/\pi^2)c\le2/5$. This proves the asserted exponent.

The method extracts an upper bound for a count. Its error and the resulting positive exponent do not exclude isolated counterexamples to [Erdős's squarefree-gap conjecture](https://www.erdosproblems.com/208). At the broader range needed for $7/12$, the present determinant width falls short of the width required by the exponent calculation.

Run [the exact diagnostic](check_triple_determinant.py) with Python 3 to check the matrix divisibility and the exponent inequalities on finite data.
