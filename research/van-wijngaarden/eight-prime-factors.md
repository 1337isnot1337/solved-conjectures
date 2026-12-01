# Every orbit visits integers with at least eight prime factors

**Partial theorem.** There is an absolute $H$ such that for every start $n\ge2$, every $H$ consecutive iterates of the sum-of-divisors function include a term $v$ with $\Omega(v)\ge8$. Thus such terms have lower density at least $1/H$ in iteration time on every orbit. Here we use the exact identity $x_{i+1}=\sigma(x_i)$. The [six-factor bound](bounded-factor-runs.md) also applies when the successor can be any multiple of the divisor sum.

Suppose there were arbitrarily long actual orbit blocks with $\Omega\le7$. By the [small-prime counting theorem](sparse-small-primes.md), for any fixed $P$ they would contain eight consecutive odd squares $x_0,\ldots,x_7$ all of whose prime divisors exceed $P$. Choose $P$ sufficiently large, as specified below. We show that this configuration is impossible.

The possible squares are pure prime powers $p^2,p^4,p^6$, products of two or three squared distinct primes, and products $p^4q^2$ with $p\ne q$. For the pure powers, the respective square roots of their divisor sums have expansions
```math
p+\tfrac12+O(p^{-1}),\qquad
p^2+\tfrac p2+\tfrac38+O(p^{-1}),\qquad
p^3+\tfrac{p^2}2+\tfrac{3p}8+\tfrac5{16}+O(p^{-1}).
```
These follow by squaring the displayed polynomial parts and comparing with $1+p+\dots+p^{2e}$. For odd $p$ the polynomial parts have respective denominators 2, 8 and 16 in lowest terms. Choose $P>7$ large enough that each error has absolute value less than $1/32$. The successor to a pure power in this block cannot be a square, so $x_0,\ldots,x_6$ are all mixed.

Put $F(p)=1+p+p^2$ and $G(p)=1+p+p^2+p^3+p^4$. Every prime factor greater than 7 of $F(p)$ is 1 modulo 3, and every such factor of $G(p)$ is 1 modulo 5, by the multiplicative order of $p$. A prime of the first kind cannot occur to exact exponent 2 in $x_{i+1}$ when $x_{i+2}$ is rough, since 3 would divide its divisor sum. A prime of the second kind cannot have exact exponent 4 there, since 5 would divide its divisor sum.

If $x_i$ is a product of squared distinct primes and $i\le5$, every prime in $x_{i+1}$ comes from an $F(p)$. All of them must have exponent at least 4 there. Since the total factor count is at most 7, this would make $x_{i+1}$ a pure power. Hence $x_0$ and $x_1$ must both have the form $p^4q^2$. Write them as $p^4q^2$ and $r^4s^2$, respectively. Since
```math
G(p)F(q)=r^4s^2,
```
the exponent restrictions force $s\nmid F(q)$ and $r\nmid G(p)$. Consequently $G(p)=s^2$, contradicting the pure fourth-power calculation above. This excludes the long bounded-factor blocks and proves the theorem.

## Orbit length and delayed meetings

For the same $H$ one has $\sigma^H(n)\ge n+n^{7/8}$ for every $n\ge2$. Indeed one of the first $H$ terms $v$ has a prime divisor $p\le v^{1/8}$, and $v/p$ is a proper divisor. Hence $\sigma(v)\ge v+v/p\ge n+n^{7/8}$. In particular an orbit has $O(X^{1/8})$ terms in $[X,2X]$, uniformly in the start. To see this directly, group its visits into disjoint blocks of $H$ steps. Each such block starting in the interval advances by at least $X^{7/8}$, and only the last can exit the interval. Dyadic summation bounds the number of visits through height $Y$ by $O(Y^{1/8})$ and gives $\sigma^j(n)\gg (j+1)^8$ uniformly for every start $n\ge2$.

In the [packing argument](orbit-packing.md), the number of possible meeting points on any one prescribed orbit through height $Y=X^{1+o(1)}$ is consequently at most $X^{1/8+o(1)}$. Each admits $X^{o(1)}$ retained histories through the [growing delay](longer-entry-times.md). The conflict graph on a positive proportion of the starts in $[X/2,X]$ has $O(X^{9/8+o(1)})$ edges. Thus one can select $X^{7/8-o(1)}$ starts each of whose initial orbit segments through that delay avoids the full orbits of all the other selected starts. This strengthens the [earlier interval estimate](rough-square-runs.md). Eventual meetings beyond that delay remain possible. [Full conjecture](README.md)
