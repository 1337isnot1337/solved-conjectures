# Rational formulas for replacing a varying terminal prime

Fix a positive integer $c$ and let the terminal prime $p$ vary, so its prefix in the port equation is $R=cp-1$. A natural construction would replace $p$ by a fixed number of larger primes given by rational functions of $p$. Such formulas face a restriction before any primality estimates enter.

**Theorem.** Suppose a fixed list of rational functions $Q_1(t),\ldots,Q_k(t)$ over the rationals gives distinct integer values greater than $t$ for infinitely many positive integer inputs $t$, and at those inputs satisfies

```math
c\prod_iQ_i(t)-(ct-1)\sum_i\prod_{j\ne i}Q_j(t)=1 .
```

Then all the functions are polynomials. Exactly one has degree one and it has the form $t+d$ for a positive integer $d$. Every other polynomial has even degree. No such list consists entirely of polynomials taking integer values at every integer.

**Proof.** Divide the numerator of any $Q_i$ by its denominator in the polynomial ring over the rationals. Its polynomial part has values in $M^{-1}\mathbb Z$ on integers for some fixed $M$. Its proper rational part tends to zero. At a sufficiently large integer input where $Q_i$ is integral the proper part belongs to the same lattice and has absolute value less than $1/M$, so it vanishes. Infinitely many such inputs force the remainder polynomial to be zero. The displayed equation now holds identically. Each factor has positive leading coefficient and positive degree.

No two factors share a zero, since both the product and every product with one factor omitted would then vanish. No factor vanishes on $[1/c,\infty)$. At $1/c$ this follows directly from the identity. If there were a larger real zero, take the largest one among all factors. All other factors there are positive, whereas evaluating the identity would give a negative number on the left. Thus all factors are positive at $1/c$.

At any real zero $u<1/c$ of one factor, the product of the other factors equals $1/(1-cu)>0$. Moving left from $1/c$, there can never be two negative factors at once. At the first transition from one negative factor to two, only one polynomial could vanish since zeros are disjoint, and the product of the other factors would be negative. The finitely many real roots partition the line into intervals, so this argument also allows tangencies and roots of higher multiplicity. At sufficiently negative inputs all positive-leading odd-degree factors are negative. There is consequently at most one odd-degree factor.

Divide the identity by the product of the factors. As $t$ tends to positive infinity,

```math
t\sum_i\frac1{Q_i(t)}=\frac{t}{ct-1}\left(c-\frac1{\prod_i Q_i(t)}\right)\longrightarrow1 .
```

Only degree-one factors contribute to the limit. There must be one, and its slope is one. Its constant term $d$ is a positive integer because it gives an integer strictly greater than $t$ on the specified inputs. Substituting $t=-d$ gives

```math
(1+cd)\prod_{j\ne i}Q_j(-d)=1 .
```

Integer values at every integer would make this impossible. This proves the theorem.

## Two consequences for prime constructions

First, for any finite list of such constructions, the set of input primes for which some construction succeeds in prime values has relative density zero in the primes. Each construction requires $p+d$ to be prime for a fixed positive $d$. For primes $l$ outside the divisors of $d$, this excludes the nonzero class $-d$ modulo $l$, apart from the finite exception $p+d=l$. For any fixed finite set of these primes, the prime number theorem in arithmetic progressions and CRT bound the upper relative density by the product of $(l-2)/(l-1)$. The product tends to zero because the sum of prime reciprocals diverges. Take the finite union over constructions. The ambient primes arising from actual primary pseudoperfect numbers may themselves constitute a thinner set, so this density statement cannot decide infinitude.

Second, even integrality for a finite list can fail on a whole prime progression. For each construction choose a prime $l$ dividing $1+cd$. It cannot divide $c$. The special value $Q_i(1/c)=(1+cd)/c$ of the degree-one factor is divisible by $l$ in the $l$-adic integers. But the product of all the values there is $1/c$, a unit. At least one other value has negative valuation. By continuity it retains negative valuation throughout a residue neighborhood of $1/c$. Use a sufficiently large power for each of the finitely many chosen primes so that every input satisfying $ct\equiv1$ modulo their product lies in the neighborhood for each construction. This is a reduced progression, so it contains a positive proportion of all primes. Each construction has a nonintegral coordinate throughout that progression.

## An admissible progression where the equations do work

The integrality restriction matters. For $c=1$ take

```math
t=10n+3,\qquad Q_1=t+4=10n+7,\qquad
Q_2=t-1+\frac{(t-1)^2+1}{5}=20n^2+18n+3.
```

Indeed $(Q_1-R)(Q_2-R)=R^2+1$ for $R=t-1$, which is the two-coordinate equation. For $n\ge1$ the outputs are distinct and exceed $t$. At $n=1$ the three values are the primes 13, 17 and 41. All three polynomials in $n$ are primitive and irreducible over the rationals (the quadratic has discriminant 84). For every prime larger than four the three reductions together have at most four roots, and at 2 and 3 the input $n=1$ avoids all roots. These local conditions make the triple admissible for the usual one-variable Bateman–Horn conjecture. That conjecture would give infinitely many prime triples for this terminal equation. Nothing here makes $10n+2$ a primary pseudoperfect prefix. Extending the construction to infinitely many genuine prefixes is the unresolved step. [Wang's terminal equations](https://arxiv.org/abs/2605.21518)
