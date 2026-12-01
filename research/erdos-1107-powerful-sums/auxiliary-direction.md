# Excluding persistent directions while retaining positive volume

Let $s=r+1$, $r\ge3$, $D=2r+1$ and $q=p^h$ with $p\nmid 2r(r+1)$, $p\ge s$. Put $Y=q^{1/D}$. Consider the primitive integer first-block directions $m$ that occur in a [minimal exact radical relation](persistent-contacts.md). Each belongs to the larger family

```math
m_i=\pm c_i x_i^r,\qquad x_i\in\mathbb N ,
```

where the $c_i$ are supported on primes dividing $2r$, with exponents less than $r$. This follows from the common valuation condition after removing the gcd. There are $O_r(B^{s/r})$ directions of this form of height at most $B$.

There is a positive set $\mathcal U\times\mathcal V$ of $V\asymp_r Y^{2s}$ integer points, with every factor comparable to $Y$ and $0<F<2q$, satisfying these two assertions at the natural scale. Count with the nonnegative minimal zero-sum indicator $M_q$.

* For $h\ge2$, the total Fourier contribution of any full first-block unit-scaling orbit with a representative in this family of height $B\le c_r q/(pY)$ is exactly zero. Here the direction is required to have a unit coordinate at $p$; no condition is needed on the second-block frequencies.
* For $h=1$, take **all** these first-block orbits of height at most $c_r p/Y$ whose entries are all units at $p$, and **all** second-block frequencies. Their total signed contribution is $O_r((V/p)p^{-(r/2-1-1/(2r+1))})$, smaller by a power than the zero-frequency term for every $r\ge3$.

The volume preserves the order $Y$ of the expected representation count. The assertions remove whole scalar orbits, including frequencies in them that need not themselves be integral contacts. Other orbits still have to be controlled before one can deduce a representation of $q$.

### An auxiliary prime for the first coordinates

Fix two different sufficiently large primes splitting completely in the field obtained by adjoining the $2r$-th roots of unity and the $r$-th roots of all primes dividing $2r$. Such primes exist by the elementary splitting argument in the [classification](persistent-contacts.md). Choose one, denoted $\ell$, different from $p$ and coprime to $r(r+1)$. All $\pm c_i$ are $r$-th powers modulo $\ell$, and nonzero residues outside the $r$-th powers exist. All constants depending on the choice of these two fixed primes depend only on $r$.

Choose $u_1\equiv q\pmod\ell$ and $u_2$ in a single unit residue with $u_1/u_2$ outside the $r$-th powers. For $3\le i\le s$ choose $u_i\equiv\ell^{i-2}\pmod{\ell^{i-1}}$. These positive-density coordinate progressions have the following *integer* consequence for every signed direction of the displayed form, without a height restriction:

```math
\sum_i m_i u_i\ne0 .
```

Indeed the valuations of its terms modulo $r$ are $0,0,1,\ldots,r-1$. Cancellation at a common minimum can occur only between the first two terms. Upon dividing by their common power of $\ell$, cancellation would force $u_1/u_2$ to be an $r$-th power, since $-1$, the two signed $c_i$, and the unit factors from $x_i^r$ are such powers. This contradicts the choice at $\ell$.

The restriction still permits the original target at this prime. Set $v_1\equiv q^{-1}$ and $v_2\equiv0\pmod\ell$. The first monomial is $q$ modulo $\ell$ since its exponents differ by one. The terms after the first two vanish modulo $\ell$ already. The first $u$ derivative is nonzero modulo $\ell$, so the local solution lifts to every power without changing any prescribed residue.

Intersect the first-coordinate progressions with fixed positive intervals of lengths comparable to $Y$. Choose these intervals and the second-coordinate intervals about positive real coordinates with each monomial close to $q/s$. The intervals can have sufficiently small constant relative lengths to ensure $0<F<2q$. The second block may be left unrestricted in those intervals. Since the auxiliary moduli are fixed, $V\asymp_r Y^{2s}$ for all sufficiently large $q$. The minimal-fibre density modulo $q$ is $\gg_r 1/q$ by smooth lifting from the [prime mass](minimal-subsums.md), so the zero Fourier term has size $\gg_r V/q$.

### The signed contribution

The [orbit identity](orbit-box.md) gives the first-block weight $\sum_{u\in\mathcal U}c_q(m\cdot u)$. For $h\ge2$ and the stated height, every dot product is nonzero and has absolute value strictly below $q/p$ if $c_r$ is small. The Ramanujan sum vanishes identically. At a prime the analogous condition makes it $-1$ everywhere. Inverting in the second block and using the [fixed-second-block bound](fixed-second-block.md), the absolute contribution of an individual prime orbit is at most $C_r V p^{-(s+1)/2}$. This proof uses only the box mass and the nonzero dot products; it applies to the progressions as well.

At $B=c_r p/Y$ the number of directions is $O_r(B^{s/r})=O_r(p^{1+1/(2r+1)})$. Count each residue orbit only once, which can only reduce this upper bound. Relative to $V/p$ this gives precisely the displayed power saving. For $h\ge2$ the surviving exact integer contacts in any dual cube of radius $Z\ge B$ additionally obey the [projective tail bound](projective-tail.md) whenever their primitive first direction is a unit direction at $p$. This last count concerns a cube of integer frequencies; the orbit identities concern the complete modular sum.
