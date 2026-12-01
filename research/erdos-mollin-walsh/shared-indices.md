# Common divisors of the outer Pell indices

**Partial result for Erdős #364.** Use the notation and the three indices of the [simultaneous Pell equations](simultaneous-pell.md). For each fixed $g\ge3$ only finitely many positive centers $n$ divisible by four have $g$ dividing two indices. For $g=3$ there are none. These conclusions do not require any of the three terms to be powerful.

Consequently if an odd prime $p$ occurs to odd exponent at least three in any of the three terms, then it divides a fundamental coefficient in at least one of the two corresponding fields, with only finitely many exceptional centers for each fixed $p$. For the middle term there are no exceptions at any odd prime. For the prime three there are no exceptions at any of the three terms. These assertions concern fundamental solutions in the integer Pell orders.

## Finiteness for each divisor

The indices $k_{ab}$ and $k_{bc}$ are already coprime. If $g$ divides $k_{ac}$ and one of those two indices, the smaller powers of the fundamental units have integral rational parts $h,j\ge2$ satisfying

```math
T_g(j)=2T_g(h)\pm1,\qquad T_g(h)=n.
```

Here $T_g$ is the Chebyshev polynomial of the first kind. For either sign this plane curve is irreducible over the rationals. Its highest homogeneous part is $2^{g-1}(j^g-2h^g)$, irreducible over the rationals by Eisenstein at two. A nontrivial factorization of the curve equation would factor its highest homogeneous part.

If this curve is geometrically reducible, any rational point lies in all its conjugate components, and two distinct components have finite intersection. If it is geometrically irreducible, its projective closure has $g$ distinct geometric points at infinity, with $j/h$ running through the roots of $z^g=2$. Each is smooth by the partial derivative with respect to $j$ there. Thus there are at least three points at infinity on the smooth model. Siegel's integral point theorem implies finiteness of integral affine solutions. For clarity, normalization at affine singularities preserves the application of Siegel: each added affine coordinate is integral over the coordinate ring after inverting a fixed integer, so rational lifts of integral nonsingular points are integral outside a fixed finite set of primes. The affine singularities themselves contribute only finitely many points. [Corvaja and Zannier, introduction](https://annals.math.princeton.edu/wp-content/uploads/annals-v160-n2-p09.pdf)

If $p$ occurs with odd exponent at least three, the coefficient in both pair units is divisible by $p$. If both fundamental coefficients miss $p$, the binomial congruence in the previous note forces $p$ into both indices. Applying the result with $g=p$ proves the fixed-prime assertion. This argument gives no bound uniform in $p$.

## Complete exclusion of a shared factor three

Suppose the equation above holds for $g=3$. Since $T_3$ is odd, replacing both arguments by their negatives if necessary reduces the two signs to the equation

```math
T_3(j)-1=2(T_3(h)-1),
```

where $j,h$ have the same sign and each has absolute value at least two. Use $T_3(z)-1=(z-1)(2z+1)^2$. Set $u=2j+1$ and $v=2h+1$. These are odd, nonzero and of the same sign. Write $u=t r$, $v=t s$ with $r,s$ positive coprime odd integers and $t$ a signed integer. Then

```math
t(r^3-2s^3)=3(r^2-2s^2).
```

The two parenthesized integers are coprime. Indeed, a common prime is odd, divides neither $r$ nor $s$, and reducing the relations for $r/s$ modulo that prime gives simultaneously its cube and its square equal to two. This forces $r/s=1$ and $1=2$ modulo the prime. Hence $r^3-2s^3$ is one of $-3,-1,1,3$.

The four binomial Thue equations were solved over **all** integer pairs with PARI/GP 2.19.1 using the unconditional initialization flag. Here is the full reproducible computation. [PARI's documentation for thue and thueinit](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Polynomials_and_power_series.html#thueinit)

```gp
T = thueinit(x^3-2, 1);
forstep(m=-3, 3, 2, print(m, " ", thue(T,m)));
```

| Right-hand side | All signed integer pairs |
| --- | --- |
| $-3$ | $(-1,1),(5,4)$ |
| $-1$ | $(-1,0),(1,1)$ |
| $1$ | $(-1,-1),(1,0)$ |
| $3$ | $(-5,-4),(1,-1)$ |

The only positive odd pair is $(1,1)$. The displayed equation now gives $t=3$, hence $j=h=1$, contrary to their required size. This completes the exclusion for all centers. The computation concerns four exhaustive Thue equations with no search cutoff. The finiteness proof for general $g$ is independent of that computation.

## The fundamental case remains

These index constraints do not force a nonfundamental pair. In fact for any modulus $M$ divisible by four, every class modulo $M$ consisting of multiples of four contains infinitely many centers for which all three indices equal one.

To see this, a nonfundamental index at a center $n\le X$ gives an integer among $n,2n-1,2n+1$ of the form $T_k(h)$ with $h\ge2$, $k\ge2$. We have $T_k(h)\ge h^k$ by Jensen's inequality applied to a positive unit and its inverse, and $T_k(2)\ge2^k$. Consequently $k\ll\log X$ and the number of such centers up to $X$ is

```math
O\!\left(\sqrt X+X^{1/3}\log X\right).
```

A fixed residue class contributes $X/M+O(1)$ centers, so the three indices equal one on a subset of relative density one in that class.

In particular assign any finite collection of distinct odd primes to individual positions of the triple and specify any positive odd valuations there. For each assigned $p$ in the term $n+i$, prescribe $n+i\equiv p^e\pmod{p^{e+1}}$ and impose $4\mid n$. The Chinese remainder theorem produces a class as above. If the prescribed valuations are all at least three, every prescribed prime then divides **both** fundamental coefficients at infinitely many centers. One may even prescribe an additional fresh prime of valuation one in each term: all three terms then fail to be powerful. Thus local agreement at arbitrarily many chosen primes and three fundamental indices can coexist with failure of the conjecture's counterexample conditions. The open step is controlling the entire prime supports of the three terms.
