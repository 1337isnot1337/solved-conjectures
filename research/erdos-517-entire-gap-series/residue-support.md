# Residue classes of the Taylor support at a finite-preimage value

[Erdős #517](https://www.erdosproblems.com/517) asks if a transcendental entire function whose nonzero Taylor exponents have density zero takes every complex value infinitely often. The following condition on those exponents suffices in every order, including examples for which the reciprocal exponents have divergent sum.

**Theorem.** Write $S$ for the positive exponents with nonzero coefficient of a transcendental entire function $f$. If some complex value has only finitely many preimages, then there exist an integer $h\ge1$ and a nonzero polynomial $P$ with this property. For every $q\ge1$ put $d=\gcd(h,q)$. The residue class $r$ modulo $q$ contains infinitely many members of $S$ precisely when $P$ has a nonzero monomial of degree congruent to $r$ modulo $d$. All other classes contain no members of $S$.

In particular, a class containing a finite positive number of positive exponents already rules out an exceptional value. More generally, if infinitely many pairwise coprime moduli each have an eventually missing residue class, every value is attained infinitely often.

**Factorization and independence.** If $w$ has finitely many preimages, factoring its zeros gives $f-w=P e^g$ for an entire nonconstant $g$. Let $h$ be the gcd of the positive Taylor exponents of $g$. We use the classical theorem of Borel that exponentials of finitely many entire functions with pairwise nonconstant differences are linearly independent over the constants. See [Brownawell, *The Algebraic Independence of Certain Exponential Functions*, introduction](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/algebraic-independence-of-certain-exponential-functions/1250D3A9560C412092E1DD588C4B5FBF).

The same independence holds with polynomial coefficients. Indeed, substitute $z=e^t$ into a putative polynomial relation, and expand the coefficients into monomials. The new exponents have the form $g_i(e^t)+jt$. A constant difference forces equal $j$ by $2\pi i$ periodicity of the first summands, and then the same $i$ by the original nonconstant-difference condition. Borel's constant-coefficient theorem now applies.

**Projection onto one class.** Let $\zeta$ be a primitive root of unity of order $q$. The Taylor projection of $F=f-w$ onto residue $r$ is

```math
F_r(z)=\frac1q\sum_{j=0}^{q-1}\zeta^{-jr}P(\zeta^jz)\exp(g(\zeta^jz)).
```

Two exponents here have constant difference exactly when they agree, by evaluation at zero. Their rotations then differ by an element of the subgroup of order $d$ fixing $g$. Group terms by cosets of this subgroup. In the identity coset the polynomial multiplier before the factor $1/q$ is $dP_{d,r}(z)$, where $P_{d,r}$ keeps the monomials of $P$ in class $r$ modulo $d$. The other cosets have the same multiplier rotated and multiplied by nonzero constants.

If $P_{d,r}=0$, the projection vanishes. Otherwise it cannot be a polynomial: subtracting that polynomial as the coefficient of $e^0$ contradicts polynomial independence of the distinct exponential factors, including $e^0$. This proves the theorem, since passing from $F$ to $f$ changes only the constant coefficient.

**Examples outside the summable reciprocal regime.** A series supported on prime exponents assumes every value infinitely often, even if it uses all primes. The class zero modulo any prime in its support contains exactly one positive exponent. The conclusion also holds if the support consists of squarefree integers, since class zero is absent modulo $p^2$ for every prime $p$. If the support consists of integers with at most $K$ distinct prime factors, take infinitely many pairwise coprime moduli, each a product of $K+1$ primes. Finitely many extra exponents do not affect this last argument. These examples require no order bound.

A zero-density set can nevertheless meet every class of every modulus infinitely often; one can include complete intervals of growing length very far apart. Thus the theorem does not decide the unrestricted question. The [problem record](https://www.erdosproblems.com/517) attributes the finite-order case to Pólya and the summable reciprocal case to Biernacki. Murai's deficiency-one example does not establish finite preimages.
