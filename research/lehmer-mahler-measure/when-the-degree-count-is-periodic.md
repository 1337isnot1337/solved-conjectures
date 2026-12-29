# When the degree count is periodic

Fix $`0<\gamma<1`$. Let $`a_D(\gamma)`$ be the limiting prime average of the number of slow binary multipliers of first relation degree $`D`$. The exact mean formula counts the monic irreducible nontorsion unit polynomials of degree $`D`$ whose native binary support rate $`s(P)=\lim_{n\to\infty}n^{-1}\ln Y_n(P)`$ is strictly below $`\gamma\ln2`$. Here $`Y_n(P)`$ counts the distinct binary sums of the first $`n`$ powers of a root. Each degree contributes only finitely many polynomials. [Finite-field definition and exact mean formula](counting-low-support-multipliers-of-each-first-relation-degree.md)

Call a polynomial primitive in its exponents when the positive exponents of its nonzero coefficients have greatest common divisor one. Write $`\mathcal C_\gamma`$ for the qualifying polynomials primitive in their exponents. There is an unconditional dichotomy for each fixed $`\gamma`$.

- If $`\mathcal C_\gamma`$ is finite, the sequence $`a_D(\gamma)`$ is periodic from $`D=1`$. Its generating function is rational, and the Abel frequency of every count threshold is the proportion of residues meeting it in one period.
- If $`\mathcal C_\gamma`$ is infinite, $`a_{j!}(\gamma)\to\infty`$. The same holds along every sequence of degrees eventually divisible by every fixed positive integer.

For any fixed bound on the multiplicative rank of the conjugates modulo torsion, the restricted count is always in the first case. Its period may depend on that bound and on $`\gamma`$. It remains open whether the unrestricted count is in the first case for some positive $`\gamma`$, which would prove Lehmer's conjecture.

## Counting substitutions without overlap

Every polynomial counted in $`a_D`$ has a unique expression $`R(T^m)`$ where $`R`$ is primitive in its exponents. Irreducibility implies that $`R`$ is irreducible. If $`z`$ is a root of the composition, the degree formula gives $`[\mathbb Q(z):\mathbb Q(z^m)]=m`$. The first $`m`$ powers are independent over the latter field. Splitting a binary word by exponent modulo $`m`$ gives independent choices of $`m`$ sums at $`z^m`$, hence $`s(R(T^m))=s(R)`$. Conversely, each irreducible composition of $`R\in\mathcal C_\gamma`$ contributes once at its degree. Different $`R`$ cannot yield the same polynomial because the exponent gcd recovers $`m`$.

For a root $`v`$ of $`R`$ write $`E=\mathbb Q(v)`$. By the binomial irreducibility criterion, $`R(T^m)`$ is irreducible exactly when no prime $`q\mid m`$ has $`v\in E^q`$ and, if $`4\mid m`$, one has $`v\notin -4E^4`$. Here $`E^q`$ denotes the set of $`q`$th powers in $`E`$. Any $`q`$th root of $`v`$ in $`E`$ is a unit. Every exceptional prime $`q`$ divides every coordinate of the nonzero vector of $`v`$ in the free abelian group of units modulo torsion. Thus the set of such primes is finite and the allowed $`m`$ form a periodic set. For each $`R`$ of degree $`t`$ its contribution at $`D`$ is periodic, including the condition $`t\mid D`$. A finite sum proves the first assertion. [Binomial irreducibility criterion](https://doi.org/10.1155/2020/8869499)

## A source that contributes at every multiple

If a root $`v`$ of a primitive source is a prime power up to sign in its own field, write $`v=\pm u^q`$ with $`u\in\mathbb Q(v)`$. Then $`u`$ generates the same field, is a unit, and has absolute logarithmic height $`h(v)/q`$. It still has $`s(u)\le s(v)`$. Indeed, grouping powers modulo $`q`$ gives $`Y_{qj}(u)\le Y_j(u^q)^q`$, and changing a multiplier's sign preserves its support size by complementing odd-position digits.

The minimal polynomial of $`u`$ is still primitive in its exponents. Otherwise its roots are invariant under multiplication by the group $`\mu_b`$ of $`b`$th roots of unity for some $`b>1`$. Raising the conjugates to power $`q`$ is injective since the degree is preserved. This requires $`\gcd(b,q)=1`$, and the image orbit gives the same $`\mu_b`$ invariance for the roots of the polynomial of $`v`$. As its constant term is nonzero, this would make its exponents divisible by $`b`$.

Repeat the extraction as long as possible. Degree stays fixed while height strictly decreases, so Northcott finiteness ensures termination. The last unit $`u`$ has neither sign a prime power in its field. The fourth-power exception $`u=-4b^4`$ would make $`-u`$ a square. Thus its minimal polynomial $`R_u`$ is primitive in its exponents, still qualifies at the original degree, and $`R_u(T^m)`$ is irreducible for every $`m`$.

Let $`\mathcal D_\gamma`$ be the set of degrees represented by $`\mathcal C_\gamma`$. Choosing one such final source per represented degree gives the pointwise lower bound
```math
                 a_D(\gamma)\ge \#\{t\in\mathcal D_\gamma:t\mid D\}.       \tag{1}
```
If $`\mathcal C_\gamma`$ is infinite then $`\mathcal D_\gamma`$ is infinite by finiteness in each fixed degree. Every degree in any prescribed finite subset divides all sufficiently late factorials. This proves the second assertion. In particular a finite lower limit on factorial degrees already implies a finite primitive catalogue and periodicity in every degree.

## A bound for units having a power of bounded degree

Fix an integer $`t\ge1`$. Restrict to units $`v`$ for which some positive power has degree at most $`t`$. This property is invariant on taking any positive power or radical, since some further common power lies in the same field of degree at most $`t`$. We show that only finitely many primitive sources can occur, uniformly over all number fields of degree at most $`t`$.

First let $`K`$ be any number field and $`F=K(\mu_\infty)`$. The extension $`F/K`$ is abelian. Write $`w_K=|\mu(K)|`$. Suppose $`v`$ is a nontorsion unit with $`v^l\in K`$ for some $`l\ge1`$ and its minimal polynomial is primitive in its exponents. The extension $`F(v)/F`$ is Galois, and its group acts on $`v`$ by a subgroup $`\mu_b`$ of the $`l`$th roots of unity, since $`F`$ contains all of them. By conjugation every conjugate of $`v`$ has its entire $`\mu_b`$-orbit among the conjugates. Primitivity forces $`b=1`$. Thus $`v\in F`$.

For each $`\sigma`$ in $`\mathrm{Gal}(F/K)`$ put $`c_\sigma=\sigma(v)/v\in\mu_l`$ and denote its cyclotomic character on $`\mu_l`$ by $`\chi(\sigma)`$. Commutativity gives, for all $`g,\sigma`$,
```math
               c_g^{\chi(\sigma)-1}=c_\sigma^{\chi(g)-1}.                \tag{2}
```
For any integer representative $`k`$ of $`\chi(\sigma)-1`$ modulo $`l`$, (2) shows that $`v^k/c_\sigma`$ is fixed by every $`g`$ and belongs to $`K`$. Let $`a`$ be the order of the class of $`v`$ modulo $`\mu_\infty\mathcal O_K^\times`$. It divides $`l`$, and the fixed element just obtained is a unit, so $`a\mid k`$ for every $`\sigma`$. Thus all $`\sigma`$ fix $`\mu_a`$ and $`a\mid w_K`$. In particular
```math
               v^{w_K}=\xi u,\qquad u\in\mathcal O_K^\times,\quad
                         \xi\in\mu_\infty .                              \tag{3}
```
This proof permits arbitrary root-of-unity twists in the original radical. For example if $`K`$ has a real embedding then $`w_K=2`$, so the square of every such primitive source is a root-of-unity multiple of a unit in $`K`$.

Let $`W(t)=\max_{[K:\mathbb Q]\le t}w_K`$, finite since $`\varphi(w_K)\le t`$. Let $`\lambda(t)>0`$ be a common lower bound for the positive absolute logarithmic heights of units of degree at most $`t`$, which exists by Northcott. For a primitive root $`v`$ with $`K=\mathbb Q(v^l)`$ of degree at most $`t`$, equation (3) gives $`h(v)=h(u)/w_K\ge h_0:=\lambda(t)/W(t)`$.

Suppose there is even one binary collision at $`v`$. Trim its nonzero signed difference to a polynomial $`A`$ with constant coefficient of absolute value one. For $`0<R<1`$, Jensen's formula, the concavity of the logarithm and Parseval give
```math
 \sum_{A(z)=0}\ln^+(R/|z|)
   =\int_0^{2\pi}\ln|A(Re^{i\theta})|\,\frac{d\theta}{2\pi}
   \le \frac12\ln\!\left(\frac{1}{1-R^2}\right).                         \tag{4}
```
The zeros are counted with multiplicity. Indeed the mean square is at most $`\sum_{j\ge0}R^{2j}`$ since the coefficients are signed digits or zero. For the $`D`$ conjugates of $`v`$, the left hand side bounds $`\ln M(v)+D\ln R`$ from above, using the product formula for the negative logarithms and $`\ln R<0`$. Setting $`R=\exp(-h(v)/2)`$ gives the uniform bound
```math
 D\le\frac{1}{h(v)}\ln\frac{1}{1-e^{-h(v)}}
    \le\frac{1}{h_0}\ln\frac{1}{1-e^{-h_0}}.                             \tag{5}
```
All roots of $`A`$ have modulus less than two by the geometric series bound at its leading term. Thus (5) and the coefficient bounds leave a single finite primitive catalogue covering every binary collision at every width, independent of $`\gamma`$. In particular the possible rates under this degree-of-a-power restriction form a finite set, including $`\ln2`$ whenever a collision-free unit occurs.

Finally, suppose the conjugates of $`v`$ generate a group of rank at most $`r`$ modulo torsion. Galois acts on this free abelian group through a finite subgroup of $`\mathrm{GL}_r(\mathbb Z)`$, of order bounded solely in terms of $`r`$. For example reduction modulo three is injective on finite subgroups. Taking a power that kills all root-of-unity ratios between conjugates gives a unit whose degree is the size of the orbit modulo torsion. That degree is bounded by the group order. Rank is preserved between an irreducible composition and its source, since taking powers multiplies the conjugate vectors by a nonzero integer. Hence the rank-restricted count is itself a sum over a subset of the finite catalogue obtained from (5), and is periodic. The period controls this entire rank range even as the degrees tend to infinity. [Galois action on the conjugates](how-the-rank-of-the-conjugates-limits-the-low-support-multiplier-count.md)

## All binary collisions in conjugate rank one

The Fibonacci classification for radicals of totally real and CM units already includes this case. The argument below obtains the rank-one count directly from (4). [Fibonacci classification and the finite-width partition](the-exact-fibonacci-minimum-for-radicals-of-totally-real-and-cm-units.md)

Let $`P`$ be the minimal polynomial of a nontorsion unit of conjugate rank one. It has a binary collision at some width **exactly** for the two families below.
```math
                     P(T)=T^{2m}+T^m-1
             \quad\text{or}\quad P(T)=T^{2m}-T^m-1,\qquad m\ge1.          \tag{6}
```
Consequently for this rank the degree count is two in each even degree when $`\gamma>\log_2\varphi`$, and zero in all other cases, where $`\varphi=(1+\sqrt5)/2`$. Every other polynomial of rank one has exactly $`2^n`$ binary sums at every width.

To prove this, first remove the exponent gcd. In an irreducible composition the independent residue classes show that a signed return exists exactly when the primitive source admits one. For a root $`v`$ of this source, some positive power generates a field $`K`$ of degree at most two, since the rank-one action is by signs. Every algebraic unit in the rationals or in an imaginary quadratic field is torsion. Thus $`K`$ is real quadratic. Every quadratic field lies in a cyclotomic field, and the primitivity argument before (2) shows $`v\in K(\mu_\infty)=\mathbb Q(\mu_\infty)`$.

The moduli of the conjugates of $`v`$ have two values $`r,r^{-1}`$ with $`r>1`$, since the conjugates of the chosen power have absolute values that are mutual reciprocals and different from one. In the abelian cyclotomic extension every embedding commutes with complex conjugation. Thus the conjugates of $`v\bar v`$ are exactly $`r^2,r^{-2}`$. Their sum is an integer greater than two, giving $`r^2+r^{-2}\ge3`$ and $`r\ge\varphi`$.

Let $`k`$ be the number of conjugates of modulus $`r^{-1}`$. There are equally many of modulus $`r`$ by the unit norm. Use (4) at $`R=\sqrt{2/3}`$. Each contracting conjugate contributes $`\ln(Rr)>0`$ and the exponential of the upper bound in (4) is $`\sqrt3`$. If $`k\ge2`$ this would require
```math
                  \sqrt3\ge (Rr)^k\ge (2/3)\varphi^2>\sqrt3.
```
The strict numerical comparison follows from $`4\varphi^4=14+6\sqrt5>27`$. Thus $`k=1`$, so a primitive source with a collision has degree two. A monic quadratic unit with both conjugates of modulus less than two can be nontorsion only for $`T^2\pm T-1`$, by its trace and norm.

Both sources are primitive unit generators modulo torsion in $`\mathbb Q(\sqrt5)`$. A proper root up to sign would be a nontorsion quadratic unit of measure smaller than $`\varphi`$, which the same trace and norm test excludes. A homomorphism from the units to $`\mathbb Z`$ taking the chosen generator to one, applied to the norm of an $`m`$th root, forces relative degree $`m`$. Hence both polynomials in (6) are irreducible for all $`m`$. Their coefficients themselves give the signed return, and their conjugates have rank one because all their $`m`$th powers are conjugates of a quadratic unit. Each has rate $`\ln\varphi`$ by the product of lane supports and the exact quadratic calculation. [Quadratic support rate](counting-low-support-multipliers-of-each-first-relation-degree.md#why-one-degree-at-a-time-suffices-for-lehmer)
