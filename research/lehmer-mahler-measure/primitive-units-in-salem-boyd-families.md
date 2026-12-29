# Primitive periods in Salem–Boyd families

A Salem polynomial in a construction can display a multiple of the shortest period in its field. The least Salem number in the union of the fields from the twelve infinite length-six families of McKee and Smyth is Lehmer's number. For the two constructions used to measure the arithmetic mass in (DW1) and (AG4), the multiple is one. More generally, the multiple is bounded in every family obtained from a fixed nonreciprocal Pisot polynomial. This gives a uniform gap above one for **all Salem numbers in the fields of each such family**, with a constant depending on the seed. [The two tangent weights](the-limiting-distribution-of-the-two-salem-tangent-weights.md). [The plastic-number mass calculation](arithmetic-gaps-in-the-spectrum-of-coplanar-returns.md).

## A bound on each prime power in the index

Let $`\lambda>1`$ be a Salem number of degree $`n`$, let $`E=\mathbb Q(\lambda)`$, and assume $`\lambda=\beta^j`$ with $`\beta>1`$ in $`E`$. Let $`G\in\mathbb Z[X]`$ annihilate $`\lambda`$, write $`N=\deg G`$ and let $`S`$ be the sum of the absolute values of its coefficients. If $`p^a\Vert j`$ and $`G(\lambda^{1/p})\ne0`$, then
```math
                  p^a\le S\lambda^{N/(np)}.                         \tag{PU1}
```
The nonvanishing holds whenever $`\lambda`$ is the only root of $`G`$ in $`(1,\infty)`$. The bound accounts for the full multiplicity of each prime in the index.

Indeed, $`\beta`$ and its inverse are algebraic integers since their $`j`$th powers are units. Put $`\gamma=\beta^{j/p}`$. Both $`\beta`$ and $`\gamma`$ generate $`E`$ since their powers generate it. Their multiplication maps on the integer lattice of $`E`$ are integral. For an integral matrix $`T`$ one has the Gauss congruence
```math
 \mathrm{tr}(T^{p^a})\equiv\mathrm{tr}(T^{p^{a-1}})\pmod{p^a}.
```
For a direct proof, expand the trace in closed index words of length $`p^a`$ and group by cyclic rotation. An orbit of least period $`p^b`$ contributes $`p^b w^{p^{a-b}}`$ for its primitive word weight $`w\in\mathbb Z`$. For $`b=a`$ this vanishes modulo $`p^a`$. For $`b<a`$ the corresponding orbit in the shorter trace contributes $`p^b w^{p^{a-b-1}}`$, congruent by the integer Euler–Fermat congruence. Apply this to each exterior power of multiplication by $`\beta^{j/p^a}`$. The traces of these exterior powers give, up to sign, every coefficient of the characteristic polynomials for multiplication by $`\lambda`$ and $`\gamma`$. Those polynomials are their monic minimal polynomials, so
```math
                       H_\lambda\equiv H_\gamma\pmod{p^a}.
```
Monic division gives $`H_\lambda\mid G`$ over the integers. Thus $`G(\gamma)\in p^a O_E`$. Its nonzero absolute norm is at least $`p^{an}`$. On each embedding, $`|G(z)|\le S\max(1,|z|)^N`$. The product of $`\max(1,|z|)`$ over the conjugates of $`\gamma`$ is $`\lambda^{1/p}`$ because $`\gamma^p=\lambda`$ and both elements have degree $`n`$. This proves (PU1).

For example, if $`S\le6`$, $`N/n\le7/6`$ and $`\lambda\le2`$, then $`j\mid120`$ whenever $`G`$ has a unique exterior root. Indeed $`6\cdot2^{1/6}<7`$ excludes all primes at least seven. For $`p=2,3,5`$ the respective prime powers allowed by (PU1) divide $`8,3,5`$.

## Consequence for fixed seeds and polynomial length six

For a monic nonreciprocal irreducible Pisot polynomial $`A`$ with real Pisot root $`\theta`$, form $`G_m=X^m A\pm A^*`$, where $`A^*(X)=X^{\deg A}A(1/X)`$. For sufficiently large $`m`$ there is a unique exterior root $`\lambda_m`$, a Salem number converging to $`\theta`$. Its degree is $`n_m=\deg G_m-O_A(1)`$. Indeed the possible cyclotomic divisors form a fixed finite list. Each torsion root $`z`$ on this list is simple for large $`m`$ because the derivative at a zero can vanish only if $`m=z((A^*)'/A^*-A'/A)(z)`$. The denominators are nonzero on the unit circle. These family and cyclotomic results are given by McKee and Smyth. [*Short Salem polynomials*, Theorem 3 and Proposition 2.5](https://arxiv.org/pdf/2605.19013).

Let $`\beta_m`$ be the positive generator of the relative norm-one units at the expanding real embedding, and write $`\lambda_m=\beta_m^{j_m}`$. The length $`S`$ is at most twice the coefficient length of $`A`$. Since $`N/n_m`$ and $`\lambda_m`$ are bounded, (PU1) bounds every prime power exactly dividing $`j_m`$ by a constant $`B_A`$. Hence $`j_m`$ divides $`\mathrm{lcm}(1,\dots,\lfloor B_A\rfloor)`$ for all sufficiently large $`m`$. It follows that $`\inf_m\beta_m>1`$ on the Salem members of either family.

For completeness, put $`F=\mathbb Q(\lambda_m+\lambda_m^{-1})`$ and let $`\iota`$ be the nontrivial automorphism of $`E/F`$. The relative unit rank is one by Dirichlet's unit theorem, and a torsion unit positive at the distinguished real place is one. Any Salem number $`s>1`$ belonging to $`E\subset\mathbb R`$ has a nonreal conjugate on the unit circle. Extend that embedding of $`\mathbb Q(s)`$ to $`E`$. There complex conjugation acts as $`\iota`$ because $`F`$ is totally real and the extended embedding is nonreal. The identity $`s\iota(s)=1`$ follows from $`|\sigma(s)|=1`$. Thus $`s`$ is a positive power of $`\beta_m`$. This proves the stated fieldwise gap, including possible Salem elements initially given without a full-degree hypothesis. This cyclicity for all Salem elements of a given Salem field is Smyth’s Proposition 3. [Smyth, *Seventy years of Salem numbers*](https://webhomes.maths.ed.ac.uk/~chris/papers/Salem_survey290115.pdf#page=3).

In particular the union of fields generated by **any Salem number of shortness at most six** has a uniform Salem gap. Here shortness is the least coefficient length after multiplying the minimal polynomial by a product of cyclotomic polynomials. McKee and Smyth's Theorems 1–2 put all such numbers into twelve fixed-seed families and finitely many exceptions. The finiteness assertion in Theorem 2 is unconditional. Each of the finitely many remaining fields has a positive primitive period by the same rank-one argument. This reasoning allows the smaller unit in each field to have arbitrarily large polynomial shortness. [McKee and Smyth's classification](https://arxiv.org/pdf/2605.19013).

## Boundedly many terms in any iterate of bounded size

Let $`k\ge2`$. Suppose that $`\lambda=\beta^j`$ is Salem and that its minimal polynomial has a monic cyclotomic multiple with at most $`k`$ nonzero coefficients. Here $`\beta>1`$ lies in $`\mathbb Q(\lambda)`$. There exist positive constants $`c_k,C_k`$ depending only on $`k`$ such that
```math
                    \log\beta\ge c_k\exp(-C_k\lambda).                 \tag{PU3}
```
In particular, a uniform Salem gap holds in the union of fields generated by Salem numbers of **any fixed bounded shortness**. More generally the same fieldwise gap holds with bounded term count and an upper bound on the generating Salem number, even without a given bound on its coefficients. A sequence of primitive periods tending to zero would force the minimum number of terms to diverge simultaneously for every iterate in any fixed bounded real interval above one.

To prove (PU3), choose a monic cyclotomic multiple $`G`$ of the minimal polynomial whose degree $`N`$ is least among those with at most $`k`$ terms. Then $`N\le D_k n`$ for a constant depending only on $`k`$. To see this, apply Dobrowolski's Theorem 2 to the actual term count, taking the maximum of its two constants over counts up to $`k`$. If the cyclotomic part is too small to trigger it, then $`n>N/c_1`$. Otherwise its first conclusion gives $`G=G_0(X^l)`$ with $`\deg G_0\le c_2`$. A rotation by a nontrivial $`l`$th root of unity would supply another exterior root, so $`l=1`$ and $`N\le c_2`$. In the second conclusion, $`G`$ has a factorization $`G=UQ`$ with $`U`$ a nonconstant product of dilated cyclotomics whose first positive exponent is at least $`\deg Q`$. Every coefficient of $`Q`$ below its leading term therefore occurs in $`G`$ up to sign, and $`G`$ has its own leading term above that range. Thus the monic polynomial $`Q`$ has at most $`k`$ terms, has the same unique noncyclotomic factor, and has strictly smaller degree. This contradicts minimality. Theorem 1 in the same paper yields $`\log\lambda\ge c_k>0`$ since $`M(G)=\lambda`$. [Dobrowolski, *Mahler's measure of a polynomial in terms of the number of its monomials*](https://www.impan.pl/shop/publication/transaction/download/product/83526).

The coefficient bound of Akhtari and Vaaler gives $`S\le 2^{k-1}M(G)=2^{k-1}\lambda`$ on summing their binomial bounds over the ordered nonzero coefficients. By (PU1), each $`p^a\Vert j`$ satisfies $`p^a\le2^{k-1}\lambda^{1+D_k/p}`$. For $`p>D_k\log\lambda`$ this is at most $`2^{k-1}e\lambda`$, so the product of these prime powers divides the least common multiple of all integers up to $`\lfloor2^{k-1}e\lambda\rfloor`$. Its logarithm is $`O_k(\lambda)`$ by the Chebyshev estimate. There are at most $`D_k\log\lambda`$ remaining primes. Each contributes $`O_k(\log(2\lambda))`$ to $`\log j`$, so their total is also $`O_k(\lambda)`$. Now $`\log\beta=(\log\lambda)/j`$ proves (PU3). For bounded shortness $`S_0`$, a presenting polynomial has at most $`S_0`$ terms and $`\lambda=M(G)\le S_0`$ by Jensen's formula on the unit circle. For the fieldwise conclusion use the relative unit argument above. [Akhtari and Vaaler, Theorem 1.1](https://arxiv.org/pdf/1810.12413).

The same argument gives a rate for the growth of the term count. Fix $`B>1`$ and let $`L=\log\beta\to0`$. Uniformly for every $`j`$ with $`\beta^j\le B`$, the number $`k`$ of terms in any cyclotomic multiple presenting $`\beta^j`$ satisfies
```math
             k\ge\left(\frac4{\log 3}-o_B(1)\right)
                         \log\log\log(1/L).                            \tag{PU6}
```
Indeed all presentations in the degree-minimization argument have reciprocal exponents. The explicit reciprocal bounds in Dobrowolski's Theorem 2 allow $`\log D_k=O(3^{k/4}k^2\log k)`$. For $`\lambda\le B`$, the large primes in the preceding least common multiple contribute $`O_B(2^k)`$ to $`\log j`$. At most $`O_B(D_k)`$ small primes each contribute $`O_B(k+D_k)`$. Theorem 1 also gives $`-\log\log\lambda\le O(3^{k/4}k^2\log k)`$. Thus $`\log(1/L)=\log j-\log\log\lambda\le\exp(O_B(3^{k/4}k^2\log k))`$. Taking two logarithms proves (PU6), using $`k\to\infty`$ from (PU3).

## The family approaching two

In (HS5), $`G_m=X^m(X-2)-(1-2X)`$, $`m=314+420k`$ with $`k\ge0`$, and its Salem factor $`H_m=G_m/((X-1)\Phi_6)`$ has degree $`m-2`$. Here $`1<\lambda_m<2`$, $`S=6`$ and $`N/n=(m+1)/(m-2)\le7/6`$. It remains to exclude powers with prime exponent two, three or five.

* A square root in $`E`$ would have relative norm one since its norm squares to one and is positive at a complex-over-real place. Then $`\lambda_m+\lambda_m^{-1}+2`$ would be a square in $`F`$. The local Hilbert signs in (HS6) rule this out. [Construction and signs (HS5)–(HS6)](a-half-period-symmetry-of-the-minimizing-salem-form.md#an-infinite-salem-family-with-two-opposite-local-signs).
* Modulo two, $`G_m=X^{m+1}-1`$ is squarefree. A root of order five survives in $`H_m`$ and determines a completion with residue field $`\mathbb F_{16}`$, since two has order four modulo five. The image of the fifth-power map on its multiplicative group has order three, so it cannot contain this root.
* Modulo three, $`G_m=(X+1)(X^m-1)`$ and $`3\nmid m`$. Choose a root $`z`$ of exact order $`m`$. It survives the removed factors and is simple. In the unramified extension of $`\mathbb Q_3`$ with residue field $`\mathbb F_3(z)`$, Hensel lifting gives an embedding of $`E`$ taking $`\lambda_m`$ to the lift of this root. Its Teichmüller representative $`Z=[z]`$ satisfies $`Z^m=1`$. A cube of a unit in this extension is congruent modulo nine to the Teichmüller representative of its residue, because $`(1+3u)^3\equiv1\bmod9`$. But $`G_m(Z)=3(Z-1)`$ has valuation exactly one. The lifted root cannot be a cube.

Consequently $`j_m=1`$ at every index in (HS5), including all the fields in (DW1). The variation of their arithmetic masses occurs at primitive periods tending to $`\log2`$.

## Testing small primes for a fixed rational function

Write $`G_m=X^m A-B`$ for fixed integral polynomials, and set $`s=\deg A+\deg B`$. Assume that $`A,B`$ have nonzero reductions modulo a prime $`\ell`$ and that $`X\phi'/\phi`$ is nonconstant in $`\mathbb F_\ell(X)`$, where $`\phi=B/A`$ is reduced modulo $`\ell`$. If a nonzero algebraic unit $`\lambda`$ with monic degree-$`n`$ minimal polynomial dividing $`G_m`$ is an $`\ell`$th power in its own field, then
```math
                             n\le(\ell+2)s.                           \tag{PU2}
```
The proof uses the second residue digit of simple roots. Voloch used this Frobenius calculation on plane curves to bound roots of unity close to a curve. On a rational graph one can check the required nonvanishing directly, also for small primes. [Voloch, *Plane curves and p-adic roots of unity*](https://www.math.canterbury.ac.nz/~f.voloch/Pdfs/torgm.pdf).

The polynomial $`W_m=mAB+X(A'B-AB')`$ equals $`XA G_m'-(mA+XA')G_m`$. It has degree at most $`s`$ and is nonzero modulo $`\ell`$ because $`W_m/(AB)=m-X\phi'/\phi`$. Thus $`\deg\gcd(\bar G_m,\bar G_m')\le s`$, and the repeated roots of $`\bar G_m`$ account for at most $`2s`$ of its degree counted with multiplicity. Indeed a multiplicity $`k\ge2`$ contributes at least $`k-1\ge k/2`$ to the gcd. There are at least $`n-2s`$ distinct roots of the minimal polynomial's reduction that are simple roots of $`\bar G_m`$.

For each such $`z`$, work in the unramified local field with residue field $`\mathbb F_\ell(z)`$. The simple root lifts to an embedded copy of $`\lambda`$. If $`\lambda`$ is an $`\ell`$th power in its own field, its lift is congruent to $`Z=[z]`$ modulo $`\ell^2`$, by the binomial expansion on principal units. Therefore $`Z^m A(Z)\equiv B(Z)\bmod\ell^2`$. The unramified Frobenius gives the same congruence at $`Z^\ell`$. Eliminating $`Z^{m\ell}`$ shows that $`z`$ is a zero of the reduction of
```math
             C_\ell(X)=
       \frac{B(X)^\ell A(X^\ell)-A(X)^\ell B(X^\ell)}{\ell}
       \ \in\mathbb Z[X],\qquad \deg C_\ell\le s\ell .
```
Its reduction is nonzero. Otherwise for the integral rational function $`\phi=B/A`$ we would have $`\phi(X^\ell)\equiv\phi(X)^\ell\bmod\ell^2`$ after inverting both denominators. Differentiate, divide by $`\ell`$ and reduce; this gives $`X^{\ell-1}\phi'(X)^\ell=\phi(X)^{\ell-1}\phi'(X)`$. Since $`\phi'\ne0`$ we get $`(X\phi'/\phi)^{\ell-1}=1`$ in the rational function field, contrary to nonconstancy. Counting the zeros of $`\bar C_\ell`$ proves (PU2).

For the plastic number take $`A=X^3-X-1`$, $`B=\pm(1-X^2-X^3)`$. At a root $`r`$ of $`A`$ the reciprocal evaluates to $`-r(r+1)`$, and $`A(0)=A(-1)=-1`$, so these polynomials stay relatively prime. For $`\ell=2,3,5`$ the discriminant $`-23`$ of $`A`$ is a unit. Each root is nonzero and gives a simple pole of $`\phi`$, hence a pole of $`X\phi'/\phi`$. By (PU2) no such power is possible for $`n>42`$. Along both sign families $`n=m+O(1)`$, $`\lambda_m\to\theta<2`$ and $`S\le6`$. Equation (PU1) excludes every other prime for sufficiently large $`m`$. Thus the primitive periods on both branches tend to $`\log\theta`$, where $`\theta^3=\theta+1`$. [Salem factors of the plastic families](the-first-exponential-period-for-the-plastic-salem-family.md). [The opposite sign](changing-the-sign-of-the-first-exponential-salem-period.md).

## A congruence in the full ring of integers

The fixed polynomial $`C_p`$ gives a stronger test at a prime $`p`$, even when most roots of $`G_m`$ coalesce after reduction. Only $`\bar C_p\ne0`$ is required. Suppose $`\lambda=\gamma^p`$ with $`\gamma>1`$ in its Salem field of degree $`n`$. Then
```math
                         C_p(\gamma)\in p O_E.                        \tag{PU4}
```
By the characteristic-polynomial congruence used in (PU1), $`G_m(\gamma)\in p O_E`$. Thus $`B(\gamma)^p\equiv\gamma^{mp}A(\gamma)^p\bmod p^2O_E`$, by the binomial expansion. Multiplying by $`A(\gamma^p)`$ and using $`\gamma^{mp}A(\gamma^p)=B(\gamma^p)`$ proves (PU4). Divisibility here is by the rational integer $`p`$ and holds with the full ramification multiplicity.

If $`\bar C_p`$ is a nonzero monomial, (PU4) already contradicts invertibility of $`\gamma`$ modulo $`pO_E`$. Otherwise remove the largest power of $`X`$ from $`\bar C_p`$, obtaining a nonconstant $`D_p`$ with nonzero constant term. Let $`b`$ be the order of $`X`$ in the unit group of the finite algebra $`\mathbb F_p[X]/(D_p)`$. Evaluation at the unit $`\gamma\bmod pO_E`$ gives $`\gamma^b\equiv1\bmod pO_E`$. Hence $`\gamma^{bp}-1\in p^2O_E`$. Taking its nonzero norm gives
```math
                  p^{2n}\le 2^n\lambda^b,\qquad
                  n\le\frac{b\log\lambda}{\log(p^2/2)}.               \tag{PU5}
```
All constants here come from the fixed rational graph and $`p`$. In particular a bounded family with $`n\to\infty`$ eventually admits no such $`p`$th root. The finite algebra retains the multiplicities of the roots of $`D_p`$.

This proves eventual **primitivity on all twelve infinite families of shortness six**. In McKee and Smyth's Theorem 2 the six seeds are
```math
 X-2,\quad X^2-X-1,\quad X^3-X-1,\quad X^3-X^2-1,\quad
 X^4-X^3-1,\quad X^5-X^4-1,
```
each with either sign of $`B=A^*`$. The last seed contains $`\Phi_6`$ times the plastic seed; removing the fixed cyclotomic factor reduces it to that construction. In each case $`N/n\to1`$, and the exterior root tends to a number at most two. For large indices use $`N/n\le7/6`$ and $`\lambda\le21/10`$. The inequality $`6(21/10)^{1/6}<7`$ excludes every $`p\ge7`$ by (PU1). For $`p=2,3,5`$ one can check all instances of (PU4) directly by expanding the fixed polynomials. In the order of the six seeds above, the integer contents of $`C_p`$ are as follows. Contents are positive greatest common divisors of all coefficients.

| Prime and sign in $`B`$ | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- |
| Two, $`B=+A^*`$ | 3 | 1 | 1 | 1 | 1 | 1 |
| Two, $`B=-A^*`$ | 1 | 1 | 1 | 1 | 1 | 1 |
| Three, either sign | 2 | 2 | 1 | 1 | 1 | 1 |
| Five, either sign | 6 | 2 | 1 | 1 | 1 | 1 |

Each entry is prime to the indicated prime. Equations (PU4)–(PU5) therefore exclude all remaining powers for large indices. The [exact verifier](verify_salem_power_exclusion.py) computes these polynomials, their contents and the finite-algebra annihilator, and checks the characteristic-polynomial congruences.

It follows from the finite exceptional set in McKee and Smyth's classification that **all but finitely many Salem numbers of shortness at most six are the smallest Salem numbers of their fields**. The finite exceptional set includes any small nonprimitive indices on the listed branches. The limiting values of the primitive generators as the field degree tends to infinity are exactly the five distinct Pisot roots of the displayed seeds. This sharpens the familywise lower bound to an identification of all accumulation points of these primitive periods after taking logarithms. [Classification and limiting roots](https://arxiv.org/pdf/2605.19013).

## The sharp minimum over the twelve families of fields

Let $`\Lambda`$ be Lehmer's number, the exterior root of
```math
 X^{10}+X^9-X^7-X^6-X^5-X^4-X^3+X+1.
```
Every Salem number in every field generated by any Salem member of the twelve families is **at least** $`\Lambda`$. Equality occurs in the negative plastic branch at $`m=8`$. Here the signs label $`G_m=X^mA\pm A^*`$. The following calculation determines exactly when a displayed generator in those families fails to be primitive.

For the five distinct seeds, the maximum total cyclotomic degrees on the positive and negative branches are $`(2,3),(5,5),(12,16),(8,10),(17,20)`$, respectively. The verifier finds the possible orders by testing the torsion conjugates $`-X,X^2,-X^2`$, determines the admissible indices by cyclotomic division, and tests repeated roots using $`mAB+X(A'B-AB')`$. For example on the negative branch of $`X^3-X^2-1`$ one has $`G_m(-1)=-3((-1)^m+1)`$, which gives $`\Phi_2`$ precisely at odd indices. The cyclotomic roots are simple at all Salem indices. Maximizing the sum of the degrees $`\varphi(d)`$ over a period gives the stated pairs and $`N\le n+20`$.

At $`x=5/2`$, each seed is positive and $`G_m(x)>0`$ at each initial index in Table 3. The value remains positive as $`m`$ increases. The unique simple exterior root is therefore below $`5/2`$. When $`n\ge58`$ one has $`m\ge54`$, and the same test at $`21/10`$ gives $`\lambda<21/10`$ on all branches. [Cyclotomic factors, signs and initial indices in Table 3](https://arxiv.org/pdf/2605.19013#page=17).

For $`n\ge58`$, (PU1) excludes all primes at least seven since $`6(21/10)^{(1+20/58)/7}<7`$. For primes two, three and five, the logarithmic derivative in (PU2) is nonconstant for the reduced seeds with three exceptions. They are the linear seed at two and three, and the quadratic seed at two. In the nonconstant cases (PU2) gives $`n\le(5+2)\cdot8=56`$ if a power occurs. In the three exceptional cases the orders $`b`$ in (PU5), in the order $`B=-A^*,+A^*`$, are $`(6,4),(6,6),(6,12)`$, respectively. Equation (PU5) then gives $`n<14`$. This proves primitivity in every degree above 56, since Salem degrees are even.

For $`4\le n\le56`$, the degree bound gives $`m\le76`$ and $`N/n\le6`$. The inequality $`6(5/2)^{6/11}<11`$ excludes primes at least eleven. For each of the four remaining primes a simple root of $`H_\lambda`$ at a finite prime with non-$`p`$th-power residue excludes a $`p`$th root in the Salem field. The simple root gives an embedding into the corresponding unramified local field by Hensel's lemma. For the remaining cases one can factor $`H_\lambda(X^p)`$ over $`\mathbb Q`$. By Capelli's lemma and the binomial irreducibility criterion for prime $`p`$, reducibility is equivalent to $`\lambda`$ being a $`p`$th power in its own field. The [PARI/GP verifier](verify_short_salem_branch_powers.gp) reproduces the degree cutoff and checks all 536 presentations in that range. Residue witnesses settle 2,141 of the 2,144 prime tests. The three remaining presentations all have positive sign and are squares:

| Seed | Index $`m`$ | Positive square root |
| --- | --- | --- |
| $`X^3-X-1`$ | 8 | Lehmer's number |
| $`X^3-X^2-1`$ | 11 | Exterior root of $`X^{10}-X^6-X^5-X^4+1`$ |
| $`X^4-X^3-1`$ | 17 | Lehmer's number |

The quintic duplicates the first row at $`m=8`$. The two positive square roots themselves occur at $`m=8`$ in the negative plastic branch and at $`m=7`$ in the negative quartic branch. Both are primitive by the same test. Thus each exceptional index is exactly two.

It remains to compare the primitive values. For every reduced seed, $`A^*(x)<0`$ at $`x>1`$. The positive-branch generator exceeds its seed root $`\theta`$ by the sign at $`\theta`$. On the negative branch $`G_m(x)>0`$ for $`x\ge\theta`$, and $`G_{m+1}(\lambda_m)=(\lambda_m-1)\lambda_m^m A(\lambda_m)<0`$. The negative-branch generators increase strictly from the first Salem index. At their five first indices $`m=4,5,8,6,7`$, the signs at $`6/5`$ are respectively negative, negative, positive, negative and negative. The third value is $`\Lambda<6/5`$ and the other four exceed $`6/5`$. All five seed roots exceed $`6/5`$. Both exceptional square roots are included among the five negative-branch values. This proves the stated sharp lower bound by the cyclicity of the Salem numbers in each field. The finite sporadic presentations outside these twelve branches are covered by (PU3); the exact minimum proved here concerns the union of the branch fields.

For a potential sequence approaching one, (PU3) forces the term count to grow at every bounded iterate. A bound on this complexity across arbitrary Salem fields, or a period estimate that tolerates its growth, is still missing.
