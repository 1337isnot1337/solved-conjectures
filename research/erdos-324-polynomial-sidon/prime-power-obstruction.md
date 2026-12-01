# A prime-power obstruction for pure prime-degree collisions

[Erdős #324 research](README.md) · [Primitive shape](primitive-shape.md) · [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202)

Let $`\ell\geq5`$ be prime and suppose $`a^\ell+b^\ell=c^\ell+d^\ell=N`$, with positive integer inputs and distinct unordered pairs. Sort each pair so $`a\lt b,\ c\lt d`$, and put $`H=\max(a,b,c,d)`$ and $`J=\lfloor\sqrt{2\ell}\rfloor`$.

If a prime power $`p^k\mid N`$ with $`p\nmid abcd`$ exceeds $`2H^J`$, the ratios $`a/b`$ and $`c/d`$ are multiplicatively dependent. This cannot happen when both pairs are primitive. In particular every prime power in a collision with primitive pairs is at most $`2H^J`$.

## Short multiplicative relations modulo the prime power

Modulo $`p^k`$, $`-a/b`$ and $`-c/d`$ are $`\ell`$-th roots of unity. They generate a group of order at most $`\ell`$, since the unit group is cyclic for odd $`p`$ and is a 2-group for $`p=2`$. Thus the kernel of

```math
(i,j)\longmapsto (-a/b)^i(-c/d)^j
```

is a lattice in $`\mathbb Z^2`$ of covolume at most $`\ell`$. The diamond $`|i|+|j|\leq R`$ has area $`2R^2`$. Choose $`\sqrt{2\ell}\lt R\lt J+1`$, and apply Minkowski's convex body theorem to find a nonzero kernel element with $`|i|+|j|\leq J`$.

Clearing the denominators expresses the congruence as equality of two signed numbers modulo $`p^k`$, each of magnitude at most $`H^J`$. If $`p^k\gt2H^J`$, they agree as integers, so their signs agree and $`(a/b)^i(c/d)^j=1`$ in $`\mathbb Q`$. Both $`i,j`$ are nonzero since the ratios are strictly between zero and one.

Choose coprime positive integers $`u\lt v`$, coprime positive exponents $`r,s`$ with $`r+s\leq J`$, and positive integer scales $`A,B`$ so that $`(a,b)=A(u^r,v^r)`$ and $`(c,d)=B(u^s,v^s)`$. To obtain these, divide the integer relation between the exponent vectors of the two rational ratios by its common gcd, and then use coprimality of the reduced coefficients to divide each exponent vector by its corresponding coefficient. If $`r=s`$, equality of the sums forces $`A=B`$, giving the same pair.

When both pairs are primitive, $`A=B=1`$, and the sums $`u^{r\ell}+v^{r\ell}`$ increase strictly with $`r`$. So multiplicative dependence is impossible in that case.

## The remaining dependence case

More generally the equality gives

```math
A^\ell(u^{r\ell}+v^{r\ell})=B^\ell(u^{s\ell}+v^{s\ell}).
```

For a divisor of the two parenthesized sums, $`u,v`$ are units modulo that divisor. With $`z=(u/v)^\ell`$, the congruences $`z^r=z^s=-1`$ and coprimality of $`r,s`$ give $`z^2=1`$. If one exponent is even this forces the common divisor to divide 2. If both are odd, a Bézout relation between them has coefficient sum odd, so it gives $`z=-1`$ modulo the common divisor. Hence the gcd of the two sums is exactly $`u^\ell+v^\ell`$.

In the first case, the common gcd is 1 or 2. After removing it, the two sums are coprime, and the displayed equality makes each reduced sum an $`\ell`$-th power. Thus one obtains a positive solution of $`x^\ell+y^\ell=z^\ell`$ or $`x^\ell+y^\ell=2z^\ell`$ with $`x\ne y`$, excluded by Fermat's Last Theorem and Darmon–Merel. Thus any dependent collision must use distinct odd exponents. Since $`p\nmid abcd`$, the original prime power must then divide $`u^\ell+v^\ell`$, and $`v^{\max(r,s)}\leq H`$. In particular $`p^k\leq2H^{\ell/3}`$. [Darmon and Merel, *Winding quotients and some variants of Fermat’s Last Theorem*](https://www.math.mcgill.ca/darmon/pub/Articles/Research/18.Merel/paper.pdf).

## A consequence for primitive pairs

For the pair containing $`H`$, the cyclotomic factor $`S=N/(a+b)`$ after relabeling satisfies $`S\geq H^{\ell-1}/2`$. If $`\ell\mid S`$, its valuation in $`S`$ is exactly one by the odd-exponent lifting formula for coprime $`a,b`$. Every other prime dividing $`S`$ is $`1\bmod 2\ell`$, since $`-a/b`$ then has order $`\ell`$ modulo that prime. Hence if both pairs are primitive, $`S`$ requires at least

```math
\left\lceil \frac{(\ell-1)\log H-\log(2\ell)}
                         {J\log H+\log 2}\right\rceil
```

distinct prime divisors other than $`\ell`$. This bound follows by bounding the entire prime-power part of each by $`2H^J`$. The route leaves sums with many smaller prime-power parts and collisions whose pairs have nontrivial internal gcds.

The same lower bound holds for the number of distinct logarithm classes among those primes. For each prime power $`p^k`$ in $`S`$ with $`p\ne\ell`$, the first signed ratio has order $`\ell`$ modulo $`p^k`$, so the second signed ratio is a unique power of the first with exponent $`j\bmod\ell`$. Put all prime powers with a given $`j`$ into one modulus $`M_j`$. The image of the same lattice map modulo $`M_j`$ still has order $`\ell`$, because the relation is the same at every factor. The short-vector argument gives $`M_j\leq2H^J`$ for primitive pairs. The product of the nonempty $`M_j`$ is $`S`$ with its possible factor $`\ell`$ removed, yielding the claimed lower bound on the number of classes.


## Finiteness and an Eisenstein restriction in the dependent case

For each fixed prime $`\ell\geq5`$ and fixed bound on $`r+s`$, there are only finitely many primitive positive dependent collisions. Here primitive refers to the gcd of all four entries. It follows that, for all sufficiently large primitive collisions, the original bound $`2H^{\lfloor\sqrt{2\ell}\rfloor}`$ applies to every prime power of $`N`$ coprime to the four entries, including when the individual pairs have nontrivial gcds.

Indeed the preceding argument leaves only coprime, distinct odd $`r,s`$. Since the two sums have gcd $`u^\ell+v^\ell`$, after dividing by this gcd their quotients are coprime and both are $`\ell`$-th powers. Choose one exponent $`j\in\{r,s\}`$ greater than one. The quotient then gives a rational point on
```math
Y^\ell=\frac{Z^{j\ell}+1}{Z^\ell+1},\qquad Z=u/v .
```
The right side is a polynomial of degree $`L=(j-1)\ell`$ with simple roots. Each of its $`L`$ roots is fully ramified for the degree-$`\ell`$ cover of the $`Z`$-line, and infinity is unramified. Riemann–Hurwitz gives genus $`(\ell-1)(L-2)/2`$, which is greater than one. Faltings' theorem leaves finitely many $`u/v`$ for each $`j`$. For each coprime positive $`u,v`$ and fixed $`r,s`$, the equality of sums fixes $`A/B`$. There is only one positive coprime pair $`A,B`$ with that ratio. There are finitely many allowed exponents under the bound. [Darmon and Granville for this use of superelliptic curves](https://doi.org/10.1112/blms/27.6.513).

For $`\ell\in\{5,7,11\}`$, neither exponent of a dependent collision can equal 3. Such an exponent would require $`u^{2\ell}-u^\ell v^\ell+v^{2\ell}=W^\ell`$. The factors $`u^\ell+\omega v^\ell`$ and $`u^\ell+\omega^2v^\ell`$, for $`\omega`$ a primitive cube root of unity, are coprime in the Eisenstein integers except possibly at the prime above 3. That prime cannot occur: if $`3\mid u^\ell+v^\ell`$, the valuation of $`(u^{3\ell}+v^{3\ell})/(u^\ell+v^\ell)`$ at 3 is exactly 1 by lifting the odd exponent 3, and otherwise the quotient is a unit at 3. The Eisenstein integers are principal, and all their units are $`\ell`$-th powers. Thus $`u^\ell+\omega v^\ell=z^\ell`$ for an Eisenstein integer $`z`$. Taking an $`\ell`$-th root $`\xi`$ of $`\omega`$ among the units gives the point $`(u/z,\xi v/z,1)`$ on the Fermat curve of degree $`\ell`$ over $`\mathbb Q(\omega)`$. By Gross and Rohrlich the only points with both affine coordinates nonzero on this field have both coordinates of complex absolute value one. Our two absolute values are unequal since $`u\lt v`$. [Gross and Rohrlich, Theorem 5.1](https://doi.org/10.1007/BF01403161).

The same calculation gives a restriction for these three prime degrees when every input is congruent to one unit modulo 3. Then $`(u/v)^r\equiv(u/v)^s\equiv1\bmod3`$, so $`u\equiv v\bmod3`$. Suppose one odd exponent is $`3t`$, and $`t`$ has no prime factor congruent to $`1\bmod6`$. Set $`U=u^\ell,V=v^\ell`$. The factor $`U^2-UV+V^2`$ of $`(U^{3t}+V^{3t})/(U+V)`$ is prime to 3, and its other prime divisors are $`1\bmod6`$. A prime divisor of that factor can divide $`((U^3)^t+(V^3)^t)/(U^3+V^3)`$ only if it divides $`t`$, by reducing the alternating geometric sum at $`U^3=-V^3`$. Thus the two factors are coprime, and the first must itself be an $`\ell`$-th power. The Eisenstein argument again rules this out. These statements leave multiplicatively independent ratios and dependent ratios with other exponent patterns.
