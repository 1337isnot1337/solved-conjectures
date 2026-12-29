# Large integral trace differences on every prime-power tower

Let $`P`$ be the minimal polynomial of a nontorsion algebraic unit, of degree $`D`$ and logarithmic Mahler measure $`L`$. Write $`T_n=\sum_i\alpha_i^n`$ for the power sums of its conjugates and $`P^{[q]}(X)=\prod_i(X-\alpha_i^q)`$, retaining multiplicities. Assume $`0<L\le1/6`$, or that $`P`$ is reciprocal and $`0<L\le1`$. The following statements hold for all sufficiently large $`D`$, uniformly in the polynomial.

* For **every** prime power $`q=p^e\ge1600DL`$, the first $`\lceil160DL^2\rceil`$ power sums of $`P^{[q]}`$ and $`P^{[q/p]}`$ contain a difference of absolute value at least $`\exp(q/(2\sqrt{80D}))`$. In particular, among the first $`\min(D,\lceil160DL^2\rceil)`$ coefficients after the leading terms there is a difference divisible by $`q`$ and different from zero.
* For **every** integer $`q\ge1600DL`$, some multiple $`n=qj`$ with $`j\le160DL^2`$ has integral Möbius transform
```math
           \left|\frac1n\sum_{u\mid n}\mu(n/u)T_u\right|
                   \ \ge\ \exp\!\left(\frac{q}{2\sqrt{80D}}\right).
```
* Consequently any sequence of units with $`L\to0`$ must have an exponentially large prime-power trace difference for every prime power $`D\le q\le2D`$, at an index $`j=o(D)`$ in the two powered polynomials. An upper bound $`\exp(o(\sqrt D))`$ for the absolute differences through $`\delta D`$ at even one such prime power, for fixed $`\delta>0`$, gives a uniform Mahler gap for that class.

No initial estimates for the traces, lower bound on the house, or condition on the number of nonreal expanding places enter these statements. Their restriction for unrestricted Lehmer is that no such upper bound on the differences is known for an arbitrary input.

## The active roots

Put $`\ell_i=\log|\alpha_i|`$, $`H=\max_i\ell_i`$ and $`E=\sum_i(\ell_i^+)^2`$. Define
```math
           a=\frac{E}{2L},\qquad s=\#\{i:\ell_i>a\}.
```
Then $`H\ge E/L=2a`$. The omitted positive logarithms contribute at most $`aL=E/2`$ to $`E`$. Consequently
```math
        1\le s\le\frac{2L^2}{E},\qquad sH^2\ge E/2,
        \qquad sH\ge\sqrt{E/2}.
```
The disk-and-slit inequality gives $`E\ge (1-3L)_+^2/(10D)`$. In the reciprocal case the positive and negative square sums are equal and their sum is at least $`1/(10D)`$. Thus under either hypothesis $`E\ge1/(40D)`$ and $`s\le80DL^2`$. [Quadratic estimate, with the proof through degree drops](a-quadratic-lehmer-bound-from-the-capacity-of-a-disk-and-radial-slits.md).

The following explicit conditions suffice at any degree for the analytic part of the proof:
```math
           qH\ge4\log(16e),\qquad
           q\sqrt{E/2}\ge4\log(4D^2q).
```
For the first condition use $`H\ge E/L`$ at $`q\ge1600DL`$. For the second, at $`q=\lceil1600DL\rceil`$ the left side is at least a constant times $`\sqrt D\,L`$ and the right side is $`O(\log D)`$. Dobrowolski's bound gives $`\sqrt D\,L/\log D\to\infty`$ uniformly as $`D\to\infty`$. The ratio $`q/\log(4D^2q)`$ is increasing for $`q\ge1`$. [Dobrowolski's lower bound](https://doi.org/10.4064/aa-34-4-391-401).

Apply Turán's second main theorem with all coefficients one to the $`s`$ numbers $`(\alpha_i/e^H)^q`$ from the active roots. Their largest modulus is one. For some $`s<j\le2s`$, putting $`n=qj`$ gives
```math
      \left|\sum_{\ell_i>a}\alpha_i^n\right|
            \ge2e^{nH}(16e)^{-s}\ge2e^{3nH/4}.
```
The other roots contribute at most $`D e^{nH/2}`$. Every proper divisor $`u\mid n`$ satisfies $`u\le n/2`$, so $`|T_u|\le D e^{nH/2}`$ as well. Since $`n\le2Dq`$ and $`nH\ge q\sqrt{E/2}`$, the total of the discarded contribution and the absolute values of **all** proper-divisor traces is at most $`(n+1)D e^{nH/2}\le e^{3nH/4}`$. As a result, both $`|T_n-T_{n/p}|`$ for every prime $`p\mid n`$ and $`|\sum_{u\mid n}\mu(n/u)T_u|`$ are at least $`e^{3nH/4}`$. Dividing the latter by $`n\le e^{nH/4}`$ gives the claimed bound. The same index works for all prime divisors of $`n`$. [Turán's theorem, Appendix K.2](https://personal.science.psu.edu/rcv4/571s25/Vol3.pdf#page=342). [Application to a prescribed bounded-trace interval](a-mahler-lower-bound-from-initial-power-sums-and-exterior-directions.md).

For an elementary integrality check, factor the series $`\prod_i(1-\alpha_i X)`$ formally as $`\prod_{n\ge1}(1-X^n)^{A_n}`$. Matching successive coefficients gives $`A_n\in\mathbb Z`$, and logarithmic differentiation gives $`T_n=\sum_{u\mid n}u A_u`$. Thus $`A_n`$ is exactly the Möbius transform above and $`T_{p^e j}\equiv T_{p^{e-1}j}\pmod {p^{e+v_p(j)}}`$. For each coefficient of the two powered polynomials apply the same congruence with $`j=1`$ to the companion matrix's appropriate exterior power, whose eigenvalues are the corresponding products of conjugates. Newton's identities ensure that a difference at the $`j`$th power sum entails a differing coefficient through degree $`\min(j,D)`$ in the reversed polynomials. [Byszewski, Graff and Ward, Section 4](https://doi.org/10.1112/blms.12531).

## Torsion orders required to match the traces

Suppose a product of cyclotomic polynomials $`U=\prod_m\Phi_m^{c_m}`$, with nonnegative integer multiplicities, has its first $`t`$ traces equal to those of $`P`$ or their negatives, with the same sign throughout. The negative choice is equivalent to the first $`t`$ power sums of $`P U`$ vanishing. For a factor $`\Phi_m`$, the reversed polynomial normalized to constant term one has exponent $`\mu(m/n)`$ on the factor $`1-X^n`$ in its formal Euler product when $`n\mid m`$, and zero otherwise. Hence at any witness $`n=qj\le t`$,
```math
           \sum_{q\mid m}c_m\ \ge\ \sum_{n\mid m}c_m \ge |A_n|\ \ge \exp\!\left(\frac{q}{2\sqrt{80D}}\right).
```
In particular set $`x=\lfloor t/(2s)\rfloor`$ and $`q_0=\lceil1600DL\rceil`$. If $`x\ge2q_0`$, every integer from $`\lceil x/2\rceil`$ through $`x`$ divides an actual torsion order. Each positive integer at most $`x`$ has a multiple in that interval. The conductor $`\mathop{\mathrm{lcm}}\{m:c_m>0\}`$ is therefore divisible by $`\mathop{\mathrm{lcm}}(1,\ldots,x)`$. The condition already holds at a horizon $`t=O(D^2 L^3)`$ with a sufficiently large absolute implied constant in growing degrees.

Taking all primes $`q_0\le p\le2q_0`$ gives $`\gg DL/\log(2D)`$ distinct witness indices at this horizon: their multipliers $`j\le160DL^2<q_0`$ cannot contain another of these primes. Every one requires exponentially many cyclotomic factors with order divisible by its corresponding prime. The multiplicities do not have to come from disjoint sets of orders. The conclusion about their conductor complements the estimates for the least total degree of a padding with the required traces. [Cyclotomic trace cancellation and its degree cost](the-degree-cost-of-cyclotomic-trace-cancellation.md).

## The multiplier can grow linearly at fixed measure

Fix the Lehmer polynomial $`S=X^{10}+X^9-X^7-X^6-X^5-X^4-X^3+X+1`$ and its real root $`\lambda>1`$. For every sufficiently large prime $`m`$, the polynomial $`S(X^m)`$ is irreducible of degree $`10m`$ and has the same measure. Indeed the non-torsion unit $`\lambda`$ is an $`m`$th power in the fixed field $`K=\mathbb Q(\lambda)`$ for only finitely many primes, by finite generation of its units. Choose a root $`\gamma^m=\lambda`$. If $`r=[K(\gamma):K]<m`$, taking relative norms makes $`\lambda^r`$ an $`m`$th power in $`K`$. Bézout's identity and $`\gcd(r,m)=1`$ then make $`\lambda`$ an $`m`$th power as well. Hence the relative degree is $`m`$ and the absolute degree is $`10m`$.

For these full fibers the power sum at any index not divisible by $`m`$ vanishes. So does its Möbius transform, since every divisor also avoids multiples of $`m`$. At any dyadic stride $`q\ge2`$ for odd $`m`$ a nonzero trace difference or nonzero Möbius transform at $`qj`$ requires $`m\mid j`$. Thus the factor $`D`$ in the bound for $`j`$ cannot be replaced by $`o(D)`$ uniformly with the measure fixed, even when $`q`$ is taken arbitrarily large.

For example, $`S(X^3)`$ is irreducible. At $`q=1024`$ and $`j=6`$ its integer $`A_{6144}`$ above has 142 decimal digits. The residues of $`T_{6144}`$ and $`A_{6144}`$ modulo $`1000000007`$ are $`741053337`$ and $`705874013`$ respectively. These can be computed exactly by taking the trace of $`X^u`$ modulo $`S(X^3)`$ for the divisors $`u`$ of $`6144`$ and applying the displayed Möbius formula.
