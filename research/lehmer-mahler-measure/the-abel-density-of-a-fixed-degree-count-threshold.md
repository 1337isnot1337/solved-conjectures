# The Abel density of a fixed degree-count threshold

For $`0<\gamma<1`$, let $`a_d(\gamma)`$ be the limiting dyadic prime mean of the number of multipliers of first relation degree $`d`$, order above $`n=\lceil\log_2p\rceil`$, and original binary support at most $`p^\gamma`$. The fixed-degree census identifies this integer with the number of monic irreducible nontorsion unit polynomials $`P`$ of degree $`d`$ with $`s(P)<\gamma\ln2`$. Here $`s(P)`$ is the limiting log support per site of the native binary sums at a root of $`P`$. [Fixed-degree census (1)](counting-low-support-multipliers-of-each-first-relation-degree.md)

Fix any integer $`k\ge1`$ and write $`S=\{d:a_d(\gamma)\ge k\}`$. The lower Abel density, lower natural density and logarithmic density of $`S`$ all have the same value. That value is the probability of a union of divisibility events, each involving finitely many prime powers. The construction applies simultaneously to all the algebraic sources counted in a degree.

## Which new prime factors preserve the count?

There is a constant $`C_\gamma`$ such that, with $`B(d)=\max(2,C_\gamma(\ln(3d))^3)`$,
```math
 a_{dm}(\gamma)\ge a_d(\gamma)
 \qquad\text{if every prime factor of }m\text{ exceeds }B(d).              \tag{1}
```
For a native factor write $`H=\ln M(P)>0`$. The largest-atom estimate gives $`s(P)\ge I(H)`$, where, for $`\delta=\sqrt{1-e^{-2H}}`$,
```math
 I(H)=\tfrac12[(1+\delta)\ln(1+\delta)+(1-\delta)\ln(1-\delta)].
```
This function increases to $`\ln2`$. Thus all factors counted at the fixed cutoff have $`H\le H_\gamma`$ for a finite constant independent of the degree. [Native largest-atom bound](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber)

For a root $`u`$, put $`E=\mathbb Q(u)`$. The vector of $`u`$ in the free abelian group of units of $`E`$ modulo torsion is $`g`$ times a primitive vector, with $`g\ge1`$. Lifting that vector gives a unit $`\eta`$ and a root of unity $`\zeta`$ with $`u=\zeta\eta^g`$. Its degree is at most $`d`$ and $`\ln M(\eta)=[\mathbb Q(\eta):\mathbb Q]h(u)/g\le H/g`$, with $`h`$ the absolute logarithmic height. Dobrowolski's bound gives $`\ln M(\eta)\gg(\ln(3d))^{-3}`$; bounded degrees are absorbed in the absolute constant. Consequently $`g\le B(d)`$ for every label, with the same choice of $`C_\gamma`$. [Dobrowolski, Theorem 1](https://doi.org/10.4064/aa-34-4-391-401)

A homomorphism from the unit group to $`\mathbb Z`$ takes $`u`$ to $`g`$. For $`z^m=u`$ and $`e=[E(z):E]`$, the relative norm of $`z`$ satisfies $`N_{E(z)/E}(z)^m=u^e`$. Applying the homomorphism gives $`m\mid eg`$. Under (1), $`\gcd(m,g)=1`$, so $`e=m`$. Thus $`P(T^m)`$ is irreducible of degree $`dm`$. The residue classes of positions modulo $`m`$ contribute in the independent directions $`1,z,\ldots,z^{m-1}`$ over $`E`$, so $`s(P(T^m))=s(P)`$. Distinct labels give distinct compositions. This proves (1).

## The finite congruence events

Let $`Z`$ be a Haar-uniform profinite integer. Its prime valuations are independent with $`\Pr(v_\ell(Z)\ge j)=\ell^{-j}`$ for $`j\ge0`$. Each $`W_d`$ below is a union of residue classes of a finite modulus:
```math
 W_d=\{Z:d\mid Z,\quad v_\ell(Z)=v_\ell(d)\ \text{for every prime }\ell\le B(d)\},
 \qquad W=\bigcup_{d\in S} W_d,\qquad A=\Pr(Z\in W).                       \tag{2}
```
One may use modulus $`d\prod_{\ell\le B(d)}\ell`$, with the product over primes. For a positive integer $`n`$, membership in $`W_d`$ means exactly that $`n=dm`$ with $`m`$ as in (1). Thus $`W\cap\mathbb N=S`$, and $`A`$ is the increasing limit of the densities of the finite unions with $`d\le D`$. For example $`\Pr(W_d)=d^{-1}\prod_{\ell\le B(d)}(1-1/\ell)`$. This event works for all the labels of a degree even when their exceptional primes differ.

For $`0<t<1`$, choose the random positive integer $`N_t`$ with probabilities $`n^{-1-t}/\zeta(1+t)`$. Its prime valuations are independent, with tail $`\ell^{-(1+t)j}`$ by the Euler product. Couple them to the valuations of $`Z`$ using one independent uniform variable per prime, with the same upper-tail quantile for both. In particular $`v_\ell(N_t)\le v_\ell(Z)`$ for every prime almost surely. The probability that any valuation differs at a prime up to $`z=t^{-8}`$ is bounded by
```math
 \sum_{\ell\le z}\sum_{j\ge1}\ell^{-j}(1-\ell^{-tj})
 \le t\sum_{\ell\le z}\frac{\ell\ln\ell}{(\ell-1)^2}
 \ll t(\ln(2/t))^2 .                                                       \tag{3}
```
The final bound follows even on summing over all integers from two up to $`z`$. Also $`\mathbb E N_t^{t/2}=\zeta(1+t/2)/\zeta(1+t)=O(1)`$, whence $`\Pr(\ln N_t>t^{-2})=O(e^{-1/(2t)})`$. Otherwise $`B(N_t)\le t^{-8}`$ for sufficiently small $`t`$ depending only on $`\gamma`$. Except for the two displayed errors, $`Z\in W_{N_t}`$. Uniformly in $`k`$ this gives
```math
 \Pr(N_t\in S)\le A+O_\gamma(t(\ln(2/t))^2).                              \tag{4}
```
Conversely, on any finite union of the $`W_d`$ the probabilities for $`N_t`$ converge to the Haar probability as $`t\downarrow0`$, by joint convergence of the finitely many prime valuations. That union on the positive integers is contained in $`S`$. Increasing the union proves $`\Pr(N_t\in S)\to A`$.

## Passing to natural and Abel means

Put $`U(r)=(1-r)\sum_{n\in S}r^{n-1}`$. Then
```math
 \liminf_{r\uparrow1}U(r)
 =\liminf_{x\to\infty}\frac{|S\cap[1,x]|}{x}
 =\lim_{x\to\infty}\frac1{\ln x}\sum_{\substack{n\le x\\n\in S}}\frac1n
 = A.                                                                       \tag{5}
```
For the logarithmic limit consider the positive measure on $`[0,1]`$ placing mass $`n^{-1-1/Y}/Y`$ at $`n^{-1/Y}`$ for every $`n\in S`$. Its $`j`$th moment tends to $`A/(j+1)`$ for every integer $`j\ge0`$, using the limit of $`\Pr(N_t\in S)`$ at $`t=(j+1)/Y`$ and $`t\zeta(1+t)\to1`$. Polynomial approximation therefore gives weak convergence to $`A`$ times Lebesgue measure. Integrate $`v^{-1}\mathbf1_{[e^{-1},1]}(v)`$, taking the integrand to be zero off that interval. Its discontinuity has limiting mass zero. The integral is exactly $`Y^{-1}\sum_{n\le e^Y,\,n\in S}1/n`$ and tends to $`A`$. This proves the required Tauberian step directly.

Finite periodic subunions of (2) show that both lower natural and lower Abel density are at least $`A`$. Partial summation bounds the lower natural density above by the logarithmic density. For the Abel mean, termwise integration gives $`\int_{1/x}^1 U(e^{-t})\,dt/t=\sum_{n\le x,\,n\in S}1/n+O(1)`$, since replacing $`(e^t-1)/t`$ by one in the exponential sum costs $`O(1)`$, as do the truncations at $`n=x`$. Thus its lower limit also cannot exceed $`A`$. This proves (5) for every threshold; at $`k=1`$ the multiples description gives another expression for the same number. [Degree closure and the Abel integral](which-degrees-support-at-least-one-slow-binary-multiplier.md#the-lower-abel-density)

The open set (2) is empty precisely when every degree has count below $`k`$. Every nonempty congruence event has positive probability. Thus (5) expresses the unresolved uniform bound as a question about that single probability at fixed $`\gamma,k`$. Existence of the ordinary or Abel density is not needed for this identification.
