# Low carry phases at and around a smooth shifted integer

**Scope.** An unconditional first-moment tool for [Erdős problem 727](README.md). A single smoothness condition can be combined with any fixed set of low carry levels, including marks at the smooth shift itself. The result controls primes in a sufficiently small power range. It leaves open the larger prime obligations for the other shifts.

## Joint count

Fix $`0<\alpha<1`$, a shift $`j_0`$, and finitely many marked shifts $`j_1,\ldots,j_r`$, with repeats allowed. For each mark fix $`H_i\geq2`$ and a window $`0<a_i<b_i`$. Use ordered distinct primes $`q_i\in(X^{a_i},X^{b_i}]`$. Write $`I_0=\{i:j_i=j_0\}`$, $`d_i=H_i-\mathbf1_{i\in I_0}`$, $`a_* = \min_i a_i`$, and

```math
B=\sum_i d_i b_i,\qquad W=\sum_i b_i.
```

Assume

```math
B\lt\alpha/3,\qquad W\lt9\alpha/40,\qquad 2B-\alpha/2\lt a_*.
```

The third condition is automatic for $`B\leq\alpha/4`$. For $`2\leq h\leq H_i`$ fix an interval $`J_{i,h}\subseteq[0,1)`$. Count pairs $`(n,\boldsymbol q)`$ with $`X\leq n<2X`$, $`P^+(n+j_0)\leq X^\alpha`$, every $`q_i\mid n+j_i`$, and every $`\{n/q_i^h\}\in J_{i,h}`$. The count divided by $`X`$ tends to

```math
\left(\prod_{i,h}|J_{i,h}|\right)
\int_{\prod_i(a_i,b_i]}
 \rho\left(\frac{1-\sum_{i\in I_0}u_i}{\alpha}\right)
 \prod_i \frac{du_i}{u_i},
```

with the convention $`\rho(t)=1`$ for $`0\leq t\leq1`$. The same formula allows a bounded Riemann-integrable weight in the normalized logarithms of the marked primes. The shift at the smooth integer appears through the size of its remaining cofactor.

## A uniform set of exceptional tuples

For a prime tuple put $`D=\prod_i q_i^{d_i}`$ and $`R=\prod_i q_i`$. Apply [Baier–Pujahari, Theorem 3](https://arxiv.org/abs/2212.05576v3) to pairwise coprime subfamilies. For a prime counting scale $`Y`$ and moduli in $`(Q,2Q]`$, their theorem bounds the number of exceptions by

```math
O\big((\log Y)^{C_A}(1+Q^2Y^{-1/2})\big).
```

For all other moduli it gives an error at most $`\pi(Y)/(\varphi(D)(\log Y)^A)`$ simultaneously at every endpoint up to $`Y`$ and in every reduced residue class. The theorem gives the discrepancy from the logarithmic integral divided by $`\varphi(D)`$. For the endpoints used below, the ordinary prime number theorem replaces the logarithmic integral by the prime count with the same bound after increasing $`A`$ in the input. The hypotheses on $`B,W`$ give the needed upper bounds on the modulus and its radical uniformly for $`X^\alpha\leq Y\ll X`$. The lower power bound on the modulus follows from $`q_i>X^{a_i}`$ and $`d_i\geq1`$.

First work in a dyadic box $`T_i<q_i\leq2T_i`$ in the prime variables. Join two tuples if they have any prime in common. The degree plus one of this graph is $`O_r(\prod_i T_i/\min_i T_i)`$. For each fixed shared prime and position, the other entries give at most a constant times the product of the other $`T_i`$. A greedy coloring partitions the box into at most this many families of tuples with pairwise coprime moduli. Within each family, group moduli in dyadic intervals and apply the theorem at all dyadic scales from the smallest dyadic number at least $`X^\alpha`$ to a dyadic upper bound for $`4X`$. There are $`O((\log X)^2)`$ pairs of dyadic intervals. The total reciprocal weight $`1/R`$ of the exceptional tuples in the box is at most

```math
O\left((\log X)^{C_A+2}X^{-a_*}(1+X^{2B-\alpha/2})\right).
```

Summing over the boxes still gives $`o(1)`$. For a given bad tuple the divisibility conditions alone hold for at most $`X/R+1\ll X/R`$ integers by the Chinese remainder theorem. We may therefore discard all exceptional tuples, even when the later choice of a large prime and its cofactor changes the interval endpoints. The same tuple bound allows restoring the discarded tuples to unmarked counts.

## Factoring out a large prime at the smooth shift

Apply inclusion-exclusion to the primes above $`X^\alpha`$ dividing $`n+j_0`$. The number of those primes is bounded in terms of $`\alpha`$. For a term selecting $`s\geq1`$ of them, write $`n+j_0=mp`$ for the largest selected prime $`p`$, and let $`S`$ be the other selected primes. For each $`m`$ there are boundedly many choices of $`S`$. The condition on $`p`$ is an interval $`(L,U]`$ with $`L\geq X^\alpha`$, $`U\ll X/m`$, whose endpoints also enforce that $`n\in[X,2X)`$ and $`p>\max S`$. Endpoints can be placed between consecutive integers for the restriction on $`n`$. Let $`T(m,S)=\pi(U)-\pi(L)`$. In particular $`T(m,S)\ll X/(m\log X)`$.

Put $`R_0=\prod_{i\in I_0}q_i`$ and $`R_1=R/R_0`$. The anchor divisibilities are exactly $`R_0\mid m`$, because each marked prime is smaller than $`X^\alpha`$. Discard terms with $`q_i^2\mid m`$ at any anchored mark. In the original count these satisfy the extra divisibility $`q_i^2\mid n+j_0`$. The combined modulus with the other mark conditions is $`q_iR`$, so the total number of such tuples and integers is at most

```math
O_r\left(X\sum_{\boldsymbol q}\frac{1}{R}\sum_{i\in I_0}\frac1{q_i}
                +\#\{\boldsymbol q\}\right)=o(X).
```

Here $`\sum_{\boldsymbol q}1/R=O(1)`$ by Mertens' theorem and $`\#\{\boldsymbol q\}\leq X^W=o(X)`$. The bounded multiplicity of the choices of $`S,p`$ preserves the estimate. At the other marks we must have $`(m,R_1)=1`$, since $`q_i\mid m`$ there would force $`q_i\mid j_i-j_0`$.

For a remaining $`m,S,\boldsymbol q`$, the tests select reduced classes of $`p\bmod D`$. At an unanchored mark $`i`$, one nonzero class of $`p\bmod q_i`$ is fixed by $`q_i\mid mp+j_i-j_0`$. Its lifts modulo $`q_i^{H_i}`$ give the entire grid of $`n\bmod q_i^{H_i}`$ with one units digit fixed. At an anchored mark write $`m=q_i m'`$ with $`q_i\nmid m'`$. As $`p`$ varies mod $`q_i^{H_i-1}`$, it gives the full grid with fixed units digit before restricting $`p`$ to units. Removing the nonunits deletes a fraction $`1/q_i`$. On either full grid, given the first $`h-1`$ digits, the fraction of choices for digit $`h`$ passing $`J_{i,h}`$ is $`|J_{i,h}|+O(1/q_i)`$, uniformly over the preceding digits. This gives the product of the interval lengths up to $`O_{H_i}(1/q_i)`$. The fraction of reduced classes modulo $`D`$ ultimately used is

```math
\frac{1}{R_1}\left(\prod_{i,h}|J_{i,h}|+O\left(\sum_i q_i^{-1}\right)\right).
```

This uses $`1/(q_i-1)=(1+O(q_i^{-1}))/q_i`$ for the one reduced class at an unanchored mark and no such factor at an anchored mark.

For a nonexceptional tuple use the dyadic scale $`Y\in[U,2U)`$. Summing its progression errors over the selected classes gives $`O_A(U/(R_1(\log X)^A))`$. Its total over the cofactors with $`R_0\mid m`$ is $`O_A(X/(R(\log X)^{A-1}))`$ by the harmonic sum in $`m/R_0`$. Thus the total error is $`o(X)`$. The main term is the displayed fraction of classes times $`T(m,S)`$.

For restoring restrictions in this main term, use $`\sum_{m:R_0\mid m}\sum_S T(m,S)\ll X/R_0`$. The same sum with any extra divisor $`q_i`$ of $`m/R_0`$ is $`O(X/(R_0q_i))`$. This shows that both the forbidden extra copies of anchored primes and the coprimality test at the other primes may be dropped in the main term at cost $`o(X)`$. It also absorbs the endpoint errors from the digit grids and the exceptional tuples. For each $`s\geq1`$ the resulting main term is the ordinary count of anchor selections $`(n,S\cup\{p\})`$ with $`R_0\mid n+j_0`$, multiplied by $`R_1^{-1}\prod_{i,h}|J_{i,h}|`$ and summed over the tuples.

## Completing the count and interpreting it

When $`s=0`$, [joint phase equidistribution](joint-phases.md) gives the same factorization with an $`o(X)`$ error after summing. Its hypotheses hold since $`W<1`$ and $`H_i b_i\leq 2d_i b_i<1`$. The unmarked count in this term is $`X/R_0+O(1)`$, and the reciprocal sum of its error is at most $`O(X^W)=o(X)`$.

On combining the terms, the ordinary count is that of $`X^\alpha`$-smooth $`n+j_0`$ divisible by $`R_0`$. Since $`b_i<\alpha`$, this is exactly a smoothness count for $`(n+j_0)/R_0`$ in the corresponding scaled interval. The one-variable Dickman estimate, uniform on compact ranges of smoothness parameters, gives

```math
\frac{X}{R_0}\left(\rho\left(\frac{1-\log R_0/\log X}{\alpha}\right)+o(1)\right).
```

The [uniform Dickman estimate](https://www.numdam.org/item/JTNB_1993__5_2_411_0.pdf#page=6) applies to both endpoints. The error here is uniform over the tuples since $`R_0\leq X^W`$ with $`W<1`$. Mertens' theorem and box approximation finish the integral formula. The counts also admit bounded weights in the prime tuple, so the same proof handles the stated weighted version.

In particular, choose $`0<\delta<\alpha/20`$ and let $`H(u)=\lfloor\alpha/(5u)\rfloor`$ for $`0<u\leq\delta`$. At either kind of site the low-phase law applies to any one prime of exponent $`u`$ using levels $`2,\ldots,H(u)`$. This follows by working within bands where $`H(u)`$ is constant, omitting and then narrowing strips around their boundaries. If the prime divides just one shift to exponent one and is above twice the block length, a carry at any tested level supplies the extra carry beyond the units. On the smooth-anchor set the limsup of the mean number of obstructing primes of size at most $`X^\delta`$ is therefore bounded by

```math
\int_0^\delta 2^{1-H(u)}
 \left(k-1+\frac{\rho((1-u)/\alpha)}{\rho(1/\alpha)}\right)\frac{du}{u}.
```

On bands bounded away from zero, excluding shift valuations at least two costs $`o(X)`$, using the sum of $`O_k(X/q^2+1)`$ over primes up to $`\sqrt{2X+k}`$. The unconditional [small-prime tail estimate](prime-exponents.md), divided by $`\rho(1/\alpha)>0`$, allows the lower endpoint to tend to zero. This calculation includes the smooth shift among the sites at which we count obstructions. An estimate of this kind on an event with several jointly smooth shifts would address the remaining conditioning in the [first-moment criterion](phase-coupling.md#a-first-moment-condition-for-positive-probability).

## A larger range for a single marked prime

When $`r=1`$, write $`(a,b]`$ for the exponent window and $`H`$ for the largest level. The same limiting integral holds under either of these conditions.

- The mark is at the smooth shift, $`(H-1)b<\alpha`$, and $`Hb<1`$.
- The mark is at another shift, $`H\geq3`$, and $`(H+2)b<\alpha`$.

At an unanchored second-level mark alone, the [square-modulus result](smooth-anchor-phases.md) already covers $`b<2\alpha/9`$. We prove the enlarged range using the prime exponential-sum estimate, so we need no exceptional moduli in the new range.

Put $`e(t)=e^{2\pi i t}`$. For a nonzero integral character $`\boldsymbol c`$ in the phases at $`q`$, let $`h_*`$ be its highest nonzero level. On factorizations $`n+j_0=mp`$ as above, the character is a constant of modulus one times $`e(\xi p)`$, where

```math
\xi=m\sum_{h=2}^H\frac{c_h}{q^h}.
```

The numerator of the inner sum when written over $`q^{h_*}`$ is congruent to $`c_{h_*}`$ modulo $`q`$, which is nonzero for large $`X`$. At the smooth shift we have $`q\mid m`$ and may discard $`q^2\mid m`$ as before. The reduced denominator of $`\xi`$ is then $`d=q^{h_*-1}`$. At another shift, $`q\nmid m`$ and we must restrict $`p`$ to one nonzero residue class mod $`q`$. The additive-character expansion of that congruence expresses the sum as an average of $`q`$ prime exponential sums with phases $`\xi+v/q`$. All of those phases have reduced denominator $`d=q^{h_*}`$.

For a reduced rational $`\xi'`$ of denominator $`d`$, Vaughan's estimate for the exponential sum with von Mangoldt weights is

```math
\left|\sum_{t\leq L}\Lambda(t)e(\xi't)\right|
\ll\big(Ld^{-1/2}+L^{4/5}+(Ld)^{1/2}\big)(\log(2L))^4.
```

We use the exact-rational case, as in [Koukoulopoulos, Theorem 23.8](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf). Removing prime powers and partially summing on the interval for $`p`$ gives the corresponding bound for the sum over primes with $`L`$ replaced by the upper endpoint $`U\geq X^\alpha`$, and some fixed logarithmic power. Throughout that interval the prime powers that are removed have total von Mangoldt weight $`O(U^{1/2}(\log U)^2)`$.

At the anchor $`d\geq q`$ and $`d\leq X^{(H-1)b}`$, so each of the three terms saves a fixed power of $`X`$ relative to $`U`$. Summing over $`m`$ divisible by $`q`$ and over the bounded number of $`S`$ per $`m`$ costs at most $`O(X\log X/q)`$ before the saving, and summing over $`q`$ still gives $`o(X)`$.

At another shift and for $`h_*\geq3`$, compare the terms to $`U/q`$. Their ratios, omitting logarithms, are bounded by $`q^{1-h_*/2}`$, $`qU^{-1/5}`$, and $`(q^{h_*+2}/U)^{1/2}`$. All save a fixed power by the inequalities for $`a,b,\alpha,H`$. The bound survives the additive-character average. Summing over all $`m,S`$ and then $`q`$ gives $`o(X)`$ again. At the nonanchor mark, the Fourier modes with $`h_*=2`$ are already handled by the second-level result, since $`b<\alpha/5`$. The zero mode at the nonanchor mark follows from that result as well. The zero mode at the anchor counts smooth cofactors with a specified factor $`q`$ and gives the same Dickman weight as above.

Finally the terms with no selected large prime are covered by the unconditional phase law since $`Hb<1`$. Inclusion-exclusion and approximation of rectangles by trigonometric polynomials complete the enlargement.

In the relative first-moment bound, one can now use $`H(u)=\lfloor\alpha/u\rfloor-3`$ for $`0<\delta<\alpha/6`$. This is at least three and yields the strict margin $`(H(u)+2)u<\alpha`$. With $`\alpha`$ fixed, the contribution of primes up to $`X^\delta`$ to that bound is $`O_\alpha(k(\delta/\alpha)2^{-\alpha/\delta})`$. Indeed $`2^{1-H(u)}\leq32\,2^{-\alpha/u}`$, the Dickman ratio is bounded on this range, and substituting $`t=\alpha/u`$ gives a tail integral of $`2^{-t}/t`$.
