# An effective criterion for every orientation

**Partial theorem for [issue 1263](https://github.com/1337isnot1337/solved-conjectures/issues/1263), 12 December 2026.** For prescribed multiplicities, two rational inequalities imply unimodality of the tournamented major-index polynomial for **every** tournament. For example, this holds for at least four letters of arbitrary multiplicities at least 120. The criterion also accepts some profiles with many singleton letters. It gives no conclusion when all but at most one letter occur just once.

[Bressoud and Goulden, Section 3, pp. 215–216](https://uwaterloo.ca/math/sites/default/files/uploads/documents/bresgtams1985.pdf#page=14) score each word by adding the descent positions in all its two-letter projections. In a projection a descent occurs when the next letter beats the current one. Write $`F`$ for the sum of $`q`$ to these scores over all words with the prescribed counts. The question for $`F`$ remains open in general. See [sources and checks](effective-sources.md) and the [Fourier estimates](effective-fourier.md).

## Test and consequences

Discard absent letters. Take at least two distinct letters with counts $`a_i`$, total $`N`$ and largest count $`M`$. Define

```math
 D=\sum_{i\lt j}a_i a_j,\qquad
 V=\frac{N^3-\sum a_i^3}{36}+\frac{N^2-\sum a_i^2}{24},
 \qquad \sigma=\sqrt V,\qquad H=\frac{12V}{N^2}.
```

Delete letters one species at a time, in order of **nondecreasing count**. At a step with remaining mass $`S`$ delete a letter of multiplicity $`a`$ and put $`b=S-a`$. Compute

```math
 Q=\frac{1}{12V}\sum_{\text{steps}} (a-1)b S.
```

**Theorem.** The coefficients of $`F`$ are weakly increasing and then weakly decreasing if

```math
 HQ^2\ge144,\qquad HQ^6\ge324(1-Q)^2.
 \tag{1}
```

There is no need to enumerate the tournament, the words, the deletion orders or the coefficients. Smaller positive lower bounds on $`H,Q`$ may be used.

To see why this order works, apply the definitions of $`V,H,D`$ to every remaining profile. At a deletion the decrease in $`V`$ is

```math
 \frac{ab(S+1)}{12}=g_i+h_i,\qquad
 g_i=\frac{(a-1)b S}{12},\qquad
 h_i=\frac{S^2-a^2}{12}.
 \tag{2}
```

Thus $`\sum g_i`$ is least when $`\sum S^2`$ is greatest, achieved by deleting the smallest counts first. For **every** complete order,

```math
 \sum g_i\ge Q V,\qquad \sum h_i\le (1-Q)V.
 \tag{3}
```

We also have

```math
 \frac{(N-M)(1+M/N)}{3}\le H\le N/3+1/2,
 \tag{4}
```

using $`\sum a_i^3\le M^2 N`$. Moreover $`H`$ never increases on deletion. To see this, add a species of count $`a`$ to mass $`b\ge1`$, giving $`S=a+b`$. Then $`S^2 H_{\rm new}=b^2H_{\rm old}+ab(S+1)`$ and $`b(S+1)\ge(S+b)(b/3+1/2)`$.

Here are two useful ways to apply (1).

1. If every count is at least $`m`$, then

```math
 Q\ge(1-1/m)(1-D/(12V))\ge (1-1/m)(1-1/(2H)).
```

Indeed $`\sum ab=D`$ and $`\sum ab S=12V-D`$. Substitution shows that each pair of lower bounds

```math
 (m,H)=(2,5300),\quad(3,420),\quad(4,258),\quad(120,150)
```

suffices. For at least four letters with minimum count 120, (4) gives $`H\ge360(1+1/4)/3=150`$ since $`N-M\ge360`$ and $`M/N\ge1/4`$ for four letters. For more letters use monotonicity on deleting all but four.

2. Put $`c_i=a_i-1`$, $`E=\sum c_i`$. Suppose $`\max c_i\le(1-\delta) E`$ for some $`0\lt\delta\le1`$. Then (1) holds whenever

```math
 \delta^6 E^{18}\ge31104 N^{17}.
```

In fact at each step replace $`b,S`$ by the sums of the $`c_j`$ after and before that deletion. Telescoping cubes gives $`12 VQ\ge(E^3-\sum c_i^3)/3\ge\delta E^3/3`$. As $`12V\le2N^3/3`$ for $`N\ge2`$, we have $`HQ^6\ge\delta^6 E^{18}/(96 N^{17})`$. In particular for fixed $`\delta`$ one can allow a proportion of singleton letters tending to one.

## Conditional means and variances

Normalize each polynomial by its value at one. A product now describes independent addition. Write $`G(m,n)`$ for the Gaussian binomial of the $`m`$ by $`n`$ rectangle. Group [Theorem 3.2 of Bressoud and Goulden](https://uwaterloo.ca/math/sites/default/files/uploads/documents/bresgtams1985.pdf#page=15) by the last letter as in [Caleshu's recurrence](https://github.com/Caleshu/math-conjectures/blob/7d95536429e0e29e87ec58fd59e20ac93d88e4ec/ResearchNotes/BressoudGoulden/RecurrenceAndSupport.md). In probability terms choose $`i`$ with probability $`a_i/S`$. The summand law is

```math
 q^{d_i}G(a_i-1,b) F_{-i},\qquad d_i=\sum_{i\to j}a_j.
 \tag{5}
```

Here $`F_{-i}`$ is the law on the remaining letters. The rectangle has mean $`(a_i-1)b/2`$ and variance $`g_i`$, by the product formula. The mean of $`F`$ is $`D/2`$ by induction, since the change in conditional mean on choosing $`i`$ is $`e_i=d_i-b/2`$ and $`\sum a_i e_i=0`$.

For clarity we derive [Caleshu's variance formula](https://github.com/Caleshu/math-conjectures/blob/7d95536429e0e29e87ec58fd59e20ac93d88e4ec/ResearchNotes/BressoudGoulden/Equidistribution.md). For each remaining profile put

```math
 L=\sum_{\{i,j,k\}\ \text{cyclic}}\frac{2a_i a_j a_k}{a_i+a_j+a_k},
 \qquad \ell_i=L-L_{-i}.
```

Then the variance is $`W=V-L`$. Indeed, with expectation over the next choice,

```math
 \mathbb E e_i^2=\mathbb E(h_i-\ell_i).
 \tag{6}
```

To check (6), the terms on pairs in $`\sum a_i e_i^2`$ are $`a_i a_j(a_i+a_j)/4`$. On a triple the three products of the two orientation signs at each vertex sum to one in the transitive case and minus three in the cyclic case. Thus the contribution is $`a_i a_j a_k/2`$ less $`2a_i a_j a_k`$ if cyclic. The pair terms and the transitive triple terms sum to $`(S^3-\sum a_i^3)/12=\sum a_i h_i`$. The cyclic deductions sum to $`\sum a_i\ell_i`$. Equation (6), (2) and total variance give the formula by induction. In addition,

```math
 0\le\ell_i\le2d_i(b-d_i)\le b^2/2\le6 h_i .
 \tag{7}
```

Each cyclic triple through $`i`$ uses one letter on either side of $`i`$, giving the first upper bound.

Condition on any prefix of choices in (5), **keeping all Gaussian factors already acquired**. Use the original $`V,\sigma,H,Q`$ throughout. The normalized conditional variance $`w`$ equals the sum of the acquired $`g_i`$ and the remaining $`W`$, divided by $`V`$. Then

```math
 Q\le w\le1.
```

The upper bound follows from (2), the lower one by conditioning on the whole order and using (3). At a next choice the normalized mean changes by $`z=e_i/\sigma`$ and the variance changes from $`w`$ to $`w-d`$ where $`d=(h_i-\ell_i)/V`$. Hence

```math
 \mathbb E z=0,\qquad \mathbb E d=\mathbb E z^2,\qquad
 |z|\le t_0=\sqrt{3/H},\qquad -5/H\le d\le1/H.
 \tag{8}
```

For a fixed starting prefix let $`\lambda`$ be its remaining $`L`$ divided by $`V`$. On every continuation the $`\ell_i/V`$ sum to $`\lambda`$, while the $`h_i/V`$ sum to at most $`1-Q`$. So by (8), now taking expectation over the continuation,

```math
 \begin{aligned}
 \mathbb E\sum z^2&\le 1-Q-\lambda,
 &\mathbb E\sum |d|&\le1-Q+\lambda,
 \\ \sum d^2&\le 7(1-Q)/H.
 \end{aligned}
 \tag{9}
```

The last bound uses $`(h_i-\ell_i)^2\le h_i^2+\ell_i^2`$, $`h_i/V\le1/H`$, $`\ell_i/V\le6/H`$ and $`\lambda\le1-Q`$ from the first inequality.

## A normal comparison at every prefix

Let $`p`$ denote the conditional mass function for a fixed prefix, $`\mu`$ its mean and $`\chi(u)`$ the characteristic function after centering and division by $`\sigma`$. For $`0\le u\le\sqrt H/2`$ we claim

```math
 |\chi(u)-e^{-wu^2/2}|\le e^{-Qu^2/2}
 \left(t_0(1-Q)u^3+\frac{7(1-Q)/8+0.17}{H}u^4\right).
 \tag{10}
```

Reveal the rest of the order. By the [first Fourier estimate](effective-fourier.md), the product of all the final centered Gaussian binomials can be replaced by $`e^{-r u^2/2}`$ with error bounded by the term involving $`0.17`$. Here $`r`$ is the final $`w`$. The phase is $`\exp(iu\sum z)`$, summing the changes since the starting prefix.

It remains to compare this terminal expression in expectation to its value at the starting prefix. Telescope the changes in $`\exp(iu\sum z-wu^2/2)`$. Suppressing the previous unit phase, one step gives

```math
 e^{iuz-(w-d)u^2/2}-e^{-wu^2/2}.
```

Subtract $`e^{-wu^2/2}(iuz+(d-z^2)u^2/2)`$, of conditional expectation zero by (8). The remainder is at most

```math
 e^{-Qu^2/2}\left[\left(\frac{|z|^3}{6}+\frac{|dz|}{2}\right)u^3
 +\frac{d^2}{8}u^4\right]
```

in modulus. Indeed, expand the real exponential in the variance change to first order, retaining the full phase. Both endpoint variances are at least $`Q`$. In its linear term use $`|e^{iuz}-1|\le u|z|`$ and in its constant term expand the phase to second order. Summing by (9), the cubic coefficient is bounded by

```math
 t_0\left((1-Q-\lambda)/6+(1-Q+\lambda)/2\right)\le t_0(1-Q),
```

proving (10). No symmetry or equality of the conditional means is required.

## Differences and the tails

Set $`p(k)=0`$ outside the support. Fourier inversion gives the following comparisons, with absolute error as indicated.

```math
 \begin{aligned}
 \sqrt{2\pi}\,\sigma^2(p(k)-p(k+1))
 &\quad\text{versus}\quad x w^{-3/2} e^{-x^2/(2w)},
 &x&=(k+1/2-\mu)/\sigma,
 &\text{error}&\lt 0.35,
 \\ \sqrt{2\pi}\,\sigma^3(2p(k)-p(k-1)-p(k+1))
 &\quad\text{versus}\quad w^{-3/2}(1-x^2/w)e^{-x^2/(2w)},
 &x&=(k-\mu)/\sigma,
 &\text{error}&\lt 0.73 .
 \end{aligned}
 \tag{11}
```

Here are details of the constants. In absolute value the lattice multipliers for the two integrals are $`u^j|\mathrm{sinc}(u/(2\sigma))|^j`$ with $`j=1,2`$. The normal comparisons use the multipliers $`iu`$ and $`u^2`$ with the phase $`e^{-iux}`$. The error is bounded by the absolute integral on positive frequencies times $`\sqrt{2/\pi}`$. Above $`\sqrt H/2`$ the [second Fourier estimate](effective-fourier.md) costs less than $`0.007`$, by averaging over the order. Below it, use (10) and bound the replacement of the sinc power by one by $`u^2/(12\sigma^2)=u^2/(HN^2)`$ times the normal. Extend all these nonnegative error integrals to infinity. Under the weight $`e^{-Qu^2/2}`$ the ratio of moments of orders $`j+2`$ and $`j+4`$ is $`Q/(j+3)`$, and $`N\ge431`$ by (1) and (4). Thus we may absorb this replacement by increasing $`0.17`$ to $`0.19`$.

With $`a=t_0(1-Q)`$ and $`b=(7(1-Q)/8+0.19)/H`$ the two error bounds become, respectively,

```math
 3a Q^{-5/2}+8\sqrt{2/\pi}\,b Q^{-3}+0.007,\qquad
 8\sqrt{2/\pi}\,a Q^{-3}+15b Q^{-7/2}+0.007.
```

By (1), $`a Q^{-3}\le\sqrt3/18`$ and $`b Q^{-7/2}\le7/(8\cdot18\cdot12)+0.19/72`$. Indeed $`\sqrt{HQ}\ge12`$ and $`HQ^{7/2}\ge72`$ by using the first test when $`Q\ge2/3`$ and the second otherwise. These give (11).

In particular, the masses are strictly concave at integers with $`|x|\le0.4\sqrt w`$, since $`0.84e^{-0.08}\gt0.73`$. At bonds with $`0.4\sqrt w\le |x|\le0.6\sqrt w`$ the sign of $`p(k)-p(k+1)`$ is the sign of $`x`$ since $`0.4e^{-0.08}\gt0.35`$. Both use $`w\le1`$.

We prove by backward induction that the corresponding **weak** signs hold at all bonds with $`|x|\ge0.4\sqrt w`$. At a complete order this follows from symmetric unimodality of the [Gaussian binomials](https://arxiv.org/abs/1304.5044) and their products. For the product assertion, write each symmetric unimodal polynomial as a nonnegative sum of interval polynomials with the same center and multiply two at a time. At an earlier prefix it remains to consider $`|x|\gt0.6\sqrt w`$. By (8) and $`Hw\ge144`$, each child has

```math
 |z|\le 0.145\sqrt w,\qquad w'=w-d\le(1+5/144)w .
```

The child coordinate $`x-z`$ retains the same sign and has modulus greater than $`0.4\sqrt{w'}`$. The induction applies to every summand, hence to their mixture. Finally the remaining central bonds are consecutive. Between any two successive such bonds the intervening integer is in the strict concavity range of (11), so the forward differences there decrease. The outer signs and this central ordering prove unimodality, including at the empty prefix.
