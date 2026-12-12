# Stability and independent shifts up to any fixed order can miss the next run

**Research result on the smooth-block approach to [Erdős 389](README.md).** Suppose one
tries to obtain blocks of smooth integers just from stability under fixed
dilations, uniformity in short arithmetic progressions and the joint law at
a bounded number of shifts. The next order can fail completely. This note
constructs the sets. The [marked version](marked-model.md) adds prime-size
statistics, and the [partition calculation](partition-tilt.md) explains why
even many higher correlations can be retained.

## Statement

Fix an integer $`k\ge2`$. There exists $`d_k>0`$ such that for every
$`0<\delta<d_k`$ there is a deterministic set $`A\subset\mathbb N`$ with
these properties.

1. It is stable. For every fixed positive integer $`a`$, the set of
   $`n`$ with $`1_A(an)\ne1_A(n)`$ has natural density zero.
2. For $`1\le t\le k`$, take any fixed integer forms
   $`L_i(n)=a_i n+b_i`$ with $`a_i>0`$ and pairwise distinct
   $`b_i/a_i`$. On **each fixed residue class** for $`n`$, the vector
   of the $`1_A(L_i(n))`$ has limiting natural distribution equal to
   $`t`$ independent Bernoulli variables of mean $`\delta`$.
3. There is no run of $`k+1`$ consecutive elements in $`A`$.

In particular $`A`$ has density $`\delta`$ and is uniformly distributed
in short intervals in the sense of [Tao and Teräväinen, Definition 1.7](https://arxiv.org/abs/1904.05096).
Indeed for fixed $`q`$, the limiting mean square in $`n`$ of

```math
\frac1H\sum_{h=1}^H (1_A(n+qh)-\delta)
```

is $`\delta(1-\delta)/H`$ by the pair case, also on any fixed residue
class. Splitting an interval into progressions and using Cauchy–Schwarz
gives the stated short-interval property. For $`k=2`$ the construction
permits every $`0<\delta<1/6`$.

[McNamara](https://arxiv.org/abs/2312.08544) disproved Hildebrand's
stable set conjecture, including a set of density one half with no three
consecutive elements. His slow phase and character idea is essential
here. We impose joint independence through order $`k`$, at the cost of
a small density. We use the slow phases for the choice of a colour and to
join adjacent ranges. A faster phase supplies independent values at up
to $`k`$ sites and has a vanishing $`k`$th finite difference. The result
does not settle any existence question about actual smooth integers.

## Colours

Choose a prime $`p>k`$ and a faithful multiplicative character
$`\chi`$ of the nonzero residues modulo $`p`$, viewed additively as an
isomorphism onto $`\frac1{p-1}\mathbb Z/\mathbb Z`$. For all positive
integers define

```math
c(n)=\chi(n/p^{v_p(n)}).
```

This is completely additive modulo one. On any $`k+1`$ consecutive
arguments the nonmultiples of $`p`$ have distinct colours, so even
after including the multiple, if present, some colour occurs just once.

Choose centres $`z_j\in\mathbb R/\mathbb Z`$, one for each colour,
with real lifts linearly independent together with 1 over the rationals.
For every word $`(j_0,\ldots,j_k)`$ with a singleton colour,

```math
\left\|\sum_{i=0}^k(-1)^i\binom ki z_{j_i}\right\|_{\mathbb R/\mathbb Z}>0.
```

Take $`d_k`$ equal to the minimum of these finitely many distances
divided by $`2^{k-1}`$. In the separate case $`k=2`$ we can instead
use $`p=3`$ and the two centres $`0,1/3`$. The minimum is then $`1/3`$.
Write $`I_j`$ for the open arc of length $`\delta`$ centred at $`z_j`$.
The alternating sum for arbitrary points of the indicated arcs has
distance from zero at least $`2^{k-1}(d_k-\delta)>0`$.

## Choice of the three speeds

Use $`e(x)=\exp(2\pi i x)`$. Put $`\alpha=1+1/(20k)`$,
$`N_m=\exp(\alpha^m)`$, and call $`[N_m,N_{m+1})`$ range $`m`$.
Discard a finite initial segment. Index a choice of parameters by $`m`$.
Its potential range of use is $`[N_m,N_{m+2})`$.

Choose positive real numbers $`B_m,C_m,T_m`$ satisfying

```math
 B_m,C_m\to\infty,\qquad B_m,C_m\le\log N_m,\qquad
 N_m^{k-1/2}\le T_m\le 2N_m^{k-1/2}
```

such that for each fixed positive integer $`a`$,

```math
 B_m\log a + c(a)\to0,\qquad C_m\log a\to0,\qquad
 T_m\log a\to0\quad\text{in }\mathbb R/\mathbb Z.
 \tag{1}
```

In fact the logarithms of distinct primes are linearly independent
over the rationals by unique factorization. The real one-parameter
rotation with these coordinates visits every open box on every
sufficiently long time interval. This follows by integrating a nonzero
Fourier mode on the interval, uniformly in its starting point, then
approximating continuous functions by trigonometric polynomials. For
each finite initial list of primes request the indicated targets with
tolerance the reciprocal of the list length. The list length can grow
sufficiently slowly as $`m`$ increases. Use the upper halves of the
available intervals for $`B_m,C_m`$.

For $`n`$ in range $`m`$ let

```math
 v_m(n)=\frac{\log(n/N_m)}{\log(N_{m+1}/N_m)},\qquad
 J(n)=
 \begin{cases}
 m & \{C_m\log n\}\lt v_m(n),
 \\ m-1 & \text{otherwise}.
 \end{cases}
 \tag{2}
```

Round $`c(n)+B_{J(n)}\log n`$ **down** to the colour lattice, using
representatives in $`[0,1)`$, and denote the resulting colour by
$`j(n)`$. The preliminary indicator is

```math
 F(n)=1_{I_{j(n)}}(T_{J(n)}\log n\bmod1).
 \tag{3}
```

### Slow choices and changes of argument

On $`[X,2X]`$ within a range, the proportion for which
$`C_m\log n-v_m(n)`$ or $`C_m\log n`$ is within $`u`$ of an integer
is $`O(u)+o(1)`$, uniformly for $`0<u<1/4`$. The same estimate holds
for $`(p-1)B_j\log n`$ for either possible index $`j`$. Indeed a phase
$`D\log n+E`$ with $`D\to\infty`$ and $`D=O_k(\log X)`$ traverses
$`O(D)`$ periods, each exceptional interval having length $`O(uX/D)`$
and a counting error of at most two. The bound remains valid for a
subinterval, with denominator $`X`$.

For any fixed $`a>0`$ integral and fixed integer $`b`$, outside a set
of density zero,

```math
 J(an+b)=J(n).
 \tag{4}
```

Within one range this follows from (1), the negligible effect of the
bounded shift on the slow phases, the bound above and the change
$`O_a(1/\log N_m)`$ in $`v_m`$. If a boundary is crossed, the two
arguments are within a fixed multiplicative factor of that boundary.
The lower range chooses its new index with probability tending to one
and the upper range chooses its old index with probability tending to
one, by the same estimate near the endpoints of (2). These indices
coincide. Large dyadic intervals and their fixed dilates meet at most
two adjacent ranges, and dyadic summation gives (4).

Thus $`j(an)=j(n)`$ outside density zero by (1). Also for a fixed
bounded set of integer shifts $`b`$ there is, outside density zero,
one colour $`j_*`$ depending on $`n`$ with
$`j(n+b)=c(n+b)+j_*`$ for all these shifts. Only proximity to a
rounding boundary could change the common summand.

## The fast phase

We use a short exponential sum estimate and give the details. For
a dyadic interval $`[X,2X]`$ on which $`J(n)=j`$ is possible, the definitions
give, uniformly apart from absolute endpoint factors,

```math
 X^{k-3/4}\ll_k T_j\ll_k X^{k-1/2}.
 \tag{5}
```

Indeed $`(k-1/2)/\alpha^2>k-3/4`$. Fix distinct rational numbers
$`s_1,\ldots,s_t`$, where $`t\le k`$, and a nonzero integer vector
$`u`$ of length $`t`$. On any subinterval of $`[X,2X]`$ and any fixed
progression, the sum of

```math
 e\left(T_j\sum_{i=1}^t u_i\log(n+s_i)\right)
 \tag{6}
```

is $`O(X^{1-\kappa})`$ for some $`\kappa>0`$ depending on $`k`$,
with the implicit constant allowed to depend on the fixed data.

In fact take the first $`r\ge0`$ with $`\sum_i u_i s_i^r\ne0`$.
The Vandermonde determinant gives $`r\le t-1`$. The derivative of
order $`l=k-r\ge1`$ of the real phase in (6) has constant sign
and magnitude comparable to $`T_j X^{-k}`$. Expand the powers
$`(x+s_i)^{-l}`$ at infinity through term $`r`$. The derivative of
order $`l+1`$ also has constant sign, by the same expansion, so the
derivative of order $`l`$ is monotone. These claims persist after
parametrizing a fixed progression.

For clarity take $`H=\lfloor X^{1/(8k)}\rfloor`$. After any
$`l-1`$ successive forward differences with steps in $`[1,H]`$
the first derivative is monotone with absolute value between
$`cX^{-3/4}`$ and $`C X^{-1/2}H^{l-1}=o(1)`$, by integrating the
$`l`$th derivative over the box of steps. The first derivative test
gives a sum $`O(X^{3/4})`$. This test follows by telescoping after
dividing each consecutive exponential difference by
$`e(f(n+1)-f(n))-1`$, whose reciprocal has supremum and total
variation $`O(X^{3/4})`$ by monotonicity. For intervals of length
at most $`O(X)`$, van der Corput differencing bounds the squared
absolute sum divided by $`X^2`$ by a constant times $`H^{-1}`$ plus
the largest absolute differenced sum divided by $`X`$, with steps
from 1 to $`H`$. Iterating gives (6), including the case $`l=1`$
with no differences.

### Joint law on affine forms

Fix the forms and the congruence condition from assertion 2. By (4)
we may use the common choice $`J(n)`$ in every phase, including the
slow ones. In the fast phase of $`L_i(n)`$ the extra constant
$`T_j\log a_i`$ has no effect on (6). To hold the slow colours fixed,
first discard the arguments divisible by $`p^D`$ for some form, with
$`D`$ large and fixed. This costs $`O(p^{-D})`$ in upper density,
with a constant depending on the fixed forms and progression.
On each remaining class modulo $`p^D`$ all the $`c(L_i(n))`$ are
fixed. Split the dyadic interval at the changes in (2) and the slow
roundings for these forms. This takes $`O(\log X)`$ intervals, since
each slow real phase is monotone with variation $`O(\log X)`$.

For any given choice of arcs the total of every nonconstant Fourier
mode on its intervals and classes is $`o(X)`$ by (6). The constant
term gives their total length in the counting measure times the
Haar integral. Approximating each arc product above and below by
trigonometric polynomials now gives the product law. There are only
finitely many arc choices. Let $`D`$ increase after taking the limit,
and sum dyadic intervals. This proves assertion 2 for $`F`$, and
also shows that proximity of the fast phase to any fixed arc boundary
has upper density tending to zero with the tolerance.

The slow colour is preserved under $`n\mapsto an`$ almost everywhere
in density, and so is its index. By (1) the two fast phases then
differ by $`o(1)`$ modulo one. The boundary estimate proves stability.

Finally, away from density zero the $`k+1`$ consecutive arguments
use the same index and have a singleton colour. Their fast phases have
alternating binomial sum $`O_k(T_j n^{-k})=o(1)`$ modulo one, by the
integral formula for finite differences and (5). They cannot all lie
in their arcs. Delete every starting point of an exceptional run.
Deletion preserves stability and all affine distributions since the
preimage of a density-zero set under any fixed positive-slope form has
density zero. It creates no runs. This proves the theorem.
