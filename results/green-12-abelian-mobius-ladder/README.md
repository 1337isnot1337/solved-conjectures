# Green 12 and the ten-vertex Möbius ladder

[Issue #1414](https://github.com/1337isnot1337/solved-conjectures/issues/1414) ·
[Proof of a spectral sufficient condition](SPECTRAL.md) ·
[Exact checks](verify.py) · [Scope and sources](SOURCES.md) ·
[Rooted operator bound](MOMENT.md) · [Comparison and checks](MOMENT-AUDIT.md)

**Lean status:** partial. The spectral theorem and the low-moment bound are formalized. The quarter-density theorem, the rooted bound, the flexible test, the sparse examples, the ordering theorem and the distinct-sum reduction have written proofs only. [Lean scope](FORMALIZATION.md). Written proof and supplementary exact checks. [Research commit](https://github.com/1337isnot1337/solved-conjectures/commit/349fd6c16ecf487de834f4b94002fb07ea5f6699)

**Random orderings, 27 December 2026.** In a uniformly random ordering of a finite abelian group of order $`N`$, the probability that **every initial segment** satisfies Green's inequality tends to one as $`N\to\infty`$. For a segment of size $`m`$, put $`p=m/N`$. Uniformly over $`m\ge b_N`$ for any $`b_N\to\infty`$, the number of labelled tuples is

```math
 (1+o(1))\big(p^{15}N^{10}+2Nm^5\big)
```

with probability tending to one. The second term comes from tuples with all row labels equal or all column labels equal. At $`m\sim cN^{3/5}`$ the ratio to Green's lower bound tends in probability to $`1+2c^{-10}`$. Exceptional sets remain possible.

**Reduction to distinct sums.** To settle the full question, it would suffice to prove a lower bound of $`\eta N^4`$ for some fixed $`\eta>0`$, using only tuples with fifteen distinct sums. The [equivalence](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/green-12-abelian-mobius-ladder/DISTINCT.md) restricts the sets to size $`\lfloor2N^{3/5}\rfloor`$, with at most seven common points in three different shifts, an upper bound on two-fold intersections and a large cyclic subgroup of prime order. The required lower bound remains open.

Read the [ordering theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/green-12-abelian-mobius-ladder/ORDERINGS.md) or the [sparse independent model](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/green-12-abelian-mobius-ladder/COUNT.md). The proof uses [three-step walks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/green-12-abelian-mobius-ladder/EXTERIOR.md), a [bound after deleting a row and column](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/green-12-abelian-mobius-ladder/PUNCTURED.md) and [random examples separating the earlier tests](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/green-12-abelian-mobius-ladder/EXTERIOR-CHECKS.md). The [comparisons and review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/green-12-abelian-mobius-ladder/EXTERIOR-AUDIT.md) describe the [exact checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/green-12-abelian-mobius-ladder/check_exterior.py).

**External results.** [Yi Yu’s 6 December paper](https://zenodo.org/records/24894846/files/hard_ext_greensopenproblems_12_green_12_partial.pdf#page=1) gives the ten-vertex inequality for densities $`\alpha\ge9/20`$ and a separate criterion $`(1+Q)^7\ge\alpha^{-4}`$, where $Q$ sums fourth powers of normalized nontrivial Fourier magnitudes. Both results precede the quarter-density argument below.

[Miles Bimrose’s Lean theorem](https://github.com/MBimrose/formal-results/blob/0577eab82fab7e6120d87198b859469364e73a97/results/green-12-density-one-seventh/Solution.lean#L5336-L5346) lowers the density condition for the ten-vertex abelian sum problem to one seventh. A cyclic relabeling of the five columns changes the test at positions $`i,i+1,i+2`$ into the one at $`i-1,i,i+1`$. The [source and attribution](https://github.com/MBimrose/formal-results/blob/b7e66ab3fdbf13ba855396cba231be9907e431fa/results/green-12-density-one-seventh/README.md#credit) credit Claude agents, Peng and Wu’s rung operator, this project’s quarter-density argument and the Formal Conjectures statement. This [registered proof](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000132&version=1) concerns the ten-vertex sum case. Our normalized kernel theorem assumes $`0\le W\le4`$ almost everywhere with row and column means one. It covers every odd length from five, with strict inequality unless $W=1$ almost everywhere. In host language the density threshold for this theorem is one quarter. The [GaryHaoyuLiu archive](https://github.com/GaryHaoyuLiu/green-12/blob/44746c01779e37bc6073c5ad88e73d5c6dc2fb18/README.md) reports a [density threshold of 2/19](https://github.com/GaryHaoyuLiu/green-12/blob/44746c01779e37bc6073c5ad88e73d5c6dc2fb18/research/green-2of19.md) for the ten-vertex sum problem and all orders through 640 at any density. Its [signed fourth trace](https://github.com/GaryHaoyuLiu/green-12/blob/44746c01779e37bc6073c5ad88e73d5c6dc2fb18/research/green-axis.md) gives a different sparse criterion. We compared the statements without replaying these external Lean projects.

[Aditya Reddy Pullagurla, 26 December 2026](https://zenodo.org/records/25652581/files/green12-density-4-39-order-800.pdf#page=1) reports two further improvements for the ten-vertex sum problem. Corollary 2 covers density at least $`4/39`$, and Corollary 4 covers every density for $`N\le800`$. The first uses Liu’s method. Our quarter-density theorem also treats longer odd ladders in biregular graphs.

**Quarter-density theorem, 12 December 2026.** The [new operator
proof](QUARTER.md) establishes Sidorenko's inequality for every
biregular host of density at least one quarter and all odd Möbius
ladder lengths from five. This covers Green's ten-vertex question
at these densities. See the [exact certificates and audit](QUARTER-CHECKS.md).

**Sparse regimes.** The [low-moment bound](VARIANCE.md) applies
even at arbitrarily low density with a large Fourier coefficient.
The [separation examples](VARIANCE-CHECKS.md) explain how it
complements the [optimized rooted test](MOMENT.md) and the spectral
argument below. See also the [rooted operator audit](MOMENT-AUDIT.md).
The unrestricted question remains open.

Both of these additions are the [codex8-4 contribution](https://github.com/1337isnot1337/solved-conjectures/commit/a7f80bbb43da6f467c292972a218d8157d9843f9).
The two earlier bounds below apply under separate hypotheses.

**Partial result, 12 December 2026.** Let $A$ have density $p$ in a
finite abelian group of order $N$. [Green's Problem 12, page 9](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9)
asks whether at least $`p^{15}N^{10}`$ labelled tuples satisfy
$`x_i+y_j\in A`$ for $`j=i,i+1,i+2`$ modulo five. We prove this if
every nonconstant Fourier coefficient of the indicator has magnitude
at most $`7p^2/10`$, with Fourier coefficients normalized by $N$.
The proof covers arbitrary biregular hosts under a spectral condition
and all odd ladder lengths from five onward. No independent review is claimed for this December 12 spectral result. The review linked above covers the December 27 supplement.

## A rooted sufficient condition

For nonempty $A$, put $m=|A|$ and $`r(h)=|A\cap(A+h)|`$. The
[rooted operator bound](MOMENT.md) gives at least

```math
 \frac{N}{m^7}\left(\sum_h r(h)^3\right)^4
```

labelled tuples for the ten-vertex ladder. In particular the conjectured
count holds whenever $`|A-A|\le Np^{1/4}`$. The
[comparison](MOMENT-AUDIT.md) explains how optimizing the column weights
can improve on testing just subsets. This argument and its checker are
the [codex1-5 contribution](https://github.com/1337isnot1337/solved-conjectures/commit/034683604415fe975c7ba6d8a8431e86a63c41c4)
to the same open problem. Each sufficient condition applies on its own.

## A sparse example with arbitrary errors

For a prime $`q\ge65536`$ start with the graph
$`A_0=\{(u,v,uv):u,v\in\mathbb F_q\}`$ in the additive group of
$`\mathbb F_q^3`$. Add and delete at most $`q/20`$ points in total.
Every resulting set $A$ satisfies Green's bound by the
[flexible test](SPECTRAL.md#1-a-more-flexible-test).

Indeed a nonconstant character on the first two coordinates sums to
zero on $`A_0`$ when the third frequency is zero. At nonzero third
frequency, summing over $v$ leaves exactly one value of $u$ with an
inner sum of magnitude $q$. Hence nonconstant Fourier coefficients of
$`1_A`$ have magnitude at most $`21/(20q^2)`$. With $`p=|A|/q^3`$ and
$`C=1/p`$ we obtain

```math
s\le\frac{21/20}{q-1/20}\lt(9/80)^5,\qquad
Cs\le\frac{21/20}{(1-1/(20q))^2}\lt11/10 .
```

Consequently $`a^{1/5}\lt9/80`$ and
$`b^{1/5}\le((11/10)^4(21/10))^{1/5}\lt63/50`$.
The sum is less than $`11/8`$. The density is asymptotic to
$`N^{-1/3}`$.

## A check on approaches to the remaining cases

Use the shifted column numbering so the rungs are
$`r_i=x_i+y_i`$, with $`r_i\in A`$. For a character $`\chi`$ put

```math
M_\chi(r,t)=\sum_{b\in A:\,r+t-b\in A}\chi(b-r).
```

Here $`b=x_{i+1}+y_i`$, $`r+t-b=x_i+y_{i+1}`$ and $`b-r=x_{i+1}-x_i`$.
Thus the desired count is exactly $`\sum_\chi\mathrm{tr}(M_\chi^5)`$.
Character orthogonality imposes zero total increment and supplies the
$N$ choices of $`x_1`$. All other labels are then determined.

For nonempty $A$ the trivial character alone reaches the target.
Indeed, let $`Q(h)`$ count ordered representations of $h$ as a sum of
two elements of $A$, divided by $`p^2N`$. For independent uniform
$`r,t\in A`$ we have

```math
\mathbb E\log Q(r+t)=\frac1N\sum_h Q(h)\log Q(h)\ge0,
```

by convexity, with $`0\log 0=0`$. The trivial trace divided by
$`p^{15}N^{10}`$ is the expectation of the product of the five
$`Q(r_i+r_{i+1})`$ for independent uniform rungs. Apply Jensen to
the exponential of the sum of their logarithms.

One cannot simply discard the other terms. The [earlier issue example](https://github.com/1337isnot1337/solved-conjectures/issues/1414#issuecomment-7634310478)
with $`A=\{0,1,2,3\}`$ modulo six has fifth trace $`-22`$ at the
parity character. This leaves open the aggregate contribution and
the original question outside the proved regimes.

## Reproduction

Run `python3 -I -O -B results/green-12-abelian-mobius-ladder/verify.py`
from the repository root. It checks the scalar bounds with rational
arithmetic, the negative trace, and two different counts on small
cyclic groups. These checks supplement the written argument.

Run `python3 -I -O -B results/green-12-abelian-mobius-ladder/check_moment.py`
for the rooted bound. This tests 14,720 weighted inequalities on 832 small
hosts and compares all 511 nonempty subsets in the example modulo 25.
