# Density of finite-prefix sums and the positive-cutoff problem

Research for [#1427](https://github.com/1337isnot1337/solved-conjectures/issues/1427).
This proves a limit theorem at the critical reciprocal mass as well as above it.
It does not determine the value of the limit at equality or prove completeness.

Let $`a_1\le a_2\le\cdots`$ be positive integers tending to infinity.
Allow separate labels for equal entries. Write $`S_n=\sum_{i\le n}a_i`$ and
let $`P_n`$ be all subset sums of the first $`n`$ labels, including zero.
Write $`P=\bigcup_nP_n`$. Suppose that for some fixed positive integer $`c`$,
eventually $`a_{n+1}\le S_n+c`$. Put $`L_n=S_n+c`$.

## Result

There exists $`\alpha\in[0,1]`$ such that the following hold.

1. In every interval of length $`t`$ in $`[0,L_n)`$, at least
   $`(\alpha-o(1))t`$ entries belong to $`P_n`$, uniformly as $`t\to\infty`$.
2. The fraction tends to $`\alpha`$ uniformly in intervals of length
   at least $`\eta L_n`$, for each fixed $`\eta>0`$.
   In particular $`|P_n|/L_n\to\alpha`$.
3. If in addition $`S_n=O(a_n)`$, then $`P`$ has natural density $`\alpha`$,
   and its lower Banach density is also $`\alpha`$.

The distinction in the last line matters. A value below $`x`$ might require
labels whose combined available mass $`S_n`$ is much larger than $`x`$.
Convergence for the full finite prefix alone does not justify the passage
to the infinite set in that situation.

The problem about general sequences appears in
[Ruzsa, Acta Arith. 58 (1991), p. 169, equation (2)](https://www.impan.pl/shop/publication/transaction/download/product/107061),
attributed there to Erdős. Ruzsa proves existence of natural density
under eventual $`a_{n+1}\le 2a_n`$. His Lemma 2 uses thinning of a list of
tail sums. We apply thinning to different cuts and count on the entire
finite domain, including positions beyond the next label.
[Hegyvári, Hennecart and Pach, Section 3](https://ajc.maths.uq.edu.au/pdf/74/ajc_v74_p001.pdf#page=4)
give a further sufficient condition close to $`a_{n+1}=S_n`$.
We make no claim here about the unrestricted infinite-set question.

## Tiling from a smaller prefix

Take $`m`$ large enough that the growth inequality holds from $`m`$ on.
For any $`n\ge m`$, the translates of $`[0,L_m)`$ by subset sums of the labels
in $`(m,n]`$ cover $`[0,L_n)`$. This follows by adding the labels one at a time,
since the next translation distance is at most the current covered length.
All intervals have integer endpoints and count integer positions.

List the distinct shifts from 0 to $`S_n-S_m`$ and append $`L_n`$ as a terminal
endpoint. Consecutive gaps are at most $`L_m`$. Delete interior points while
keeping this gap bound until no more can be deleted. Every pair of consecutive
gaps then has total length greater than $`L_m`$. Between consecutive retained
points $`z,z+\ell`$, all positions of $`z+(P_m\cap[0,\ell))`$ belong to $`P_n`$.
In particular, each piece contributes at least the count in an initial
segment of the smaller prefix of the same length.

Let
```math
\alpha=\lim_{T\to\infty}\inf_{\substack{n\ge 1\\ T\le t\le L_n}}
             \frac{|P_n\cap[0,t)|}{t}.
```
The infima increase and are bounded. For fixed $`\varepsilon>0`$, choose
$`T`$ so every such count for $`t\ge T`$ is at least $`(\alpha-\varepsilon)t`$.
In an arbitrary interval of length $`u`$ contained in $`[0,L_n)`$, apply the
tiling with $`L_m`$ large and fixed. Discard at most two partial pieces,
of total length at most $`2L_m`$. Among the full pieces there are at most
$`2u/L_m+2`$ pieces, so those of length below $`T`$ cost at most
$`T(2u/L_m+2)`$. This proves part 1 by taking $`L_m`$ large compared to $`T`$
and then $`u`$ large compared to $`L_m`$. For large $`u`$ every eligible $`n`$
automatically exceeds this fixed $`m`$.

## Propagation of a surplus

Suppose $`m\to\infty`$ and $`t`$ lies between $`\eta L_m`$ and $`L_m/4`$.
We claim that the initial count is $`(\alpha+o(1))t`$. Otherwise, for a
fixed $`\delta>0`$ along a subsequence it exceeds $`\alpha t+\delta L_m`$.
Use the same tiling of a much larger prefix and count in $`[0,u)`$,
where $`u/L_m`$ can be taken arbitrarily large with the count ratio arbitrarily
close to $`\alpha`$ by the definition of the infimum limit.

Every full piece of length $`\ell\ge L_m/2`$ now contributes at least
```math
\alpha\ell+\delta L_m-o(L_m)
```
by applying part 1 to $`[t,\ell)`$, of length at least $`L_m/4`$.
Every other full piece contributes at least $`\alpha\ell-o(L_m)`$
uniformly, since for lengths below any fixed threshold the loss is
bounded by that threshold. Of each pair of consecutive full pieces
at least one has length at least $`L_m/2`$. There are at least $`u/L_m-1`$
and at most $`2u/L_m+2`$ full pieces. Dropping the last partial piece
costs at most $`L_m`$. Thus the ratio is at least
$`\alpha+\delta/2-o(1)-O(L_m/u)`$, a contradiction.

For any large $`m`$ take the first $`k\ge m`$ with $`L_k\ge 4L_m`$.
Then $`L_k\le 8L_m`$. Apply the claim to $`P_k`$ with $`t=L_m`$.
Since $`P_m\subseteq P_k`$, the upper bound transfers to the entire
$`P_m`$. Part 1 gives the lower bound. Applying part 1 once more to
the two complementary intervals gives part 2. Their combined error
is $`o(L_m)`$ even if one or both lengths are sublinear.

For part 3, take the last $`n`$ with $`a_n<x`$ for a large integer $`x`$.
Then $`x\le a_{n+1}\le L_n`$ and $`L_n=O(x)`$. The sets $`P`$ and $`P_n`$
agree on $`[0,x)`$, so part 2 applies. Part 1 gives the lower bound on
every long interval in the nonnegative integers by taking the prefix
large enough to contain the interval in its domain.

## Application to Erdős 124

For any finite family $`D`$ of bases at least 2, start each ray at exponent
$`s\ge 1`$. Order the labelled powers together, retaining multiplicities.
If $`\sigma=\sum_{b\in D}1/(b-1)\ge1`$, every large coin $`x`$ has
```math
 S_{\lt x}=\sum_{b\in D}\frac{p_b(x)-b^s}{b-1}
 \ge x-\sum_{b\in D}\frac{b^s}{b-1},
```
where $`p_b(x)`$ is the first power of $`b`$ at least $`x`$. This gives the
required fixed $`c`$, even for the first label in a tie. Conversely
the total through any coin $`x`$ is at most $`\sum_b bx/(b-1)`$.
Thus part 3 applies even at $`\sigma=1`$ and requires no gcd hypothesis.

For gcd one at strict mass, the earlier
[reserve argument](../strict-mass-density-one.md) already proves that
$`\alpha=1`$. At equality this argument proves existence and identifies
the density as the limit of the full prefix ratios. Even $`\alpha=1`$
would permit infinitely many omissions. The target in
[Burr–Erdős–Graham–Li, p. 133](https://www.impan.pl/shop/publication/transaction/download/product/109048)
is cofinite coverage for every positive cutoff.
