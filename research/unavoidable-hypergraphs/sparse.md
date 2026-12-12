# A subrange of the next density interval

We address part of [Chung and Erdős's Question 6.1 as stated by Bucić, Draganić, Sudakov and Tran](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=28). This supplements the [dense theorem](README.md). For fixed integers
```math
 r=q+1,\qquad q\ge6,\qquad p=\lceil q/2\rceil+1,
 \qquad \lambda_0=\frac q{p+1},
```
we prove
```math
 \mathrm{un}_r(n,e)\asymp_r(e/n)^{1/q}
 \qquad(n^{r-\lambda_0}\le e\le n^{r-1}).
 \tag{1}
```
The constants are uniform throughout the interval. In particular the result applies in all sufficiently large fixed uniformities to $`n^{r-2+\epsilon}\le e\le n^{r-1}`$ for each fixed $`0\lt\epsilon\lt1`$. The [further extension](interval.md) covers the entire interval for $`r\ge241`$. The full Question 6.1 remains open.

For the upper bound we can restrict to $`e\le\binom{n-1}{r-1}`$ by the dense theorem for the rest. An r-graph occurring in all hosts is contained in the star on one centre, so all its edges have a common vertex. It occurs in the disjoint union of cliques of order $`O_r((e/n)^{1/q})`$ from the dense proof, hence has at most this many nonisolated vertices. The same random e-edge host as there bounds its number of edges by a constant times this vertex count since $`\log(\binom nr/e)\gg\log n`$.

## The one-centre tree

Write $`e=n^{r-\lambda}`$ with $`1\le\lambda\le\lambda_0`$. Define
```math
 t=\lambda/q,\qquad b=(1-t)/p,\qquad M=q-p,\qquad E=\lambda-1+b.
```
Take the [tree in the embedding argument](embedding.md) with successive branching exponents
```math
 (0,b,\underbrace{0,\ldots,0}_{M-1},
       \underbrace{b,\ldots,b}_{p-1},0).
 \tag{2}
```
The initial zero gives a single common centre. The next M positions form the first block, with branching only at its start. The exponents sum to $`1-t`$, so the tree has $`\asymp_r n^{1-t}=(e/n)^{1/q}`$ edges up to constant factors.

To apply the embedding, we need only the following order lemma. Let W be nondecreasing and supermodular on sets of the $`q+1`$ positions V, with empty weight zero, total $`\lambda`$ and increments at most one. Write $`W(y\mid S)=W(S+y)-W(S)`$. For an order $`y_1,\ldots,y_{q+1}`$ let $`S_i`$ be its first i positions, $`P_i`$ the sum of the first i exponents in (2), and $`Q_i=1-t-P_i`$. There exists an order satisfying
```math
 W(y_j\mid S_i)\le t+P_i+Q_j \qquad(0\le i\lt j\le q+1).
 \tag{3}
```
Indeed this is exactly the cap one minus the sum of the exponents in the interval. To see why the hypotheses apply, take the corrected function F in the embedding argument, with $`L=\log n`$. Now $`F(V)=\lambda L+O_r(1)`$ and every increment is at most $`L+O_r(1)`$ by conditional point probabilities. Scale F to total $`\lambda`$, then mix with the modular function $`\lambda |S|/(q+1)`$ with coefficient $`K_r/L`$ for a sufficiently large fixed $`K_r`$. Its increments are bounded away from one, so the mixture W has increments at most one and all the other required properties. It differs from $`F/L`$ by $`O_r(1/L)`$. Therefore (3) gives the conditional bounds with uniform constant loss. The prefix trimming, sampling and pruning in the embedding proof apply verbatim to (2).

## Proof of the order lemma

Use
```math
 b\ge t,\qquad E\le Mt,\qquad E\le1-b,\qquad
 2(1-2b)\ge\lambda,\qquad (p-1)(t+b)\ge\lambda .
 \tag{4}
```
These are affine comparisons in t. They hold at zero and at $`1/(p+1)`$, where $`b=t`$ and $`q\le2p-2`$. In particular for $`2\le d\le q-2`$ we have
```math
 d(1-\min\{d,p-1\}b)\ge\lambda .
 \tag{5}
```
Indeed the expression is concave from 2 through $`p-1`$, and increasing thereafter.

Call a position y exceptional if $`W(V\setminus\{y\})\lt E`$. Every other position has all increments at most $`1-b`$. Choose a first position z so that at least two other positions x have $`W(x\mid z)\le t`$, calling these positions low. We also require $`W(y\mid z)\le1-b`$ for each remaining exception y.

* If there are no exceptions, direct an arc from z to x when $`W(x\mid z)>t`$. No position can reach all others by directed paths. A listing starting from that position and then adding one head of an arc from a listed vertex at each step would cost more than $`qt=\lambda`$. If there were fewer than two low positions at every start, each position would reach exactly q positions including itself. A position outside one such reachable set must have an arc into it, and would reach all positions. This is impossible.
* With at least two exceptions, choose a nonexceptional z if possible, otherwise any z. Each pair consisting of z and a remaining exception still omits another exception, so its weight is below $`E\le1-b`$. Omitting a remaining exception y, the increments over z of the other $`q-1`$ positions sum to less than $`E\le Mt`$. Thus at least $`q-M=p`$ are low.
* With a single exception y, take any other z with $`W(y\mid z)\le1-b`$ if one exists. The same estimate omitting y gives enough low positions. Otherwise take y first. For every other x we have $`W(xy)>1-b`$. Summing the increments over y gives
```math
 \lambda-W(y)>q(1-b-W(y)),\qquad
 \lambda-W(y)\lt qE/(q-1)\le(q-1)t ,
```
  since $`qM\le(q-1)^2`$. Thus again at least two are low.

Write B for the remaining exceptions, H for the nonexceptional remaining positions that are not low. We will use the following rule after an initial prefix of length l, where $`l=1`$ or $`l=M+1`$. At step j give every remaining position x the score
```math
 \max_{l\le i\lt j}\{W(x\mid S_i)-t-P_i\}.
 \tag{6}
```
If the maximum score is positive take a maximizer. Otherwise take any nonexceptional position if one remains and any position if none does.

Suppose a bound from an included prefix fails. We may assume failure at $`j\le q`$. Indeed the last exponent is zero, so failure there must use a prefix strictly shorter than q and forces a positive score at step q exceeding $`Q_q=0`$. A failure from prefix i at step j forces scores above $`Q_j`$ at steps $`i+1,\ldots,j`$ by availability of the failing candidate. Take the longest run of scores above $`Q_j`$ ending at j, say steps $`h+1,\ldots,j`$. All those scores use prefix indices at least h. Otherwise at step h the same candidate and earlier prefix were available, contradicting maximality. If $`h=l`$ this is automatic. Thus the $`d=j-h`$ successive increments together cost strictly more than
```math
 d(t+P_h+Q_j)=d(1-P_j+P_h).
```
For $`2\le d\le q-2`$ this contradicts (5), since such a run omits either the first or last positive exponent. For $`d=q-1`$ the rule started at step two and all its choices through q had positive score. One of the two low positions was chosen. It used a prefix of length at least two, giving an extra b in the lower bound. The cost would exceed $`(q-1)t+b\ge\lambda`$.

It remains to choose the start of this rule and exclude runs of length one.

* If $`|B|+|H|\le M`$, use the first block for all of B and H, filling any unused slots arbitrarily. Each tested increment in that block is allowed. Over z the cap is $`1-b`$, and across an interval of zero rates the cap is one. The empty prefix is weaker than z by supermodularity. All later positions are low so the bounds from z persist. For all prefixes from length two to the end of the block the strongest condition is the last one, since the cumulative exponent is constant. Start the rule at $`l=M+1`$. No one-step failure is possible because all remaining positions are nonexceptional.
* Otherwise start the rule at $`l=1`$. A length-one failure at step $`j\le q`$ would require a position y with increment above $`1-b`$. Hence y is exceptional. The set $`S_j`$ contains all exceptions since omitting any one would give weight below $`E\le1-b`$. A nonexceptional position remains after step j. Thus every earlier choice from B had positive score and cost more than t. Every position from H also costs more than t over any prefix containing z, whether selected already or adjoined afterwards. Consequently
```math
 W(V\setminus\{y\})>(|B|-1+|H|)t\ge Mt\ge E,
```
  contradicting the exception. Here one first counts the actual increments before y, then adjoins any remaining positions other than y.

This proves (3) and hence (1).
