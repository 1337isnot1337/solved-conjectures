# A quadratic growth criterion for the density of subset sums

Research for [#1813](https://github.com/1337isnot1337/solved-conjectures/issues/1813).
P. Erdős asked whether bounded gaps between consecutive subset sums force
the existence of a natural density. See
[I. Z. Ruzsa (1991), p. 169, (2)](https://www.impan.pl/shop/publication/transaction/download/product/107061)
and [Hegyvári, Hennecart and Pach (2019), Section 3(ii)](https://ajc.maths.uq.edu.au/pdf/74/ajc_v74_p001.pdf#page=5).

The [window argument](window.md) also proves density when the next
term is at most a constant times the preceding sum divided by its
logarithm. It gives a joint criterion allowing both types of growth.

## Theorem

Let $`a_1\le a_2\le\cdots`$ be positive integers tending to infinity.
Use each label at most once, and put
```math
 S_n=\sum_{i\le n}a_i,\qquad Q_n=\sum_{i\le n}a_i^2,\qquad
 P_n=\left\{\sum_{i\in I}a_i:I\subseteq[1,n]\right\},\qquad
 P=\bigcup_n P_n .
```

If there is a fixed $`C\ge 0`$ such that eventually
```math
 a_{n+1}^2\le 3Q_n+C,
```
then $P$ has positive natural density. In fact
```math
 d(P)=\lim_{n\to\infty}\frac{|P_n|}{S_n}
     =\lim_{u\to\infty}\inf_{v\ge 0}
       \frac{|P\cap[v,v+u)|}{u}.
```
We count integer positions, with integer endpoints throughout.

This includes Ruzsa's theorem under eventual $`a_{n+1}\le 2a_n`$.
Indeed $`a_{n+1}^2-a_n^2\le 3a_n^2`$ telescopes in that case.
The new condition permits arbitrarily large ratios of consecutive terms.
Starting at $b=16$, append a block $`b,b+1,\ldots,b+L-1`$ with
$`L=\lfloor b^{1/4}\rfloor`$. Repeat with
$`b'=\lfloor b\sqrt L\rfloor`$ as the new $b$.
The steps inside a block have ratio below $`\sqrt 3`$ and
$`(b')^2\le Lb^2\le Q_n`$ at its end. The jump ratio and
$`S_n/a_n`$ at these block ends both tend to infinity. This example
also escapes the near-equality hypothesis in Proposition 3.1 of the
2019 paper.

The full question asks only for $`a_{n+1}\le S_n+c`$ with a fixed $c$.
That condition is equivalent to bounded gaps. Indeed a jump larger than
$S_n$ leaves the interior of the gap to the next label empty. Conversely
intervals of length $c$ starting at the subset sums cover $`[0,S_n+c)`$
inductively after increasing $c$ to handle the initial labels.
Our result is partial. We first prove a more flexible criterion in terms
of the gaps of a finite tail. A [product estimate](product.md) allows
larger gaps. Under bounded overshoot the coefficient 3 in the square
bound can increase by $`O(1/\log n)`$.

A [finite obstruction](finite-obstruction.md) shows why a uniform passage
from full-prefix to initial densities is difficult. On arbitrarily long
ranges all full-prefix densities can remain close to one half while an
initial interval deep inside the range is almost completely represented.
This construction allows a large overshoot before the controlled range.

## The possible obstruction

Assume $`a_{n+1}\le S_n+c`$ with $c$ a positive integer.
We use the [finite-prefix density lemma](../erdos-124/cutoff/prefix-density.md)
proved in the work on Erdős 124. For some $`\alpha`$ the ratios
$`|P_n|/(S_n+c)`$ converge to $`\alpha`$, and in **every** interval of
length $u$ inside $`[0,S_n+c)`$ there are at least
$`(\alpha-o(1))u`$ members of $P_n$, uniformly as $`u\to\infty`$.
The covering above gives $`\alpha\ge 1/c`$. By enlarging $n$ we have
the same lower estimate for $P$ in every long nonnegative interval.

Given an integer $x$ tending to infinity, take $n$ last with $`a_n\lt x`$.
Then $P$ and $P_n$ agree on $`[0,x)`$ and $`x\le S_n+c`$. Set
```math
 W=x+\frac{Q_n}{x},\qquad
 G(n,m)=\max_{n\le k\lt m}\big(a_{k+1}-(S_k-S_n)\big)
 \quad(m>n).
```

**Tail criterion.** Fix $`\eta>0`$ and let $m$ be the first index
with $`S_m\ge(1+\eta)S_n`$. Along any sequence of cutoffs where
$`G(n,m)=O(W)`$, the ratio $`|P\cap[0,x)|/x`$ tends to $`\alpha`$.

In particular, if a fixed positive excess persists on a sequence of
cutoffs, then along that sequence
```math
 \frac{S_n}{x}\longrightarrow\infty,\qquad
 \frac{Q_n}{xS_n}\longrightarrow0,\qquad
 \frac{G(n,m)}{W}\longrightarrow\infty
 \quad\text{for every fixed }\eta>0.
```
The last assertion follows by taking subsequences, and the first two
then follow from $`G(n,m)\le S_n+c`$. Thus the obstruction requires
a tail gap much larger than both $x$ and $`Q_n/x`$ before the total
mass has increased by even a small fixed fraction.

## Keeping witnesses while setting aside labels

Suppose to the contrary that at our cutoffs the initial count is at least
$`(\alpha+\delta)x`$ for fixed $`\delta>0`$. Choose one witness for every
represented value below $x$. There is a set $R$ of labels among the
first $n$, of total value $r$, such that

* at least $`(\alpha+\delta/2)x`$ distinct values below $x$ still have
  their chosen witness disjoint from $R$,
* $`x+r\ge c_\delta W`$ for a positive constant depending only on $`\delta`$.

To see this, set $`p=\delta/8`$ and independently reserve label $i$
with probability $`p a_i/x`$. A fixed witness has total value below $x$,
so the probability of hitting it is at most $p$. The expected number of
lost witnesses is at most $px$ and the probability of losing more than
$`\delta x/2`$ is at most $`1/4`$. On the other hand
```math
 \mathbb E r=\mu=p Q_n/x,\qquad
 \mathop{\mathrm{Var}}(r)\le \sum_{i\le n}a_i^2 p a_i/x\le x\mu .
```
When $`\mu\ge16x`$, the probability that $`r\lt\mu/2`$ is at most
$`4x/\mu\le1/4`$. We can meet the two requirements together.
When $`\mu\lt16x`$, take the empty reserve.
In both cases $`c_\delta=p/(16+p)`$ works.

## Translating the surplus

Write $A$ for the surviving values and $T=S_m-S_n$. The subset sums
of labels $`n+1,\ldots,m`$ run from 0 to $T$ with consecutive gaps at
most $G=G(n,m)$. Indeed intervals of length $G$ at their starting points
cover $`[0,T+G)`$ by the same induction as above. This maximum gap is
exact, since each positive difference defining $G$ leaves a gap up to
the corresponding label.

For each such tail sum $b$, take also the shifts $b+s$ for subset sums
$s$ of $R$. Each interval $`[b+s,b+s+x)`$ contains its translate of $A$
in $P_m$. These intervals cover $`[b,b+r+x)`$ since all the reserved labels
are below $x$. Between any two consecutive tail sums separated by $g$,
the covered length is therefore at least
$`\min(g,r+x)\ge g\min(1,(r+x)/G)`$. Summing, the union has length at least
```math
 T\min(1,(r+x)/G).
```
This is a fixed positive fraction of $S_m$ because
$`T/S_m\ge\eta/(1+\eta)`$, $`r+x\ge c_\delta W`$ and $`G=O(W)`$.

Keep only intervals that meet $`[0,T)`$. The estimate above counted
only positions there. Any interval meeting this range has left
endpoint below $T$, so its right endpoint is below $`T+x\le S_m+c`$.

Take disjoint intervals greedily in increasing order of left endpoint,
keeping the first and discarding those it meets at each step.
Each retained interval accounts for at most $2x$ positions of the union.
Thus a positive fraction of the whole domain is in disjoint intervals
of density at least $`\alpha+\delta/2`$. The remaining gaps have total
count at least $`\alpha`$ times their total length minus $`o(S_m)`$.
For example, gaps of length below $`\sqrt x`$ cost at most
$`(1+(S_m+c)/x)\sqrt x=o(S_m)`$, and all others use the uniform lower
estimate. This contradicts convergence of the full prefix ratio.
The tail criterion follows.

## From squares to tail gaps

Let $`D_n=\sqrt{3Q_n+C}`$. If $`a_{n+1}\le D_n`$, then
```math
 D_{n+1}^2=D_n^2+3a_{n+1}^2
 \le(D_n+a_{n+1})^2 .
```
Thus $`D_n-S_n`$ is eventually nonincreasing, so the required bounded
overshoot holds. For all large $n$ and every $`k\ge n`$,
```math
 a_{k+1}-(S_k-S_n)\le D_k-(S_k-S_n)\le D_n.
```
Hence $`G(n,m)\le D_n=O(W)`$ by $`2\sqrt{Q_n}\le x+Q_n/x`$.
This proves the density statement at every cutoff. The uniform lower
bound and the initial intervals then give the claimed lower Banach density.

See [the scope checks and a finite obstruction](checks.md).
