# A product criterion allowing larger gaps in the tail

Keep the [notation, hypotheses and interval conventions](quadratic-growth.md) for
the bounded-overshoot question. In particular we assume
$`a_{n+1}\le S_n+c`$. Here we allow larger gaps than in the first
criterion by charging a multiplicative loss only when an added label is
larger than the current length.

**Theorem.** The density conclusion holds if for some fixed $`C\ge 0`$
and every sufficiently large $n$,
```math
 a_{n+1}^2\le\left(3+\frac{C}{\log n}\right)Q_n .
```
In particular, given bounded overshoot, one may replace the doubling
condition in Ruzsa's theorem by $`a_{n+1}\le (2+O(1/\log n))a_n`$.
The bounded-overshoot assumption here is separate.

## Charging the losses

Let $n$ be last with $`a_n\lt x`$, let $m$ be first with
$`S_m\ge2S_n`$, and choose a positive integer $b$ with
$`x\le b=O(x+Q_n/x)`$. Define $`L_k=b+S_k-S_n`$ for $`n\le k\le m`$.
It suffices that the product
```math
 \prod_{n\le k\lt m}\max\left(1,\frac{a_{k+1}}{L_k}\right)
```
remain bounded as $x$ tends to infinity. This condition can also be used
along a subsequence.

Indeed, under a fixed positive initial excess obtain the reserve $R$
of mass $r$ and the surviving values $A$ as in the
[reservation argument](quadratic-growth.md#keeping-witnesses-while-setting-aside-labels).
In $`[0,b)`$ the intervals of length $x$ starting at the subset sums of
$R$ cover at least $`[0,\min(b,r+x))`$. Thus every initial interval
has a fixed positive fraction covered since $`r+x\gg x+Q_n/x`$.

Suppose a union of intervals covers at least the fraction $d$ of
every initial interval in $`[0,L)`$. Include also all its translates
by $a>0$. For any $`0\lt t\le L+a`$ split $`[0,t)`$ at $a$ if $`t>a`$.
The first part has covered length at least $`d\min(t,a,L)`$.
The second has covered length at least $`d(t-a)`$ if present.
Together these give at least
```math
 \frac{dt}{\max(1,a/L)}.
```
For $`a>L`$ and $`t>a`$ this uses
$`L+t-a\ge Lt/a`$. Apply the step with the future labels in order.
The bounded product yields a fixed positive fraction covered in every
initial interval up to $`L_m`$, hence in $`[0,S_m-S_n)`$.

Each of the full intervals generating this cover is a translate of
$`[0,x)`$ by a subset sum disjoint from all the surviving witnesses.
Retain those meeting $`[0,S_m-S_n)`$ and use the same disjoint packing
and lower bound on gaps as in the
[first proof](quadratic-growth.md#translating-the-surplus). This contradicts
the finite-prefix limit.

## Estimating the product

Fix a large starting index $n$ and set
$`\varepsilon=C/\log n`$ and $`D_k=\sqrt{(3+\varepsilon)Q_k}`$
for all $`k\ge n`$. Then $`a_{k+1}\le D_k`$ and
```math
 \frac{D_{k+1}-D_k}{a_{k+1}}
 =\frac{(3+\varepsilon)a_{k+1}}{D_{k+1}+D_k}
 \le\frac{3+\varepsilon}{\sqrt{4+\varepsilon}+1}
 =\sqrt{4+\varepsilon}-1\le1+\varepsilon/4 .
```
The inequality follows by dividing the denominator by $`a_{k+1}`$
and using $`D_k/a_{k+1}\ge1`$.

Take $`b=\max(x,\lceil D_n\rceil)`$, which is admissible by
$`2\sqrt{Q_n}\le x+Q_n/x`$. Summing gives
```math
 a_{k+1}\le D_k\le D_n+(1+\varepsilon/4)(S_k-S_n)
 \le (1+\varepsilon/4)L_k .
```
Every factor exceeding one more than doubles the current length.
By bounded overshoot $`S_m\le4S_n+c`$, and $`S_n\le nx`$.
Hence $`L_m/L_n=O(n)`$ and there are only $`O(\log n)`$ nontrivial
factors. Each is at most $`1+C/(4\log n)`$, proving boundedness.

Finally, the stated condition on successive ratios implies
$`a_{i+1}^2-a_i^2\le(3+O(1/\log i))a_i^2`$ for large $i$.
Sum up to $n$. The error from $`i\ge\sqrt n`$ is $`O(Q_n/\log n)`$.
The earlier terms cost at most $`O(1+Q_{\lfloor\sqrt n\rfloor})`$,
which is $`O(Q_n/\sqrt n)`$ by monotonicity of the squared labels.
This gives the hypothesis of the theorem.
