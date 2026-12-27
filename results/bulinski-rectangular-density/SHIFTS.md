# Two starting rows related by a shift

OpenAI Codex and Cinna Davis

In [Bulinski’s Question 7.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=29), let $`[N]=\{0,\ldots,N-1\}`$, take $`A,B\subseteq[N]\times[2]`$ with $`(0,0)\in B`$ and put
```math
 \sigma(S)=\min_{1\le n\le N,\ j=1,2}\frac{|S\cap([n]\times[j])|}{nj}.
```
Write $`S_i`$ for the columns in row $`i`$. The bottom row is row zero. Addition is ordinary and nonnegative.

**Theorem.** Suppose for an integer $`d\ge0`$ that
```math
 A_1=(d+A_0)\cap[N].
 \tag{1}
```
Then, for every positive integer $`r`$,
```math
 \sigma(A+rB)\ \ge\ \sqrt{\sigma(A)\sigma(2rB)} .
 \tag{2}
```
The bottom starts are arbitrary. In particular their spacings may be very unequal, and the translation can discard some of the starts at the right boundary. Neither row of $`B`$ is required to be a translate of the other. The general question, with unrelated starting rows and arbitrary orders, remains open here.

We use the [directed midpoint inequality](MIDPOINTS.md#1-midpoints) twice, once in each direction. This makes it possible to count a horizontal end on top a second time, against pairs with one point in each row.

## 1. A count on pairs in different rows

Fix $`1\le n\le N`$ and put
```math
 U=A_0\cap[n],\qquad W=(rB)_0,\qquad Z=(rB)_1,\qquad
 T=(Z-d)\cup W.
```
Shift the top intermediate row back by $`d`$. The two intermediate sets inside the prefix are now
```math
 X=(U+W)\cap[0,n),\qquad Y=(U+T)\cap[-d,n-d).
```
Indeed (1) supplies the translates by $`W`$ in the second set, and omitted starts at or beyond column $`n`$ cannot contribute. Set $`x=|X|`$, $`y=|Y|`$. The counts of final points from each start, summed separately by type of path, are
```math
 \begin{aligned}
 a&=\sum_{u\in U}|(u+2W)\cap[0,n)|,
 \\ b&=\sum_{u\in U}|(u+W+Z)\cap[0,n)|,
 \\ c&=\sum_{u\in U}|(u+d+2W)\cap[0,n)|.
 \end{aligned}
```
Here $`2W=W+W`$. Thus $`a,b`$ count ends on the bottom and top, respectively, from bottom starts, and $`c`$ counts ends from top starts. By [the one-row count (6)](MIDPOINTS.md#3-consequence-for-a-finite-box),
```math
 a\le \binom{x+1}{2},\qquad c\le\binom{y+1}{2}.
 \tag{3}
```
For the second estimate the horizontal intermediate points from actual top starts form a subset of $`Y`$ after translation.

We claim
```math
 b+c\le xy+|X\cap Y|.
 \tag{4}
```
Index the counts in $`b,c`$ by the integer $`t`$ equal to $`u`$ plus the final column **after** shifting that column back by $`d`$. For each $`t`$ the starts counted by $`b`$ satisfy
```math
 t-u\in[-d,n-d),\qquad t-2u\in W+(Z-d).
```
Those counted by $`c`$ have the same first condition and $`t-2u\in 2W`$.

Let $`I_+`$ be the starts $`u\in U`$ satisfying the first condition for which $`t-2u=w+v`$ with $`w\in W`$, $`v\in T`$ and $`w\ge v`$. Define $`I_-`$ by using $`w\le v`$ instead. Each start counted by $`b`$ occurs in at least one set. Each start counted by $`c`$ occurs in both, since both summands in $`2W`$ are in $`W\subseteq T`$. Thus the two contributions at $`t`$ sum to at most $`|I_+|+|I_-|`$, even when a start is counted by both $`b`$ and $`c`$.

Use [inequality (2) for midpoints](MIDPOINTS.md#1-midpoints) with centers $`t/2-u`$ for $`u\in I_+`$ and with the two sets $`W,T`$. It gives at least $`|I_+|`$ distinct nonnegative $`p`$ such that
```math
 t/2+p=u+w,\qquad t/2-p=u'+v
```
for $`u,u'\in I_+`$, $`w\in W`$, $`v\in T`$. These points lie in $`X,Y`$ respectively. For the upper cutoffs, $`u+w=t-u'-v\lt n`$ as $`v\ge-d`$, and $`u'+v=t-u-w\lt n-d`$ as $`w\ge0`$. The lower cutoffs follow from $`u,u'\ge0`$. Thus there are at least $`|I_+|`$ ordered pairs in $`X\times Y`$ of sum $`t`$ with the first entry at least the second.

For $`I_-`$ apply the same argument with $`T,W`$ exchanged and reverse the output pair. It gives at least $`|I_-|`$ ordered pairs in $`X\times Y`$ of sum $`t`$ with the first entry at most the second. The two counts can overlap only at an equal pair. Summing over $`t`$ proves (4).

Writing $`S=x+y`$, (3) and (4) now give
```math
 a+b+2c\le \binom{x+1}{2}+\binom{y+1}{2}+xy+\min(x,y)
 \le \frac{S(S+2)}2 .
 \tag{5}
```

## 2. The discrete prefix contribution

For $`\theta\gt 0`$ and $`n\ge1`$ one has
```math
 \sum_{i=1}^n \lceil \theta i\rceil\ \ge\ \frac{\theta n^2+n}{2}.
 \tag{6}
```
Indeed for $`m=\lceil\theta n\rceil`$ the left side counts pairs $`1\le i\le n`$, $`0\le j\lt \theta i`$ of integers. Sum first over $`0\le j\lt m`$ to obtain at least
```math
 mn-\frac{m(m-1)}{2\theta}
 =\frac{\theta n^2+n}{2}+\frac{(m-\theta n)(1-m+\theta n)}{2\theta}.
```

Put $`\alpha=\sigma(A)`$, $`\beta=\sigma(2rB)`$, $`\eta=\sqrt{\alpha\beta}`$. Assume $`\alpha\gt 0`$. By the bottom and combined prefix tests on $`2rB`$,
```math
 \begin{aligned}
 a+b+2c&\ge 2\beta\sum_{u\in U}\big((n-u)+(n-d-u)_+\big)
 \\ &= 2\beta \sum_{i=1}^n |A\cap([i]\times[2])|
 \\ &\ge 2\beta\sum_{i=1}^n\lceil2\alpha i\rceil
 \ge 2\alpha\beta n^2+\beta n .
 \end{aligned}
```
The second line uses (1). When $`\beta\ge4\alpha`$, we have $`\beta\ge2\eta`$. The last expression is at least $`(2\eta n)(2\eta n+2)/2`$, so (5) gives $`S\ge2\eta n`$. For the bottom prefix alone, (3) and (6) similarly give
```math
 x(x+1)\ge 2a\ge 2\beta\sum_{i=1}^n\lceil\alpha i\rceil
 \ge \alpha\beta n^2+\beta n\ge(\eta n)(\eta n+1).
```
This proves both tests. The case $`\beta\lt 4\alpha`$ follows from the [earlier two-row ratio theorem](https://github.com/1337isnot1337/solved-conjectures/blob/bef289244efc7a2cc443c2aa503d7c76398fab1f/research/bulinski-rectangular-density/LAYERS.md) at orders $`r,2r`$. This finishes the proof.

[Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1411) · [A separate hypothesis on bottom gaps at all orders](GAPS.md)
