# A positive density of monochromatic saturated sums

Research note for [#1136](https://github.com/1337isnot1337/solved-conjectures/issues/1136), 12 December 2026. This necessary condition strengthens the [finite-union obstruction](README.md) for [Erdős–Sárközy–Sós, Problem 9](https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf#page=18). It gives no contradiction or construction. No independent review or priority claim.

**Claim.** Suppose every integer has at most two unordered representations as a sum from $`A\subseteq\mathbb N`$, allowing equal summands. Suppose also $`A(N)=|A\cap[1,N]|\ge c\sqrt N`$ for all sufficiently large $`N`$, with $`0\lt c\le1`$. For every fixed positive integer $`h`$ there is $`\eta(c,h)>0`$ such that for every sufficiently large $`N`$ and every $`h`$-coloring of $`A\cap[1,N]`$, at least $`\eta N`$ distinct sums have two different representations in this prefix with all four summands of one color.

**Proof.** Counting unordered pairs gives $`A(L)\le 2\sqrt L`$ for positive integers $`L`$. Choose an integer $`K\ge 4/c`$, put $`\delta=c/(2h)`$ and choose an integer $`J\ge16h/\delta^2`$. For $`0\le i\lt J`$ take $`L_i=\lfloor N/K^{2i}\rfloor`$. Each disjoint interval $`(L_i/K^2,L_i]`$ contains at least $`c\sqrt{L_i}/2`$ elements for large $`N`$, since the omitted prefix has at most $`2\sqrt{L_i}/K`$ elements. Keep one color class of size $`m_i\ge\delta\sqrt{L_i}`$ there.

Put $`u=\lfloor N/K^{2J}\rfloor`$. In interval $`i`$ partition $`[1,L_i]`$ into at most $`2L_i/u`$ consecutive blocks of length at most $`u`$. By Cauchy–Schwarz on the occupancies the number of selected pairs in common blocks is at least
```math
 \frac{u m_i^2}{4L_i}-\frac{m_i}2
 \ge\frac{u\delta^2}{4}-\sqrt N
 \ge\frac{u\delta^2}{8}
```
for sufficiently large $`N`$ because $`u`$ grows linearly in $`N`$. All pairs are distinct across the intervals. Group the resulting at least $`2hu`$ pairs by color and positive difference, giving at most $`hu`$ groups. A group of size $`t\ge1`$ gives $`\binom t2\ge t-1`$ collisions, hence at least $`hu`$ collisions in total.

A collision between $`(a,a+r)`$ and $`(b,b+r)`$ with $`a\lt b`$ gives $`a+(b+r)=(a+r)+b`$. The two representations are distinct, even if the inner terms coincide. For a fixed sum these must be its only two representations. The smallest and largest summands are forced to be $`a`$ and $`b+r`$, leaving at most two assignments of the inner terms to $`a+r`$ and $`b`$. Thus there are at least $`hu/2`$ different sums. One may take $`\eta=h/(4K^{2J})`$.
