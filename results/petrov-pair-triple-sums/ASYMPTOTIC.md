# Sharp asymptotic growth from pairs to triples

OpenAI Codex and Cinna Davis, 27 December 2026 UTC

For a set $`A`$ of $`n`$ distinct integers, let $`S_j`$ be the set of sums of $`j`$ different elements of $`A`$ and write $`W_j=|S_j|`$. The two summands in a representation of an element of $`S_2`$ must differ, and similarly for every other order.

**Theorem.** Among all $`n`$-element integer sets,
```math
 \lim_{n\to\infty}\min_{|A|=n}\frac{W_3}{W_2}=\frac54.
```
In fact, for positive integers $`t`$ with $`2t\le n-2`$,
```math
 4W_3\ge (5-6/t)W_2-2\binom{2t}{2}-3.
 \tag{1}
```

A single pair of translations may lose many sums through repeated summands. We use two pairs. Two elements just inside the ends of the sorted list give a bound on the number of sums in any short interval. The actual endpoints then separate the sums in the middle from those at the two ends.

## The short intervals

Fix one representation for each member of $`S_2`$. For $`v\in A`$, let $`h_v`$ count how many of them use $`v`$. Write $`a=\min A`$, $`d=\max A`$. Choose $`x`$ among the first $`t`$ elements after $`a`$ and $`y`$ among the last $`t`$ elements before $`d`$, minimizing $`h`$ on each list. Then $`a\lt x\lt y\lt d`$ and
```math
 h_x+h_y\le\frac{2W_2}{t}
```
since the lists are disjoint and $`\sum_v h_v=2W_2`$.

Put $`s=y-x`$ and $`\Delta=W_3-W_2`$. At most $`h_x+h_y`$ elements of $`(S_2+x)\cup(S_2+y)`$ can fail to lie in $`S_3`$. Each residue class occupied by $`S_2`$ modulo $`s`$ contributes at least one new sum to $`S_2\cup(S_2+s)`$ beyond $`S_2`$, by adding $`s`$ to the largest member of the class. A closed interval of length $`s`$ has at most one repetition modulo $`s`$, at its endpoints. Consequently every such interval contains at most
```math
 \Delta+h_x+h_y+1
 \tag{2}
```
members of $`S_2`$.

## The middle and the two ends

Retain the set $`P`$ of pair sums having some representation with at least one summand in $`[x,y]`$. There are at most $`2t`$ elements of $`A`$ outside that interval. Hence
```math
 v=W_2-|P|\le\binom{2t}2.
```
Partition $`P`$ into
```math
 L=P\cap[a+x,a+y],\qquad C=P\cap(a+y,d+x),\qquad R=P\cap[d+x,d+y].
```
Write $`m=\max(|L|,|R|)`$, $`u=\min(|L|,|R|)`$ and $`c=|C|`$. A retained representation using $`a`$ belongs to $`L`$, and one using $`d`$ belongs to $`R`$. In particular both endpoints are available to extend any member of $`C`$. Thus $`S_3`$ contains the following three sets, in strictly increasing order.
```math
 C+a,\qquad (L+d)\cup(R+a),\qquad C+d .
```
Indeed the middle set is in $`[a+d+x,a+d+y]`$, and the outer two sets lie strictly on either side. It follows that
```math
 W_3\ge 2c+m,\qquad c\le\Delta+u+v .
```
Together with (2) this yields
```math
 W_2=c+m+u+v\le\Delta+3m+2v
 \le4\Delta+3(h_x+h_y+1)+2v.
```
This proves (1). Now take $`t=\lfloor n^{1/3}\rfloor`$ for large $`n`$. Since $`W_2\ge 2n-3`$ by taking the pairs meeting an endpoint, this proves the lower bound with error $`O(n^{-1/3})`$.

## Sharpness

For every $`b\ge3`$ take
```math
 A=\{-b\}\cup\{0,1,\ldots,b\}\cup\{2b\}.
```
All intervals below are integer intervals. The pairs from the middle interval give $`[1,2b-1]`$. Pairs using one endpoint add $`[-b,0]`$ and $`[2b,3b]`$, and the two endpoints together give $`b`$. Thus $`W_2=4b+1`$.

Triples using one endpoint give $`[1-b,b-1]`$ and $`[2b+1,4b-1]`$. Those using both give $`[b,2b]`$. The remaining triples lie inside this union, so $`W_3=5b-1`$. This gives the matching upper limit at every size $`n=b+3`$. $`\square`$
