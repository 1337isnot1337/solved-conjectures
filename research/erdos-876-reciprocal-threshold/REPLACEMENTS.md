# Close sums by replacing groups of terms

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

Let $`N\ge d`$ be positive integers. Call a finite set $`Y=\{y_1\lt y_2\lt\cdots\}`$ of integers at least $`N`$ admissible if no member is a sum of distinct smaller members plus an integer in $`[0,d-1]`$. Allow the empty sum. Write
```math
 \ell=\log d,\qquad K=d/\ell,\qquad
 W(U)=\sum_{u\in U}d/u,\qquad Y(x)=|Y\cap[1,x]|.
```
In particular the gaps of $`Y`$ are at least $`d`$. We let $`d\to\infty`$. Throughout assume
```math
 W(Y)\ge\log K+\log(1+Kd/N)-C_0
 \tag{1}
```
for a fixed $`C_0`$. The [estimate with bounded error](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/GROWING.md) shows that we may impose (1) for some absolute $`C_0`$ in studying the supremum to within $`o(1)`$.

We will get a pair of subset sums of difference at least $`(1-o(1))t`$ but less than $`d`$, for $`t`$ of order $`K`$. The smaller sum costs little more than $`S_t=y_1+\cdots+y_t`$. This cost matters because a sufficiently wide pair of sums can force almost all the weight to come before it.

## 1. Where to find many consecutive terms

Fix $`0\lt\alpha\lt1/20`$ and $`C\ge2`$. Use the first term $`B`$ for which
```math
 W(Y\cap(\max(N,d^2),B])\ge 10^4 .
```
It exists for all sufficiently large $`d`$. Otherwise the spacing bound would give
$`W(Y)\le \log\max(1,d^2/N)+O(1)`$, contradicting (1). In particular $`Y(B)\ge 10^4 d`$.

We will use three facts. In the first two, the implicit constants can be chosen independently of $`\alpha,C`$.

1. For some constant $`D\ge1`$,
```math
 W(Y\cap(B,DKB])\ge\log K-O(\log\ell),\qquad
 W(Y\cap(B,\infty))\ge\log(K/\ell)-O(1).
 \tag{2}
```
2. With
```math
 I=[B K^{3\alpha},B K^{1-\alpha}],\qquad
 P=\ell\min_{x\in I}\left(\frac{x}{dY(x)}-1\right),
 \tag{3}
```
we have $`0\le P\le D`$ after increasing $`D`$ if necessary. Choose $`E\in I`$ attaining the minimum.
3. There is an $`L`$ with $`BK^\alpha\le L`$ and $`(C+2)L\le BK^{2\alpha}`$ such that
```math
 d\,|Y\cap[L,(C+2)L]|=(C+1)L-o(L).
 \tag{4}
```

Here are details. In the notation of [Sections 3–5 of the bounded-error proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/GROWING.md), our $`B`$ is the same endpoint, and our $`K`$ replaces $`d/\log d`$, not the constant there. The last upper bound there gives
```math
 W(Y)\le \log K+\log(1+Kd/N)
 +\log\max(1,u)+\log u-u/8+O(1)
```
with $`u=\delta\ell`$. Hence $`u`$ stays bounded above and away from zero. In particular $`\delta`$ is the actual minimum of $`x/(dY(x))-1`$ on $`[d^{1/4}B,d^{1/2}B]`$ for large $`d`$. This interval lies in $`I`$, proving the second fact. The cutoff $`X`$ of that proof satisfies $`X\le 10^9\delta d B`$, so its (9) bounds the weight above $`D K B`$ by $`O(1)`$. The weight through $`B`$ is at most $`\log\max(1,d^2/N)+O(1)`$ by spacing and the definition of $`B`$. Subtraction from (1) proves (2).

To see (4), partition the interval from $`BK^\alpha`$ to $`BK^{2\alpha}`$ into successive intervals of ratio $`C+2`$, ignoring a final shorter one. If a full interval $`[L,(C+2)L)`$ has fewer than $`((C+1)-\xi)L/d`$ terms for a fixed $`\xi\in(0,1)`$, packing them from the left at spacing $`d`$ gives weight at most $`\log(C+2-\xi)+O(d/L)`$. Otherwise the bound $`\log(C+2)+O(d/L)`$ always holds. Apply the spacing bound also to the initial and remaining parts of $`(B,DKB]`$. There are order $`\ell`$ full intervals and the total loss permitted in (2) is $`O(\log\ell)`$. Thus the least relative deficit tends to zero, as required. This reasoning also shows that every subinterval of $`[L,(C+2)L]`$ of length $`s`$ contains $`s/d+o(L/d)`$ terms, uniformly in its endpoints, by spacing on the complement.

## 2. Building the close sums

**Replacement lemma.** Let $`t/K`$ stay bounded above and away from zero, and let $`r=o(K)`$ be a nonnegative integer. With $`L`$ as in (4) there are two subset sums $`s,s+\Delta`$ supported on
```math
 \{y_{r+1},\ldots,y_t\}\ \cup\ (Y\cap[L,(C+2)L])
```
such that
```math
 t-o(K)\le\Delta\le3d/4,\qquad
 s+\Delta\le S_t+4t y_t/C+2L.
 \tag{5}
```
The supports of the two sums may overlap. Each sum separately uses distinct terms.

*Proof.* We have $`y_t\le B`$. Partition the terms $`y_{r+1},\ldots,y_t`$ in order into groups of size $`\lfloor CL/y_t\rfloor`$, with a possibly shorter final group. There are at most $`2t y_t/(C L)+1`$ groups. We add one starting term $`c`$ from $`Y\cap[L,2L]`$ per group. Its purpose is to make many partial sums land close to another member of $`Y`$.

Process one group at a time. Exclude from the interval in (4) all starting terms and replacement terms of earlier groups. This costs $`O(t)=o(L/d)`$ terms. For the current group write $`P_i`$ for its partial sums, $`P_0=0`$. They satisfy $`P_i\le CL`$. There is an available $`c`$ for which all but an $`o(1)`$ fraction of the positive indices $`i`$ have an available term $`z`$ in (4) with
```math
 |z-(c+P_i)|\le 2d/3.
 \tag{6}
```
Indeed, place intervals of radius $`d/2`$ about the available terms in (4). The interiors are disjoint and the uncovered length in $`[L,(C+2)L]`$ is $`o(L)`$. For fixed $`i`$, each failing choice of $`c`$ gives a missed interval of radius $`d/6`$ about $`c+P_i`$. These intervals have disjoint interiors as $`c`$ varies and protrude by at most $`d/6`$ at either end of the range. There are $`o(L/d)`$ failures among $`(1+o(1))L/d`$ choices. This is uniform over all the shifts and earlier exclusions. Averaging over $`c`$ proves the assertion.

Initially use $`c`$ and all terms of the group. Put $`z_0=c`$. At each successful index in increasing order, replace the previous $`z_j`$ and the terms from index $`j+1`$ through $`i`$ by one $`z_i`$ satisfying (6). To justify the procedure, stop as soon as the total decrease in the sum over all processed groups reaches $`t`$. Before stopping the decrease in the present group is $`c+P_j-z_j\in[0,t)`$ by induction. Hence $`z_i`$ differs from $`z_j+P_i-P_j`$ by at most $`2d/3+t\lt d`$. It cannot equal or exceed this sum. That would represent it by at least two distinct smaller members and an allowed remainder. Also $`z_i\gt z_j`$, since $`P_i-P_j\ge d`$ and $`z_j\le c+P_j`$. The replacement is valid and decreases the sum by a positive integer. Failed indices need no replacement, and their terms can be included at the next success.

The last decrease is at most $`2d/3+t`$, so the total decrease is at most $`3d/4`$ for large $`d`$. If the procedure does not stop early, it makes at least $`(1-o(1))(t-r)`$ replacements. In both cases compare the sums before and after, using only the groups reached. Every term from the interval in (4) is distinct from the original small terms, and the exclusions keep different groups disjoint. The total cost of starting terms is at most $`2L(2t y_t/(C L)+1)`$. This proves (5).

## 3. From a pair to a bound for the tail

**Cutoff lemma.** Let $`\eta\gt0`$ be fixed. Suppose there is an integer interval of diameter at least $`d+(P+\eta)K`$ starting at a nonnegative integer $`a=O(KB)`$. Suppose every integer there is a subset sum plus a remainder in $`[0,d-1]`$, using only members through $`(C+2)L`$ and a fixed set of $`O(1)`$ further members through $`E`$. Then
```math
 T=a+2E,\qquad W(Y\cap(T,\infty))=o(1),\qquad
 T\gg KB/\ell .
 \tag{7}
```
For example, two subset sums $`s,s+\Delta`$ with $`(P+2\eta)K\le\Delta\le d`$ suffice with $`a=s`$, since adjoining the remainders gives diameter $`d-1+\Delta`$.

*Proof.* We use reflection as in the [bounded-error estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/GROWING.md), keeping the leading coefficient of $`P`$. Put $`H=\lceil(d+(P+\eta/2)K)/2\rceil`$. The given interval contains $`[a,a+2H]`$ for large $`d`$. Choose $`0\lt\theta\lt1/4`$ so small that $`D/(1-\theta)\le D+\eta/8`$. For every $`v\le E`$, $`v\ge0`$, spacing and (3) give
```math
 dY(v)\ge v-(P/\ell)E-d.
```
We can reserve $`d`$ terms in $`(\theta E/4,\theta E/2)`$ avoiding all the permitted supports above. Indeed $`(C+2)L+d^2=o(E/\ell)`$ and this interval contains at least $`(\theta/4-o(1))E/d`$ terms.

For an integer $`x\in[(1-\theta)E,E]`$, use the set $`U`$ of terms through $`x`$ after excluding the permitted supports, the reserved terms and those with $`|2y-x|\le H`$. This last exclusion costs at most one term as $`H\lt d`$. Thus
```math
 d|U|\ge x-PE/\ell-o(E/\ell)\ge x\left(1-\frac{P+\eta/4}{\ell}\right).
```
If no distinct $`u,v\in U`$ have $`|u+v-x|\le H`$, the points of $`U`$ and $`x-U`$ are together spaced by more than $`H`$ in $`[0,x]`$. But then
```math
 x+H\ge 2H|U|
 \ge x\left(1+\frac{P+\eta/2}{\ell}\right)
       \left(1-\frac{P+\eta/4}{\ell}\right),
```
which is impossible since $`H=o(x/\ell)`$ and $`P`$ is bounded. Such a pair represents $`a+H+x`$ by adding $`u,v`$ to a representation of $`a+H+x-u-v`$. All the terms used are at most $`E`$.

This gives an interval of diameter at least $`\theta E-2`$ starting before $`T`$. Adding the reserved terms successively extends the interval at least through $`V=\theta d E/5`$. Indeed each reserved term is less than its starting diameter. All integers from $`T`$ through $`V`$ are now represented using members at most $`E\lt T`$ and the allowed remainders. We have $`V/T\gg \ell K^{3\alpha}`$ and $`V/T=O(d)`$.

No term of $`Z=Y\cap(T,\infty)`$ or positive difference of two such terms lies in $`[T,V]`$. Every interval of length $`V`$ therefore contains at most $`1+T/d`$ members of $`Z`$. Since $`Z`$ starts beyond $`V`$, partitioning from the right gives
```math
 F\,|Z\cap[1,x]|\le x,\qquad F=Vd/(T+d).
```
Indeed for $`x\gt V`$ at most $`x/V`$ intervals are needed to cover $`(V,x]`$. The [sparse estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/GROWING.md) in (6) there gives $`W(Z)=O((d/F)\log F)=o(1)`$. Finally (2) and spacing give
```math
 \log(K/\ell)-O(1)\le W(Y\cap(B,T])+o(1)\le\log(T/B)+o(1).
```
This proves (7).

## 4. Two short differences in a dense interval

We record a consequence of the definition of $`E`$. For any fixed positive integer $`j`$, among the terms in $`(BK^{2\alpha},E]`$ we can choose two disjoint groups of $`j+1`$ successive terms, each with last minus first at most
```math
 j(d+PK)+o(K).
 \tag{8}
```
In fact, partition consecutive gaps into blocks of $`j`$ consecutive gaps. Their mean length as blocks is at most $`jE/(Y(E)-Y(BK^{2\alpha})-j)=j(d+PK)+o(K)`$ by (3) and spacing. Choose a shortest block and discard it and both neighbors, when present. The same bound on the mean, increasing the subtracted $`j`$ to $`4j`$, gives a second disjoint block.

In particular, if $`y_1=O(d)`$ and $`y_1/d`$ tends to a finite limit, then that limit is an integer $`m\ge1`$ and eventually $`y_1\gt md`$. For a nonintegral limit $`z`$, use (8) with $`j=\lceil z\rceil`$ and denote the endpoints by $`c,c'`$. Then $`0\lt c'-c-y_1\lt d`$, contradicting admissibility. For limit $`m`$ use $`j=m`$. If $`y_1\le md`$, the difference $`c'-c-y_1`$ is nonnegative and $`o(d)`$, again impossible.
