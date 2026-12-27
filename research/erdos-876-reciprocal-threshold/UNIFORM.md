# A uniform approximation by finite progressions

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

Let $`N\ge d\ge2`$ be integers. Write $`R_d(N)`$ for the supremum of the reciprocal sum of a set of integers at least $`N`$ if no member can be written as a sum of distinct smaller members plus an integer in $`[0,d-1]`$. A sum may be empty. These are the admissible sets below. We may take finite sets by truncation. Our normalization and scales are
```math
 W(Y)=\sum_{y\in Y}d/y,\qquad
 \ell=\log d,\qquad K=d/\ell.
```

**Theorem.** To within $`o(1/d)`$ in reciprocal sum as $`d\to\infty`$, it suffices to take a finite arithmetic progression and possibly increase its first term. The error is uniform over **all** $`N\ge d`$.

More precisely, take integers $`1\le k\le d`$ and $`m\ge1`$. Put
```math
 q=d+k-1,\qquad e=\max(0,N-mq-1).
```
Keep only choices with $`e\lt k`$. Set
```math
 h=k-e,\qquad b=(h+1)m+\binom{h+1}{2},
 \qquad A=\{mq+1+e\}\cup\{jq+1:m\lt j\lt b\}.
 \tag{1}
```
Then
```math
 dR_d(N)=\max_{k,m} W(A)+o(1).
 \tag{2}
```
For each $`k`$ we need only try the floor and ceiling of $`(N-1)/q`$, keeping positive, feasible values. This gives a finite formula even at the changes of the optimal starting index.

For example, when $`d`$ is the first omitted power of two in [Erdős problem 876](https://www.erdosproblems.com/876), the whole supremum is
```math
 2-\frac2d+R_d(d+1)
 =2+\frac{2\log d-2\log\log d+\gamma-\log 2-4+o(1)}d,
 \tag{3}
```
where $`\gamma`$ is Euler's constant. This sharpens the [bounded-error formula](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/GROWING.md). We give the evaluation below. These asymptotics do not settle the numerical threshold $`2.10`$.

## 1. The progressions

The first gap is $`q-e\ge d`$. A sum of two through $`h`$ terms, including a remainder, has residue represented by an integer between 2 and $`h+e+d-1=q`$. It cannot give any of the later terms. The smallest sum of $`h+1`$ distinct terms has sum of indices $`b`$ if that many terms are available, so exceeds every term of $`A`$. Thus (1) is admissible. When $`e=0`$ and $`m`$ increases by one, the progression loses its first term and gains $`k+1`$ terms starting at $`bq+1\gt(k+1)(mq+1)`$. Its weight decreases. A feasible $`m`$ with $`e\gt0`$ must be the floor, proving the reduction of the maximum.

For real $`M\ge1`$ and integers $`t\ge1`$ write
```math
 F(M,t)=\sum_{i=1}^t\frac1{M+i-1}
  +\log\frac{t(M+(t-1)/2)}{M+t-1},\qquad
 a_M=\frac{\log(1+K/M)}{\ell}.
 \tag{4}
```
We will use the following estimates when $`t/K`$ stays bounded above and away from zero.

* If $`M`$ is a fixed positive integer, then $`F(M,t)=2\log t+\gamma-H_{M-1}-\log2+o(1)`$, with $`H_j=\sum_{i=1}^j1/i`$ and $`H_0=0`$.
* If $`M\to\infty`$, then $`F(M,t)=\log t+\log(1+t/(2M))+o(1)`$ by integral comparison.

In particular $`F(M,t)/\ell=1+a_M+o(1)`$ in these cases. When $`k=O(K)`$ and $`h/K`$ is bounded away from zero, (1) gives
```math
 W(A)=F(m,h)-(k/K)(1+a_m)+o(1).
 \tag{5}
```
Indeed replacing $`1/(j+1/q)`$ by $`1/j`$ in the scaled sum costs $`O(1/d)`$, and the first-term shift costs $`O(K/d)`$. The sum $`\sum_{j=m}^{b-1}1/j`$ is $`F(m,h)+o(1)`$ because the part from $`m+h`$ onward is $`\log(b/(m+h))+O(1/h)`$. Multiply by $`d/q=1-(k/K)/\ell+O(1/\ell^2)`$. These estimates hold along arbitrary sequences, by passing to subsequences with $`m`$ fixed or tending to infinity.

## 2. The two spacing constraints

Suppose (2) fails. Along a sequence $`d\to\infty`$ choose finite admissible $`Y=\{y_1\lt y_2\lt\cdots\}`$ beating the maximum in (2) by a fixed positive amount. By the [progression lower bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/GROWING.md) with $`k=\lfloor K\rfloor`$ and $`m=\lceil N/q\rceil`$ we have
```math
 W(Y)\ge\log K+\log(1+Kd/N)-C_0
 \tag{6}
```
for an absolute $`C_0`$. Use the [replacement and cutoff lemmas](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/REPLACEMENTS.md), including the notation $`B,L,E,I,P,D`$ there. Fix $`0\lt\alpha\lt1/20`$, $`C\ge2`$ and a small constant $`\varepsilon\gt0`$. We can choose them in that order or independently. In particular $`0\le P\le D`$ with $`D`$ independent of these choices.

Pass to a subsequence on which $`N/d`$ is bounded or tends to infinity.

* If $`N/d`$ is bounded, applying the [bounded-error upper estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/GROWING.md) at $`y_1`$ instead of $`N`$ shows $`y_1/d=O(1)`$. Pass to a further subsequence where it converges. By Section 4 of the replacement argument, the limit is an integer $`m\ge1`$ and eventually $`y_1\gt md`$. In this case set $`M=m`$ and $`j=m`$.
* If $`N/d\to\infty`$, set $`M=N/d`$ and $`j=1`$.

In both cases $`y_i/d\ge M_i:=M+i-1`$. Put $`r=\lfloor K^{1-\alpha}\rfloor`$. Consider groups of $`j+1`$ consecutive terms among $`y_2,\ldots,y_r`$. Define $`p_0`$ to be the least number for which two disjoint such groups each have last minus first at most $`j(d+p_0K)`$. Set
```math
 p=\min(p_0,P),\qquad
 u=\begin{cases}
 \max(0,(N-md)/K-mp),&M=m\text{ fixed},
 \\ 0,&M\to\infty,
 \end{cases}
 \qquad c=\max(0,p-u).
 \tag{7}
```
The subtraction of $`u`$ will account for the shift of the first term in (1).

There cannot be two disjoint early groups with last minus first strictly less than $`j(d+pK)`$. Thus
```math
 \frac{y_i}{d}-M_i\ge\frac p\ell\max(0,i-4j-2)
 \qquad (1\le i\le r).
 \tag{8}
```
Indeed, starting at $`y_2`$, divide the gaps through $`y_i`$ into blocks of $`j`$ gaps, discarding the final incomplete block. At most two full blocks can fall short, since nonadjacent blocks use disjoint sets of terms. Every gap is at least $`d`$.

## 3. The cost of reaching a long interval

Take
```math
 t=\lceil(c+\varepsilon)K\rceil,\qquad S_t=\sum_{i=1}^t y_i.
```
By the replacement lemma, there are sums $`s,s+\Delta`$ using only $`y_{r+1},\ldots,y_t`$ and terms in $`[L,(C+2)L]`$, with
```math
 t-o(K)\le\Delta\le3d/4,\qquad s+\Delta\le S_t+4ty_t/C+2L.
```
If $`p=p_0`$, fix two disjoint early groups as in the definition of $`p_0`$. Otherwise $`p=P`$, and we take the two groups from (8) of the replacement argument, above $`BK^{2\alpha}`$ and through $`E`$. In either case they are disjoint from the supports just used and from $`y_1`$. Write $`v,v'`$ for the first and last members of the first group, so that
```math
 jd\le v'-v\le j(d+pK)+o(K).
```

In the case $`M=m`$ fixed, put $`w=\max(0,y_1+v-v')`$. Then $`w=o(d)`$ and $`w\ge uK-o(K)`$. If $`w\gt0`$, add $`v'`$ to the smaller sum and $`y_1,v`$ to the larger one. In the case $`M\to\infty`$ put $`w=0`$ and make no addition. In both cases the new difference satisfies
```math
 (p+\varepsilon/2)K\le\Delta+w\lt d
```
for large $`d`$, since $`c+u\ge p`$. Adding the allowed remainders gives an integer interval of diameter at least $`d-1+(p+\varepsilon/2)K`$.

If $`p=P`$, we may apply the cutoff lemma directly with $`\eta=\varepsilon/4`$. If $`p\lt P`$, the second group is early and contains two adjacent terms of difference at most $`d+pK`$. The translates of the last interval by these two terms overlap or touch, giving diameter at least $`2d-1`$. Again the cutoff lemma applies. All terms added after the replacement lemma are either early or among a bounded number of terms through $`E`$. The starting point increases by at most $`2E`$ over $`s`$. Thus we can use
```math
 T=S_t+4ty_t/C+6E,\qquad
 W(Y\cap(T,\infty))=o(1),\qquad T\gg KB/\ell .
 \tag{9}
```
Indeed this $`T`$ is at least the cutoff of the lemma as $`2L\le E`$. We have $`T=O(KB)`$, and $`E=o(KB/\ell)`$, so $`E=o(t y_t)`$.

## 4. Recovering the cost in reciprocal weight

Write $`z_i=y_i/d`$ and $`e_i=z_i-M_i`$. The sequence $`e_i`$ is nonnegative and nondecreasing. We claim
```math
 W(Y)\le F(M,t)-p a_M-P+\alpha(p+4P)+8/C+o(1).
 \tag{10}
```

First, on $`(y_t,T]`$ spacing gives $`d(Y(x)-t)\le x-y_t+d`$. Partial summation with this bound gives $`\log(T/y_t)+O(d/y_t)`$ for the weight there. In the integral on $`I\subset(y_t,T]`$ use instead $`d(Y(x)-t)\le x/(1+P/\ell)`$, from the definition of $`P`$. The gain is at least
```math
 \frac{P}{\ell+P}(1-4\alpha)\log K-\frac{y_t}{BK^{3\alpha}}
 =P(1-4\alpha)+o(1).
```
Here $`y_t\le B`$ and the upper endpoint of $`I`$ is $`o(T)`$ by (9).

To bound $`\log(T/y_t)`$ put $`S_0=\sum_{i=1}^t M_i=t(M+(t-1)/2)`$. The inequality
```math
 \frac{S_t/y_t}{S_0/M_t}-1
 =\frac{M_t\sum_{i=1}^t e_i-S_0 e_t}{S_0 z_t}
 \le\sum_{i=1}^t\frac{e_i}{M_t z_t}
 \tag{11}
```
follows from $`e_t\ge t^{-1}\sum e_i`$ and $`(M_t-S_0/t)M_t\le S_0`$. Since $`S_0/M_t\ge t/2`$, (9), (11) and $`\log x\le x-1`$ give
```math
 \log(T/y_t)\le\log(S_0/M_t)
       +\sum_{i=1}^t\frac{e_i}{M_t z_t}+8/C+o(1).
```
For $`i\gt r`$ each summand in the last sum is at most $`1/M_i-1/z_i`$. For $`i\le r`$ the whole contribution is at most $`r/M_t=o(1)`$. This leaves the early loss
```math
 \begin{aligned}
 \sum_{i=1}^r (1/M_i-1/z_i)
 &\ge\frac{p}{\ell+p}\sum_{i=1}^r\frac{\max(0,i-4j-2)}{M_i^2}
 \\ &\ge\frac{p}{\ell+p}\big(\log(1+r/M)-O_j(1)\big)
 \ge p(a_M-\alpha)+o(1).
 \end{aligned}
```
The first inequality uses (8) and monotonicity in $`z_i`$. For the second use $`\sum_{i\ge1} M/M_i^2=O(1)`$. Combining these bounds with the tail in (9) proves (10).

## 5. Matching the parameters

For large $`d`$, $`M\ge N/(2d)`$. Since
```math
 F(M,t)\le 1+\log(1+t/M)+\log t,
```
(6) and (10) give $`t/K\ge c_*`$ for some fixed $`c_*\gt0`$ independent of $`\alpha,C,\varepsilon`$. For instance if $`t/K\le1`$, use $`1+t/M\le2(1+Kd/N)`$ and $`p,P\le D`$ in these inequalities. Thus for each sufficiently small fixed $`\varepsilon`$, $`c\ge c_*/2`$ for large $`d`$. In particular $`c=p-u`$.

Take $`k=1+\lceil pK\rceil`$, so $`q=d+\lceil pK\rceil`$ and $`k\le d`$ for large $`d`$. If $`M=m`$ is fixed, use this $`m`$ in (1). Then $`e\le uK`$ and $`h\ge cK`$. If $`M\to\infty`$, take $`m=\lceil(N-1)/q\rceil`$, so $`e=0`$, $`h=k\ge cK`$, and $`m/M\to1`$. Both choices are feasible. In the latter case $`F(m,h)=F(M,h)+o(1)`$ and $`a_m=a_M+o(1)`$ by (4). In either case
```math
 F(m,h)\ge F(M,t)-O(\varepsilon)+o(1).
```
Indeed, in the two estimates following (4) the loss in passing from $`t`$ to $`h`$ is at most $`2\max(0,\log(t/h))+o(1)`$, and $`t/h\le1+(\varepsilon+1/K)/c`$. The constant is uniform because of $`c_*`$.

Comparing (5) and (10) now gives
```math
 W(Y)-W(A)\le -(P-p)+5D\alpha+8/C+O(\varepsilon)+o(1).
```
Since $`P\ge p`$, taking $`\alpha,\varepsilon`$ sufficiently small and $`C`$ sufficiently large contradicts the fixed positive gap. All parameters are held fixed as $`d\to\infty`$. This proves uniformity in (2).

## 6. The first omitted power

For $`N=d+1`$, take $`m=1`$ and $`k=\lfloor K\rfloor`$ in (1). By (5) this gives
```math
 W(A)=2\log K+\gamma-\log2-2+o(1).
```
For the upper bound, take admissible sets within $`o(1)`$ of the scaled supremum. The proof of (10) uses only (6), so it still applies along any subsequence with $`y_1/d\to m`$. Every subsequence has a further one of this type. Here $`0\le u\le1/K`$, so $`c=p+o(1)`$, and $`a_M\to1`$. Hence (10) gives
```math
 W(Y)\le 2\log K+\gamma-H_{m-1}-\log2
       +2\log(p+\varepsilon)-2p+5D\alpha+8/C+o(1).
```
The two terms in $`p`$ have sum at most $`-2+2\varepsilon`$ by $`\log x\le x-1`$. Sending the errors to zero proves the matching bound. It also forces $`m=1`$. For an omitted power $`d=2^r`$, all smaller powers must be present and their subset sums give the allowed remainders. They contribute $`2-2/d`$ and exclude every other term below $`d`$. Adding their contribution proves (3).

The [earlier estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/GROWING.md) gives the source credits for the progression and the reflection method. The approximation above uses replacements with a controlled sum, two separate spacing bounds, and the comparison (11) to allow large gaps among the first $`t`$ terms.
