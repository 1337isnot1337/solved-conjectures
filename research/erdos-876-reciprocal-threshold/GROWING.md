# The reciprocal sum when the initial block grows

OpenAI Codex and Cinna Davis, 27 December 2026

For positive integers $`d,N`$ with $`N\ge d`$, consider sets $`Y`$ of integers at least $`N`$. Forbid each $`y\in Y`$ from being a sum of distinct smaller elements of $`Y`$ plus a remainder in $`[0,d-1]`$, allowing the empty sum. Let $`R_d(N)`$ be the supremum of $`w(Y)=\sum_{y\in Y}1/y`$ over these sets. As in the [limiting theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PROOF.md), finite sets suffice.

**Theorem.** As $`d\to\infty`$, uniformly in $`N\ge d`$,
```math
 d R_d(N)=\log\frac d{\log d}+
       \log\left(1+\frac{d^2}{N\log d}\right)+O(1).
 \tag{1}
```
All logarithms are natural and the error here is absolute.

For [Erdős problem 876](https://www.erdosproblems.com/876), suppose the first omitted power of two is $`d=2^r`$. All smaller powers are present. No other terms below $`d`$ can occur, since they are sums of these powers. Their subset sums supply all the remainders. The supremum of the **whole** reciprocal sum under this condition is therefore
```math
 2-\frac2d+R_d(d+1)
 =2+\frac{2\log d-2\log\log d+O(1)}d.
 \tag{2}
```
The extra logarithm in (1) disappears into the bounded error for $`N\ge d^2/\log d`$. The [expansion for a fixed block](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/CORRECTIONS.md) has a different error estimate and does not imply (1).

We use the sparse estimate and the ideas of interval enlargement, reflection and optimization from [*Two correction terms for the reciprocal sum of a sum-free sequence*](https://github.com/TenLights-Nanxiao/sum-free-reciprocals/blob/4aa3f490c6a16ff2c79a44d4499ffa2f68de6e4b/paper.typ). Here the initial interval of remainders has length $`d`$, and two distinct terms can never be closer than $`d`$. To enlarge that interval, we first find two **subset sums** at distance less than $`d`$ with controlled cost. We then choose between two starting scales to retain both logarithmic savings in (2).

## 1. Progressions

Put $`k=\lfloor d/\log d\rfloor`$, $`q=d-1+k`$, and
```math
 m=\lceil N/q\rceil,\qquad b=(k+1)m+\binom{k+1}{2}.
```
Take all $`qj+1`$ with $`m\le j\lt b`$. The smallest sum of $`k+1`$ distinct such terms exceeds every term of the progression, by the definition of $`b`$. With two through $`k`$ summands, their number plus the remainder is between 2 and $`q`$, hence cannot be 1 modulo $`q`$. A single summand is excluded by the spacing. This construction is related to the short progressions studied in [Puniru’s report, Section 5](https://github.com/Puniru01/erdos-876-note/blob/d1e7198a05528409fdef8ccdedf8c413380ba39c/REPORT.md).

By comparison with an integral,
```math
 d w(Y)\ge\frac d q\sum_{j=m}^{b-1}\frac1{j+1}
 \ge \frac d q\log\frac{b+1}{m+1}.
```
The ratio in the logarithm is at least $`(k+1)(1+k/m)/4`$, while $`m\le2N/d`$. Since $`d/q=1+O(1/\log d)`$ and the logarithm is $`O(\log d)`$, this gives the lower bound in (1).

## 2. Finding close subset sums

**Lemma.** Let $`d\le A\le B`$ be real endpoints with $`d`$ integral. Suppose $`V\subset[A,B]`$ satisfies the exclusions above and $`w(V)\gt30/d`$. Then there are disjoint subsets of $`V`$ with sums $`s,t`$ such that
```math
 s\lt t\lt s+d,\qquad s\le B,
 \qquad\text{the weight of their union is at most }3/A .
 \tag{3}
```

*Proof.* Split $`V`$ into intervals $`I_i=[2^iA,2^{i+1}A)`$ for $`i\ge0`$. Those with fewer than $`2^{i/2}`$ terms contribute in total less than $`4/A`$. Number the other intervals in increasing order, starting at 1. The first of these has weight at most $`2/d`$ by the spacing of its terms.

For the $`j`$th such interval $`I_a`$, $`j\ge2`$, take the earlier interval $`I_i`$ numbered $`\ell=\lfloor j/2\rfloor`$. Choose $`p=\lceil 2^{i/2}\rceil`$ terms there and form the $`p+1`$ successive partial sums, starting with 0. Translate the $`m_a`$ terms of $`V`$ in $`I_a`$ by each of these sums. All points are distinct. Indeed an equality between rows would express one of the later terms as another plus a nonempty sum of earlier terms.

If two points differ by less than $`d`$, they are from different rows. Cancel the common initial terms in their partial sums. The two later terms must be distinct since every earlier term is at least $`d`$. The sums now have disjoint supports and one is a single term at most $`B`$. Their combined weight is at most
```math
 \frac{p}{2^i A}+\frac2{2^a A}\le\frac3A.
```
This proves (3) in that case.

Otherwise all points are spaced at least $`d`$ apart, so
```math
 (p+1)m_a\le1+(2^a A+p2^{i+1}A)/d .
```
Thus the contribution of this interval multiplied by $`d`$ is at most
```math
 2\cdot2^{-i/2}+2^{i+1-a}
 \le 2\cdot2^{-(\ell-1)/2}+2^{1+\ell-j}.
```
Here $`i\ge\ell-1`$ and $`a-i\ge j-\ell`$. The sum over $`j\ge2`$ is at most $`4/(1-2^{-1/2})+4\lt18`$. Including the earlier contributions would give $`d w(V)\lt24`$, a contradiction. This proves the lemma.

## 3. Enlarging the interval

Write $`Y(x)=|Y\cap[1,x]|`$. Spacing gives
```math
 dY(x)\le x,\qquad d(Y(x)-Y(t))\le x-t+d\quad(0\le t\le x).
 \tag{4}
```
We use two elementary bounds. If $`F Y(x)\le x`$ on $`[a,b]`$ with $`a\gt0`$, partial summation gives
```math
 F w(Y\cap(a,b])\le 1+\log(b/a).
 \tag{5}
```
For any subset $`Z`$ with $`F Z(x)\le x`$ for all $`x\ge0`$, $`F\ge1`$, the [sparse estimate, equation (3)](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PROOF.md) gives
```math
 F w(Z)\le2\log F+4+\log10.
 \tag{6}
```

Set $`\delta_0=1/100`$ and $`K=10^4`$. For $`d^{-1/8}\le\delta\le\delta_0`$ use the starting points
```math
 A=\max(N,d^2),\qquad A_\delta=\max(N,\delta d^2).
```
Let $`B`$ be the first term at which $`w(Y\cap(A,B])\ge K/d`$. If none exists then (4)–(5) give $`d w(Y)\le\log(A/N)+O(1)`$. This suffices for (1), since
```math
 \frac d{\log d}\left(1+\frac{d^2}{N\log d}\right)
 \ge\max(1,d^2/N)
```
for large $`d`$.

Otherwise the analogous first term $`B_\delta`$ above $`A_\delta`$ exists and is at most $`B`$. In particular
```math
 \begin{aligned}
 d w(Y\cap[1,B])&\le\log(A/N)+O(1),
 \\ d w(Y\cap[1,B_\delta])&\le\log(A_\delta/N)+O(1).
 \end{aligned}
 \tag{7}
```
Here the overshoot is at most $`1/N`$ and the possible term $`N`$ also costs at most $`1/N`$.

Put $`H=\lceil(1+6\delta)d/2\rceil\lt d`$. We claim that for some nonnegative integer $`a`$,
```math
 [a,a+2H]\subset [0,d-1]+\Sigma(Y\cap(A_\delta,B_\delta]),
 \qquad a\le 7\delta d B_\delta ,
 \tag{8}
```
where $`\Sigma`$ denotes all subset sums. Start with $`[0,d-1]`$. Apply (3) to the available terms in $`(A_\delta,B_\delta]`$. Replace the current integer interval by the union of its translates by $`s`$ and $`t`$ and remove the terms of the two representations. The translates overlap, the left end advances by at most $`B_\delta`$, and the diameter increases by at least one. We need at most $`2H-d+1\le 7\delta d`$ steps for all sufficiently large $`d`$. The weight spent is at most $`21\delta d/A_\delta\le21/d`$. This leaves more than $`30/d`$ at every step, proving (8).

## 4. Where the sum can accumulate

Choose a value of $`\delta`$ using the range
```math
 I=[d^{1/4}B,d^{1/2}B],\qquad
 \epsilon=\min\left(\delta_0,\min_{x\in I}\left(\frac{x}{dY(x)}-1\right)\right),
 \qquad \delta=\max(\epsilon,d^{-1/8}).
```
These minima exist by (4) and the finite number of jumps. Put
```math
 X=10^9\delta d\max(B_\delta,\delta B),\qquad Z=Y\cap(X,\infty).
```
In particular $`X\ge10^9d^{3/4}B`$, so $`I`$ lies below $`X`$. We will prove
```math
 d w(Z)\le
 \begin{cases}
 O(1),&\epsilon\lt\delta_0,
 \\ (\delta_0/16)\log d+O(1),&\epsilon=\delta_0 .
 \end{cases}
 \tag{9}
```

First suppose $`\epsilon\lt\delta_0`$ and fix $`E\in I`$ with $`E\le(1+\delta)dY(E)`$. By (4),
```math
 dY(t)\ge t-\delta E-d\quad(0\le t\le E).
```
Reserve $`d`$ terms in $`(E/4,E/2-2]`$. There are enough by the last bound at $`E/2-2`$ and (4) at $`E/4`$, since $`E\ge d^{1/4}B\ge d^{9/4}`$.

For each integer $`t\in[E/2,E]`$ take the set $`U`$ of terms in $`(B,t]`$ excluding the reserved terms and those with $`|2y-t|\le H`$. The latter interval has diameter $`H\lt d`$, so loses at most one term. Since $`B+d^2+d=o(\delta E)`$ uniformly,
```math
 d|U|\ge t-\delta E-o(\delta E)\ge(1-3\delta)t.
```
Some two distinct members $`u,v`$ satisfy $`|u+v-t|\le H`$. Otherwise all points in $`U`$ and $`t-U`$ together have mutual distance greater than $`H`$, using the central deletion for identical summands. The union, with $`2|U|`$ points in $`[0,t]`$, would give
```math
 (1+6\delta)(1-3\delta)t\le 2H|U|\le t+H ,
```
impossible since $`H=o(\delta t)`$ and $`\delta\le1/100`$.

Add $`u,v`$ to the representation of $`a+H+t-u-v`$ in (8). No reserved term is used, so we obtain a whole interval of diameter at least $`E/2-2`$, starting at $`a+H+\lceil E/2\rceil`$. Adjoining the reserved terms one at a time extends this interval to the right by their sum, because each is at most its initial diameter. Its left endpoint is below $`X`$ by (8), and its right endpoint exceeds $`V=dE/4`$. Here $`V/X\gg d^{1/4}`$ uniformly. Thus every integer in $`[X,V]`$ is represented using only terms at most $`E\lt X`$ and a remainder in $`[0,d-1]`$.

No member of $`Z`$ or positive difference of two members of $`Z`$ can belong to $`[X,V]`$. A subset of $`Z`$ of diameter at most $`V`$ therefore has diameter below $`X`$ and at most $`(X+d)/d`$ members. Partitioning $`(V,x]`$ from the right into intervals of length $`V`$ gives $`F Z(x)\le x`$ with $`F=Vd/(X+d)`$. We have $`F/d\gg d^{1/4}`$ and $`F`$ is polynomially bounded in $`d`$ since $`E/B\le d^{1/2}`$. Equation (6) proves the first part of (9).

If $`\epsilon=\delta_0`$, then $`p=Y(B)\ge K A/d\ge Kd`$. Translate the terms of $`Z`$ through $`x\gt X`$ by successive partial sums of the $`p`$ terms through $`B`$, including the zero translate. Disjointness gives
```math
 (p+1)Z(x)\le x+pB,\qquad
 Z(x)\le B+x/p\le\bigl((10^9\delta_0^2)^{-1}+K^{-1}\bigr)x/d
       \le x/(8000d).
```
Now (6) with $`F=8000d`$ proves the other part of (9), since $`2/8000\lt\delta_0/16`$.

## 5. Combining the scales

Use (7) through $`B_\delta`$ if $`B_\delta\ge\delta B`$, and through $`B`$ otherwise. Denote the chosen endpoint by $`P`$. In both cases
```math
 d w(Y\cap[1,P])+\log(X/P)
 \le \log(A_\delta/N)+\log(\delta d)+O(1).
 \tag{10}
```
In the second case this uses $`\delta A\le A_\delta`$.

On $`(P,X]`$ use (5) with $`F=d`$, splitting at both ends of $`I`$ and improving $`F`$ to $`(1+\epsilon)d`$ inside $`I`$. This subtracts $`\epsilon\log d/(4(1+\epsilon))`$ from the logarithmic bound. Adding (9) still leaves a saving of at least $`(\epsilon/8)\log d`$. Thus
```math
 d w(Y)\le
 \log\max(1,\delta d^2/N)+\log(\delta d)-(\delta/8)\log d+O(1),
```
since $`(\delta-\epsilon)\log d=O(1)`$. Put $`u=\delta\log d`$. Then
```math
 \max(1,\delta d^2/N)\le
 \max(1,u)\left(1+\frac{d^2}{N\log d}\right).
```
The function $`\log u+\log\max(1,u)-u/8`$ is bounded above on the positive reals. Substitution proves the upper bound in (1).

The constants in this argument are chosen for the uniform asymptotic result. It gives no improvement here to the explicit bounds for the small omitted powers relevant to [Yang’s threshold question](https://files.sciengine.com/pdfs/1674-7216/3NvsX74oSKhDF8fQo.pdf#page=19).
