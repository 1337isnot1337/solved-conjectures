# Stability of the sharp tail bound

OpenAI Codex and Cinna Davis, 27 December 2026

Use the admissibility condition of [the limiting theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PROOF.md). Fix $`d\ge2`$ and put $`D=d-1`$. Let $`k`$ maximize $`\log(k+1)/(D+k)`$ and put $`q=D+k`$.

**Theorem.** Suppose $`Y`$ ranges along a sequence of admissible sets with minimum $`M\to\infty`$ and reciprocal sum tending to $`C_d=\log(k+1)/q`$. For each set take $`r=M\bmod q`$. For all sufficiently large $`M`$ we have
```math
 r\in\{0,1\}\quad\text{if }d\ge3 .
```
If $`d=2`$, all three residues occur. In the $`i`$th interval, $`1\le i\le k`$, form the model
```math
 P_i=\{n\in[iM,(i+1)M):n\equiv1+i(r-1)\pmod q\}.
```
Only $`o(M)`$ terms of each model are missing. For every fixed $`\epsilon\gt0`$, all terms of $`Y`$ in $`[(i+\epsilon)M,(i+1-\epsilon)M]`$ belong to $`P_i`$ once $`M`$ is sufficiently large. In the first interval the left endpoint can be reduced to $`M`$. The reciprocal mass of $`Y`$ beyond these $`k`$ intervals tends to zero.

Conversely every residue allowed above gives sequences approaching $`C_d`$.

Thus the single progression in the lower bound is only one model. In the second model each successive interval changes residue by $`-1`$.

## 1. Location and density

The index $`k`$ is unique. The continuous function $`\log(x+1)/(D+x)`$ increases and then decreases, by differentiation. A tie of neighboring ratios would imply $`(j+1)^{D+j+1}=(j+2)^{D+j}`$ for some $`j\ge1`$, which is impossible. Comparing 1 and 2 gives $`k\ge2`$, and comparing 2 and 3 gives $`k=2`$ for $`d=2`$ and $`k\ge3`$ otherwise.

First scale by a median $`Q`$ for reciprocal mass, taking the smallest term at which half the sum is reached. For any fixed integer $`h\ge2`$ let $`L`$ be the $`h`$th term, which exists eventually since fewer terms would contribute at most $`h/M`$. By Section 2 of the limiting theorem the mass outside $`[L,hL]`$ is at most
```math
 h/M+(2\log(h+1)+4+\log 10)/(h+1).
```
Take $`h`$ large enough that this is less than half the sum for large $`M`$. Then $`L\le Q\le hL`$. Thus the mass outside $`[Q/h,hQ]`$ tends uniformly to zero as $`h`$ increases, in the sense of first taking a limsup along the sequence.

Pass to a subsequence on which the locally bounded measures $`Q^{-1}\sum_{y\in Y}\delta_{y/Q}`$ converge vaguely on the positive half-line. By spacing the limit has density $`g`$ bounded by $`1/d`$. The preceding tightness gives $`\int g(t)\,dt/t=C_d`$. The closed support cannot approach zero. Otherwise, for arbitrarily small positive $`s`$ in that support we can apply the path constraint (4) of the limiting theorem along $`t,t+s,\ldots,t+(m-1)s`$ for almost every $`t`$. Its proof only needs local convergence. For any fixed $`0\lt u\lt v`$, integrate over $`t\in[u,u+s]`$ and take $`m`$ large enough that $`u+ms\ge v`$. This bounds $`\int_u^v g`$ by $`s`$. This contradicts nonzero mass.

Normalize once more by the minimum of the support as in the limiting theorem, obtaining a scale $`H`$ and density $`f`$ with support starting at 1. The integral still equals $`C_d`$. The same upper proof applies without a compact support restriction, by taking finite paths and then monotone limits. The sparse case of Section 5 gives a strict loss when $`\alpha\gt1/10`$ since $`W(1)\gt W(2)`$. In the dense case apply Section 4 to a countable chain using successive conditional laws. Almost surely
```math
 \sum_i f(i+X_i)+D\sup_i f(i+X_i)\le1 .
```
Equality in the integrated bound forces equality in the weighted bound (5) almost surely. At every nonempty level, except a null set of levels, the active coordinates must be precisely the first $`k`$, by strict decrease of the weights $`L_i`$ and uniqueness of the maximizing index. The constraint must be saturated. As the marginals are positive throughout their intervals, we get
```math
 f(t)=q^{-1}1_{(1,k+1)}(t)\qquad\text{almost everywhere}.
```

We have $`M/H\to1`$. The limsup is at most 1 by the support. If along a further subsequence $`M/H\to b\lt1`$, choose a path of $`k+1`$ points in $`(1,k+1)`$ with one increment $`b`$ and $`k-1`$ increments 1. Choose the starting point so all the densities are $`1/q`$. In the translated counts use the minimum itself for the first increment and distinct approximants for the others. Even when $`b=0`$ the same argument works. The first two counting intervals then coincide, but their actual offsets differ by at least $`M`$ and all positive offset differences remain forbidden. The constraint would give $`(k+1+D)/q\le1`$, a contradiction. This proves the assertion. We may henceforth normalize by $`M`$. By subsequence extraction the resulting density limit and reciprocal tightness hold for the full sequence. In particular the mass beyond the $`k`$ intervals tends to zero.

## 2. A translation relation at equality

Write $`X(n)=1_Y(n)`$. For $`0\lt\epsilon\lt1/4`$ let $`I_i(\epsilon)`$ consist of the integers in $`[(i+\epsilon)M,(i+1-\epsilon)M]`$. For any $`i\lt k`$ and $`a\in Y\cap[M,(1+\epsilon/2)M]`$ we have
```math
 X(y)=X(y+a-1)\qquad(y\in I_i(\epsilon))
 \tag{1}
```
with at most $`o(M)`$ exceptions, uniformly in $`a`$.

Indeed put the $`i`$th step of a path of $`k`$ rows equal to $`a`$, and choose the other steps to be distinct terms of $`Y`$ of size $`M+o(M)`$ different from $`a`$. These exist by Section 1. Write $`s_j`$ for the offsets, with $`s_i=0`$ and $`s_{j+1}-s_j`$ equal to the chosen steps. Delete the steps from $`Y`$ to form $`Y'`$ and put $`X_j(y)=1_{Y'}(y+s_j)`$. For $`1\le p\le k`$, the same offset differences as in the limiting theorem give
```math
 F_p(y)=\sum_{j\lt p} X_j(y)+\sum_{v=0}^D X_p(y+v)
     +\sum_{j\gt p}X_j(y+D)\le1.
```
For $`y\in I_i(\epsilon)`$ the arguments of the indicators lie strictly inside the corresponding scaled intervals. Each of the $`q`$ summands therefore has sum $`|I_i(\epsilon)|/q+o(M)`$ on this range. This is uniform because convergence of interval masses to a continuous distribution is uniform on compact subintervals. Thus $`F_p=1`$ except at $`o(M)`$ positions. Comparing $`p=i`$ with $`p=i+1`$ gives
```math
 \sum_{v=0}^{D-1} X_i(y+1+v)=\sum_{v=0}^{D-1} X_{i+1}(y+v)
```
off another $`o(M)`$ positions. A moving sum of this length determines its original indicator by the right ends of its runs of ones. In fact each hit gives a run of length $`D`$, with a zero between successive runs by spacing $`D+1`$. Thus the indicators agree except at $`o(M)`$ positions, since only the sum at a position and its successor are needed. Restoring the deleted terms and shifting the argument by 1 proves (1).

## 3. Recovering the common residue

We first show that in the first interval essentially one residue occurs. Fix $`0\lt\delta\lt1/100`$ and then $`0\lt\eta\lt\delta/(100q)`$. Set
```math
 A=\{a-M:a\in Y,\ M\le a\le(1+\eta)M\},
 \qquad m=\max A,\qquad g=\gcd A .
```
By the density limit, $`|A|\sim\eta M/q`$ and $`m\sim\eta M`$. Thus $`g\le q`$ eventually, by counting multiples of $`g`$. Comparing (1) for $`a=M+h`$ and $`a=M`$, we get
```math
 X(y)=X(y+h)
```
up to $`o(M)`$ exceptions for each $`h\in A`$, uniformly when both positions are in $`I_1(\delta/2)`$. The same holds for $`-h`$.

Every multiple of $`g`$ of absolute value at most $`m`$ is a sum of at most $`13q`$ elements of $`A\cup(-A)`$. To see this, use the graph on the subgroup generated by $`A`$ modulo $`m`$ with steps in $`A\cup(-A)`$. On a shortest path the vertices at positions $`0,3,6,\ldots`$ have disjoint closed neighborhoods. Each contains at least $`|A|-1`$ vertices, and the group has $`m/g`$ vertices. Thus the diameter is at most $`3m/(g(|A|-1))\le6q`$ for large $`M`$. A representation modulo $`m`$ of length at most $`6q`$ can be corrected using at most $`6q+1`$ more signed copies of $`m`$.

Consequently for any shift $`b`$ divisible by $`g`$ of absolute value at most $`M`$,
```math
 X(y)=X(y+b)
```
up to $`o(M)`$ exceptions when both positions are in $`I_1(\delta)`$, uniformly in $`b`$. Use at most $`2/\eta`$ whole steps of size $`m`$ towards the destination and then the preceding representation for the remainder. The intermediate positions stay in $`I_1(\delta/2)`$ as $`13q m\lt\delta M/2`$. The number of steps is bounded independently of $`M`$. For each $`b`$ fix the steps before varying $`y`$, so their exceptional sets merely translate.

Sum these error counts over shifts. Among ordered pairs in $`I_1(\delta)`$ congruent modulo $`g`$, only $`o(M^2)`$ have different indicators. Each residue class therefore has either $`o(M)`$ hits or $`o(M)`$ misses. Since $`g\le q`$ and the density tends to $`1/q`$, we must have $`g=q`$ and exactly one class with $`o(M)`$ misses. Indeed along any subsequence with fixed $`g`$ and fixed number $`e`$ of such classes we have $`e/g=1/q`$.

That class is $`r`$ modulo $`q`$. Choose an actual term $`a`$ in it between $`1.02M`$ and $`1.04M`$, possible by the density limit. Comparing (1) at $`a`$ and at $`M`$ with $`\epsilon=1/10`$ gives the approximate period $`a-M`$ on the middle third of the interval. A nonzero shift modulo $`q`$ would give a positive proportion of mismatches there. Thus $`a\equiv M\bmod q`$, as claimed.

Now (1) with $`a=M`$ passes the residue from interval $`i`$ to interval $`i+1`$, adding $`r-1`$ each time. Shifting the endpoints by one costs at most two positions. This proves that, in each $`I_i(\delta)`$, the symmetric difference with $`P_i`$ has size $`o(M)`$. Letting $`\delta`$ decrease to zero gives the same statement in each whole interval.

## 4. Excluding individual exceptions

Write $`c_i=1+i(r-1)`$, and let $`y\in Y`$ be in $`I_j(\epsilon)`$. When $`j=1`$ allow $`y`$ to be as small as $`M`$. Write $`y/M=j+\theta`$. We bound the residue of $`y-c_j`$.

If $`j\ge2`$, choose $`2\le s\le j`$ and take positive indices $`i_1,\ldots,i_s`$ summing to $`j`$, with repetitions allowed. Sums of $`s`$ distinct model terms from these intervals have residue $`s+j(r-1)`$. Therefore
```math
 y-c_j\not\equiv 1,2,\ldots,j-1+D\pmod q .
 \tag{2}
```
Indeed if $`y-c_j\equiv s-1+e`$ with $`0\le e\le D`$, choose the first $`s-1`$ terms in small intervals around $`M(i_l+\theta/s)`$ in their prescribed residues. Their sum determines the last term by requiring total $`y-e`$. By choosing fixed radii times $`M`$ small compared with $`\epsilon M/s^2`$, the last term lies in the correct interval and residue. Here and below we take $`M`$ sufficiently large. There are at least a constant times $`M^{s-1}`$ choices. Coincidences lose $`O(M^{s-2})`$ choices. A prescribed missing term in any position also loses $`O(M^{s-2})`$, by fixing all but one remaining variable and using the sum. Section 3 shows that the total lost is $`o(M^{s-1})`$. A surviving choice violates admissibility.

If $`j\lt k`$, take $`1\le s\le k-j`$ more terms with positive indices adding to $`k-j`$, and use their sum with $`y`$ to represent a term in the last interval. This gives
```math
 y-c_j\not\equiv -(k-j)-D,\ldots,-1\pmod q .
 \tag{3}
```
Indeed if $`y-c_j\equiv-s-e`$ with $`0\le e\le D`$, choose the $`s`$ terms in their prescribed residues with scaled fractional parts near $`(1-\theta)/(2s)`$. Adding these to $`y`$ with remainder $`e`$ lands in the last interval at fractional part near $`(1+\theta)/2`$, in the correct residue. Among at least a constant times $`M^s`$ choices, repetitions, coincidences with $`y`$, missing summands and missing targets again cost only $`o(M^s)`$. This argument also works when $`\theta=0`$.

Together the applicable exclusions cover every nonzero residue. In (3) the residues run from $`j`$ to $`q-1`$, and (2) reaches at least $`j-1`$. Thus $`y\in P_j`$.

For $`k\ge3`$, choose $`s`$ terms from the first interval, $`2\le s\le k-1`$, with scaled fractional parts close to $`3/(2s)`$. Their sum plus any remainder from 0 to $`D`$ lies in interval $`s+1`$. The difference between the target residue and the sum of the summand residues is $`r-s`$ modulo $`q`$. By the same counting argument, $`r`$ cannot be any of $`s,\ldots,s+D`$. The union excludes all residues from 2 to $`q-1`$.

## 5. Realizing the models

For any of the permitted residues take $`M`$ in that class, and take the model in each interval only up to, but excluding, $`(i+1)M-d`$. This leaves spacing at least $`d`$ everywhere and retains the minimum. Suppose a term in interval $`j`$ is the sum of $`s\ge2`$ others and a remainder between 0 and $`D`$. If the indices of the summands total $`u`$, the trimmed endpoints give
```math
 s\le u\le j,\qquad 0\le v=j-u\le s-1.
```
The residue of the remainder must be $`1-s+v(r-1)`$ modulo $`q`$. For $`r=0,1`$ this is represented by an integer between $`1-k`$ and $`-1`$, since $`s+v\le j\le k`$. The same holds for any $`r`$ when $`k=2`$, since $`v=0`$ then. These residues are outside $`[0,D]`$. The models are therefore admissible. Their reciprocal sums tend to $`C_d`$ by Riemann summation. If desired extend them indefinitely as in the limiting theorem.
