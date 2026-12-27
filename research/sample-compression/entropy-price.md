# Changing the probe price in the trace entropy argument

[Huang and Lu](https://doi.org/10.5281/zenodo.25174014) prove a quadratic upper bound for sample compression. Their equation (3.1) rewards entropy on the probes and charges for errors and for the probes themselves. They choose a maximizing pair and enlarge its probe set while keeping the distribution on concepts. Proposition 10.1 in their paper shows why their particular price of order $`1/d`$ can require quadratically many probes at the maximization step.

Here we allow an arbitrary nonnegative price. The obstruction can then occur at a different step. An exact maximizer with few probes and small error may still need many further probes before its distribution gives a majority robust to changes of representatives.

Issue <https://github.com/1337isnot1337/solved-conjectures/issues/2456> tracks the [linear sample compression problem](https://www.proofatlas.ai/open-problems/#problem-sample-compression-conjecture-linear-size-in-vc-dimension). The argument below concerns one method for that problem. In fact all our examples admit linear compression.

## Statement

Take a finite binary class $`C`$ on a finite domain $`S`$ and use the whole domain labeled zero as sample, with $`0\in C`$. Write $`\mathsf H`$ for Shannon entropy with natural logarithms. For a random concept $`H\sim\mu`$ and $`M\subseteq S`$, put

```math
A=4096,\qquad D=Ad\log(d+2),\qquad
p(\mu)=\max_{x\in S}\Pr(H(x)=1),
```

```math
\Phi_\gamma(M,\mu)=\mathsf H(H|_M)-D p(\mu)-\gamma |M|.
```

Here $`H|_M`$ is the trace. For any $`U\subseteq S`$ define the possible error at $`x`$ by

```math
e_x(U,\mu)=
\Pr_{H\sim\mu}\bigl(\exists h\in C:\ h|_U=H|_U,\ h(x)=1\bigr).
```

This charges a trace if some representative can be wrong at $`x`$. In particular, if $`e_x(U,\mu)>1/2`$, there exists a choice of one representative per trace whose majority with the trace weights of $`\mu`$ is wrong at $`x`$.

**Theorem.** There is an absolute $`c>0`$ such that for every sufficiently large integer $`d`$ and every $`\gamma\ge0`$, there are such a class of VC dimension exactly $`d`$ and a global maximizer $`(M,\mu)`$ of $`\Phi_\gamma`$ for which

```math
U\supseteq M,\quad \max_x e_x(U,\mu)<1/2
\quad\Longrightarrow\quad |U|\ge c d^2.
```

The price can depend on $`d`$. The example may depend on the price. For the middle range below, every maximizing probe set admits a maximizing law for which the conclusion holds. The proof does not require all maximizing laws to behave the same way. It does require keeping the chosen law when passing to the larger set of probes.

## The middle range

Suppose

```math
4096/d\le\gamma\le \log(d+2)/(2Ad).
```

We give the construction first. Its ordinary concepts have an index $`i`$, a small hidden set $`B`$ and an optional distinguished element $`a`$ of that set. A small number of probes can identify $`i`$. The other probes permit changes to $`B`$ that are invisible on many prescribed coordinates.

Put

```math
L=1024,\qquad K=Ld,\qquad I=[K]^8,\qquad G=|I|=K^8,\qquad
R=G/K,\qquad N=d^6,
```

where $`[k]=\{1,\ldots,k\}`$. Partition $`I`$ into $`d`$ equal parts $`P_1,\ldots,P_d`$ of size $`LR`$. An ordinary concept has $`i\in I`$, $`B\subseteq[N]`$ with $`|B|\le L`$, and $`a\in B\cup\{\bot\}`$, where $`\bot`$ denotes no distinguished element. Its labels are as follows.

- At $`t_Q`$ for each $`Q\subseteq I`$ of size at most $`R`$, it indicates $`i\in Q`$.
- At $`y_b`$ for each $`b\in[N]`$, it indicates $`a=b`$.
- At $`z_{j,F}`$ for each $`j\in[d]`$ and $`F\subseteq[N]`$ with $`|F|\le d^3`$, it indicates that $`i\in P_j`$ and $`B\cap F\ne\varnothing`$.

Add the zero concept. To set the VC dimension exactly, also include a separate family on $`d`$ fresh coordinates and one fresh marker. It realizes every binary string on these $`d`$ coordinates and has marker one. These additional concepts are zero at all the old coordinates. All previous concepts are zero at all the new coordinates.

A shattered set cannot mix old and new coordinates, since no concept has a one in both parts. The new coordinates have VC dimension exactly $`d`$. On the old coordinates the log of the number of concepts is at most

```math
\log\left(1+G\sum_{b=0}^{L}(b+1)\binom{N}{b}\right)
\le (8+6L)\log d+O(1).
```

For large $`d`$ this is less than $`d\log 2`$. This verifies the dimension.

### Bounds on an arbitrary maximizer

There is a set $`T`$ of $`8K`$ index probes $`t_Q`$ identifying $`i`$. For each of the eight positions and each value in $`[K]`$, take the set of indices having that value there. Each such set has size $`R`$. All nonordinary concepts have the all-zero trace on $`T`$, distinct from every ordinary trace.

The uniform law on the ordinary rows with $`B=\varnothing`$ has error $`1/K`$. Its score on $`T`$ is

```math
\log G-D/K-8K\gamma
\ge 8\log K-5\log(d+2)
\ge 3\log d
```

for sufficiently large $`d`$. Now fix a global maximizer, which exists by finiteness and continuity on a compact simplex. Write $`p=p(\mu)`$, let $`w`$ be its total probability of an ordinary row and let $`\nu`$ be its probability of a row from the separate family. The marker gives $`\nu\le p`$. For every $`Q`$ of size at most $`R`$, the probability of an ordinary row in $`Q`$ is at most $`p`$. Partitioning $`I`$ into $`K`$ such sets gives

```math
p\ge w/K,\qquad
\Pr(\text{ordinary with }i\in P_j)\le Lp.
```

The second bound comes from partitioning $`P_j`$ into $`L`$ sets of size $`R`$.

The entropy of the entire row is at most $`\log 3+(8+6L)\log d+O(1)+p d\log 2`$, by splitting into the three kinds of rows. Nonnegative score gives

```math
(D-d\log 2)p\le (8+6L)\log d+O(1),\qquad p\le 2/d
```

for large $`d`$.

Write $`Y`$ and $`Z`$ for the portions of $`M`$ consisting of $`y`$ and $`z`$ probes. Let $`J`$ record $`i`$ for an ordinary row and one of two separate symbols for the other two kinds. Conditional on $`J`$, each $`z_{j,F}`$ gives entropy zero unless the recorded index is in $`P_j`$. Thus

```math
\mathsf H(H|_Z\mid J)\le Lp|Z|\log 2\le (\gamma/2)|Z|.
```

In the last step we used $`p\le2/d`$ and the lower bound on $`\gamma`$. The trace on $`Y`$ is zero or has a single one. By the chain rule,

```math
\mathsf H(H|_M)\le
\log 3+w\log G+\nu d\log 2+\mathsf H(H|_Y)+(\gamma/2)|Z|.
```

First use $`\mathsf H(H|_Y)\le\log(N+1)`$. The nonnegative score then gives

```math
(D-d\log 2)p+(\gamma/2)|M|\le 14\log d+O(1).
```

Consequently $`p\le 1/(250d)`$ and $`|M|\le d^3`$ for all sufficiently large $`d`$.

We now use the probes that test for intersections. Write $`F_Y=\{b:y_b\in Y\}`$. An ordinary row with $`a\in F_Y`$ and $`i\in P_j`$ has a one at $`z_{j,F_Y}`$. This probe exists because $`|F_Y|\le d^3`$, and its marginal is at most $`p`$ even if it is outside $`M`$. Summing over the $`d`$ parts gives

```math
\Pr(H|_Y\ne 0)\le dp,\qquad
\mathsf H(H|_Y)\le\log 2+dp\log N.
```

Return to the entropy estimate and use $`p\ge w/K`$. The coefficient of $`p`$ after subtracting the error charge is negative. Hence

```math
3\log d\le\Phi_\gamma(M,\mu)
\le \log 6+w\left(\log G-
\frac{D-d\log 2-d\log N}{K}\right).
```

The expression in parentheses is $`(4+6/L)\log d+O(1)`$, so $`w\ge 7/10`$ for all large $`d`$.

Finally, replace $`Z`$ by the index probes $`T`$, keeping the law fixed. This loses at most $`(\gamma/2)|Z|`$ of trace entropy. Indeed the new trace identifies $`i`$ or identifies a row as nonordinary, and in the latter case all $`z`$ labels are zero. Thus the same conditional entropy bound applies given the new trace. The price saved is at least $`\gamma(|Z|-8K)`$. Maximality gives

```math
|Z|\le16K.
```

### Keeping the entropy and leaving room for an unseen label

For each ordinary row keep in $`B`$ just one witnessing element for each positive probe from $`Z`$, and also keep $`a`$ if $`y_a\in Y`$ and $`a\ne\bot`$. In every other case set the distinguished element to $`\bot`$. This is a map on rows, and we replace $`\mu`$ by its image. All labels on $`M`$ stay fixed. Off $`M`$ only changes from one to zero are possible. Thus the score cannot decrease, so the new law is again a global maximizer. Use this maximizing law from now on.

At most $`dp\le1/250`$ of its mass has a distinguished element, with $`p`$ the preceding bound on error. Also the expected number of positive probes from $`Z`$ is at most $`16Kp`$. By Markov's inequality the mass of ordinary rows with no distinguished element and $`|B|=L`$ is at most $`16Kp/L\le16/250`$. The mass on ordinary rows with $`a=\bot`$ and $`|B|<L`$ is at least

```math
7/10-1/250-16/250>1/2.
```

Now take any set $`U`$ of at most $`d^2`$ probes. Collect the indices of its $`y`$ probes and all the elements of the sets $`F`$ in its $`z_{j,F}`$ probes. Their union has size at most $`d^2(1+d^3)<N`$. Fix $`b`$ outside it. For every row in the preceding majority, add $`b`$ to $`B`$ and make $`b`$ the distinguished element. The resulting concept has the same trace on $`U`$ and a one at $`y_b`$. Thus $`e_{y_b}(U,\mu)>1/2`$. This holds even without requiring that $`M\subseteq U`$.

## The two remaining price ranges

### Small price

If $`\gamma\le4096/d`$, use the Hamming-ball argument of [Huang and Lu, Proposition 10.1](https://doi.org/10.5281/zenodo.25174014). Set $`n=\lfloor d^2/4096\rfloor`$ and use all subsets of $`[n]`$ of size at most $`d`$ as positive sets. The dimension is $`d`$. With all coordinates probed and the uniform law on the $`d`$-sets, the score is at least

```math
\log\binom nd-Dd/n-\gamma n
\ge d\log(n/d)-d-O(\log d).
```

For large $`d`$ this exceeds $`d\log 2`$, so a maximizing set has size $`m\ge d`$. Its entropy is at most $`d\log(em/d)`$ by the Sauer bound. Comparing shows that $`m\ge n\exp(-2-o(1))`$. Already $`M`$ has the required size.

### Large price

If $`\gamma\ge\log(d+2)/(2Ad)`$, use all singletons of a set of $`d^3`$ points, the zero concept and the separate marked family on $`d`$ new points as above. The dimension is again $`d`$.

Consider a nonempty probe set of size $`m`$. Let $`t`$ be the total probability of the singletons whose positive point is probed, and $`\nu`$ the mass on the marked family. Then $`p\ge t/m`$ and $`p\ge\nu`$. Writing $`h`$ for binary entropy, the trace entropy is at most

```math
h(t)+t\log m+h(\nu)+\nu d\log 2 .
```

This follows by describing the observed singleton, if any, and then the marked row, if any. Use $`3/4`$ of the error penalty against the first pair of terms and the rest against the second. The elementary identity $`\max_{u\in[0,1]}(h(u)+bu)=\log(1+e^b)`$ gives

```math
\Phi_\gamma(M,\mu)\le
\log(1+m e^{-3D/(4m)})+
\log(1+2^d e^{-D/4})-\gamma m .
```

Uniformly in $`m\ge1`$, the first term divided by $`m`$ is at most

```math
(1/3+o(1))\frac{\log d}{Ad}.
```

For $`m\le Ad/2`$ it is at most $`(d+2)^{-3/2}`$. For $`m\ge4Ad`$ use that $`\log(1+m)/m`$ decreases. In between, use $`\log(1+e^v)\le\log 2+\max(v,0)`$ with $`v=\log m-3D/(4m)`$. Putting $`u=m/(Ad)`$ gives the stated estimate since

```math
\max_{u>0}\left(\frac1u-\frac{3}{4u^2}\right)=\frac13.
```

The second logarithm is $`o(1/d)`$. Hence every nonempty probe set has strictly negative score for sufficiently large $`d`$. The empty probe set with the point mass on zero maximizes the score. Any set $`U`$ of at most $`d^2`$ probes misses a singleton's positive point. This makes its possible error there one.

These three ranges prove the theorem. All estimates for sufficiently large $`d`$ are uniform in the price within the indicated range. $`\square`$

## A bound independent of tie breaking

**Corollary.** For every large $`d`$ and every $`\gamma\ge0`$ there is an instance of VC dimension $`d`$ on which *every* maximizing pair requires $`\Omega(d^2/\log d)`$ probes for a robust strict majority computed with its law and a superset of its probes.

For $`\gamma\ge\log(d+2)/(2Ad)`$ the preceding large-price proof gives strict loss for any nonempty probe set. On the empty set a maximizing law must have zero error, so it is the point mass on zero. For every smaller price use the Hamming-ball example with $`n=\lfloor d^2/\log(d+2)\rfloor`$. The score of the same trial distribution is at least

```math
d\log(n/d)-d/(2A)-O((\log d)^2),
```

since $`\gamma n\le d/(2A)`$ and $`Dd/n=O((\log d)^2)`$. The same entropy upper bound forces $`m\ge n\exp(-1-1/(2A)-o(1))`$ for every maximizer. $`\square`$

The instances in the corollary may differ from the instances in the theorem at the same price.

## Scope

For the small price the positive points alone give a compression scheme of size $`d`$. In the other two examples the class has at most $`2^d`$ plus a polynomial in $`d`$ many concepts. An index of a consistent concept takes $`O(d)`$ side bits with no retained points. Even the particular zero sample in the middle range has a small robust certificate with a different law. The $`K`$ index probes for the first position together with the marker distinguish zero from every other row.

The example does not exclude a rule for choosing more favorable maximizers, reweighting after the probes change, or using a different objective. It shows why replacing the price in (3.1) and arguing from arbitrary global optimality with the law held fixed is insufficient for a subquadratic guarantee.
