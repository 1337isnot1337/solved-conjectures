# Infinitely oscillating partitions of the squarefree integers

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. Which part is a basis?

Let $`Q`$ be the set of positive squarefree integers. Write $`2S=\{s+t:s,t\in S\}`$, allowing $`s=t`$. A set $`S`$ is a **basis** if $`2S`$ contains every sufficiently large integer. Otherwise $`S`$ is a **nonbasis**. Only the summands have to be squarefree.

**Theorem 1.** There is a partition $`Q=A\sqcup B`$ such that for every finite $`F\subseteq A`$ and $`G\subseteq B`$,

```math
\begin{aligned}
(A\setminus F)\cup G \text{ is a basis}
  &\iff |F|\le |G|,
\\ (B\setminus G)\cup F \text{ is a basis}
  &\iff |G|<|F|.
\end{aligned}
```

Exactly one part is a basis after each exchange. A tie leaves the basis on the $`A`$ side. Moving just one element from $`A`$ to $`B`$ reverses their roles.

Erdős and Nathanson asked first for an infinitely oscillating basis in $`Q`$ and then for a partition of $`Q`$ into an infinitely oscillating basis and an infinitely oscillating nonbasis. See *Bases and nonbases of square-free integers*, §5, p. 207, <https://users.renyi.hu/~p_erdos/1979-02.pdf#page=11>. The first question specifies exchanges within $`Q`$. Theorem 1 answers both questions with this convention throughout. The inequalities follow the definitions on p. 172 of their *Partitions of the natural numbers into infinitely oscillating bases and nonbases*, <https://users.renyi.hu/~p_erdos/1976-32.pdf#page=2>. The question about orders greater than two is separate.

The partition question does not repeat the restriction on additions. We take the complement inside $`Q`$ also in the 1979 formulation by adjoining one element to the nonbasis. Fix any $`a\in A`$. From $`B\cup\{a\}`$ delete a finite subset $`S`$ and add a finite $`T\subseteq A\setminus\{a\}`$. Relative to $`B`$, the net gain is

```math
|T\cup(\{a\}\setminus S)|-|S\cap B|=1+|T|-|S|.
```

This is positive exactly when $`|S|\le |T|`$, even if $`a\in S`$. Thus every $`B\cup\{a\}`$ is itself an infinitely oscillating basis relative to $`Q`$. Both parts are infinite since $`A`$ and $`B\cup\{a\}`$ are bases.

**If arbitrary additions are allowed.** The general definition on p. 207 allows additions from all nonnegative integers. Under that reading even a maximal nonbasis contained in $`Q`$ is impossible, as Erdős and Nathanson proved in Theorem 3, p. 205, <https://users.renyi.hu/~p_erdos/1979-02.pdf#page=9>. Indeed, for any nonbasis $`S\subseteq Q`$, infinitely many integers missed by $`2S`$ share a residue modulo four. Choose $`b\in\{4,9,18,27\}`$ in that residue. All four choices lie outside $`Q`$. For each such missed $`n>2b`$, a new representation using $`b`$ would require $`n-b\in S`$, impossible since $`4\mid n-b`$. Even after adjoining $`b`$ the set is a nonbasis. This rules out unrestricted oscillation for the nonbasis. It also rules it out for the basis, since deleting one element of an unrestricted oscillating basis would give a nonbasis made into a basis by every single addition from its complement.

The single-basis assertion also follows by adapting Lemmas 3 and 6 of the 1979 squarefree paper, as detailed in the companion review. The construction below controls both parts of the same partition.

## 2. A criterion for a prescribed set of summands

Let $`X`$ be a set of positive integers and $`U`$ an infinite set of positive integers. A **basis for $`U`$** represents all but finitely many members of $`U`$ as sums of two elements. In the following count we omit the possible diagonal pair.

```math
r(n)=\#\{(x,y)\in X^2:x\lt y,\ x+y=n\},\qquad q=\tfrac34.
```

**Theorem 2.** Suppose $`\sum_{n\in U}q^{r(n)}<\infty`$. Then the following conditions are equivalent.

1. For every finite $`H\subseteq X`$, arbitrarily large $`w\in U`$ satisfy $`w-H\subseteq X`$, where $`w-H=\{w-h:h\in H\}`$.
2. Some $`A\subseteq X`$ satisfies the first equivalence of Theorem 1 for bases for $`U`$, for all finite $`F\subseteq A`$ and $`G\subseteq X\setminus A`$.
3. Some partition $`X=A\sqcup B`$ satisfies both equivalences of Theorem 1 for bases for $`U`$.

The reflection condition in (1) occurs in Erdős and Nathanson's *Systems of distinct representatives and minimal bases in additive number theory*, Theorems 9–11, <https://users.renyi.hu/~p_erdos/1979-25.pdf#page=15> and <https://users.renyi.hu/~p_erdos/1979-25.pdf#page=16>. Their unordered count $`r^*(n)`$ includes a possible midpoint, so $`0\le r^*(n)-r(n)\le1`$ and $`q^{r(n)}\le (4/3)q^{r^*(n)}`$. Their Theorem 9 constructs a nonbasis maximal relative to $`X`$ under a logarithmic representation bound and (1). Indeed, writing $`U=\{u_1<u_2<\cdots\}`$, the bound $`r(u_j)\ge c\log j`$ for all large $`j`$ with $`c>1/\log(4/3)`$ implies the summability here by comparison with $`j^{-c\log(4/3)}`$.

### Necessity of reflection

Condition (3) gives (2). Assume (2). We have $`r(n)\to\infty`$ along $`U`$. For fixed $`n`$, the pairs counted by $`r(n)`$ are disjoint, since each endpoint determines the other. Deleting any fixed finite set from $`X`$ therefore leaves a basis for $`U`$. The set $`A`$ is infinite since it is a basis for $`U`$. Its complement in $`X`$ is infinite too, since deleting one point from $`A`$ destroys the basis property.

For finite $`H\subseteq X`$, choose a nonempty finite $`F\subseteq A`$ containing $`H\cap A`$, then choose $`G\subseteq X\setminus(A\cup H)`$ with $`|G|=|F|-1`$. Put $`Y=(A\setminus F)\cup G`$. Infinitely many $`w\in U`$ lie outside $`2Y`$. Yet $`Y\cup\{h\}`$ is a basis for $`U`$ for each $`h\in H`$, since adjoining $`h`$ either restores a deletion or adds a new point and gives a tie. For every sufficiently large such missed $`w`$, all these enlarged sets represent $`w`$ simultaneously, by finiteness of $`H`$. For each $`h`$ the representation must use $`h`$, and once $`w>2\max(H\cup\{0\})`$ the other summand belongs to $`Y`$. Hence $`w-H\subseteq Y\subseteq X`$, proving (1).

## 3. Choosing the sums that decide the exchanges

We prove (1) implies (3). As in the construction of Erdős and Nathanson for the natural numbers, certain sums will test prescribed finite exchanges, each infinitely often. See pp. 180–182, <https://users.renyi.hu/~p_erdos/1976-32.pdf#page=10> and <https://users.renyi.hu/~p_erdos/1976-32.pdf#page=11>. We choose all these sums and the points needed to control them before coloring any point. This lets us estimate the chance of missing any other sum without conditioning on the exchanges tested.

Use colors $`A,B`$ and write $`d_A=1`$, $`d_B=0`$. Write $`C`$ for either color and $`D`$ for the other. A test for $`C`$ specifies a finite $`R\subseteq C`$ and $`T\subseteq D`$ with

```math
|R|-|T|=d_C.
```

The test sum will disappear from the double sumset of $`C`$ on deleting $`R`$ and adding $`T`$. We must also keep this sum available for exchanges with a smaller deficit of additions.

Set $`w_0=L_0=0`$. At stage $`i\ge1`$ put

```math
H_i=X\cap[1,w_{i-1}],\qquad L_i=L_{i-1}+|H_i|+2i+1.
```

Call $`H_i`$ the old points. Choose an integer $`b_i>w_{i-1}`$ so large that

```math
\sum_{\substack{n\in U\\n\ge b_i}}q^{r(n)}
\le 2^{-i}q^{L_i}.
```

Now choose $`w_i\in U`$ with $`w_i>2b_i`$, $`w_i-H_i\subseteq X`$ and $`r(w_i)\ge b_i+i`$. This is possible by (1) and divergence of $`r(n)`$ to infinity along $`U`$. At most $`b_i-1`$ of its distinct two-point representations have smaller endpoint below $`b_i`$. Select $`i`$ of the remaining pairs, say those with the least smaller endpoints.

Among the new points $`X\cap(w_{i-1},w_i]`$ reserve

- every point of $`w_i-H_i`$,
- both endpoints of each selected pair,
- the midpoint $`w_i/2`$ if it belongs to $`X`$.

All these points are at least $`b_i`$. A reflected point has its unique partner among the old points, whereas a selected pair has two new endpoints. The midpoint pairs only with itself. Thus the groups are disjoint.

Let $`E`$ be the union of the reserved sets over all stages, and $`e(n)=|E\cap[1,n]|`$. For $`b_i\le n<b_{i+1}`$ we have $`e(n)\le L_i`$, since later reservations start at or above $`b_{i+1}`$. Therefore

```math
\sum_{\substack{n\in U\\ b_i\le n\lt b_{i+1}}}q^{r(n)-e(n)}
\le q^{-L_i}\sum_{\substack{n\in U\\n\ge b_i}}q^{r(n)}
\le 2^{-i}.
```

Summing and including the finite initial segment gives $`\sum_{n\in U}q^{r(n)-e(n)}<\infty`$.

## 4. Coloring the points

Within each new interval group the unreserved points into pairs of distinct points summing to $`w_i`$ wherever possible, and leave all others as singletons. These groups across all stages are fixed in advance. For each pair independently use one fair coin to choose which point gets color $`A`$, giving its partner color $`B`$. Use a separate independent fair coin for each singleton.

List all triples $`(C,R,T)`$ with $`R,T`$ disjoint finite subsets of $`X`$ and $`|R|-|T|=d_C`$. Arrange for every triple to occur infinitely often, for instance by concatenating successively longer initial segments of an enumeration. At stage $`i`$ use the $`i`$th triple if $`R,T`$ are old and already have colors $`C,D`$ respectively. Otherwise use $`(B,\varnothing,\varnothing)`$. Every test valid in the final coloring is used infinitely often, since eventually all its points are old and their colors never change.

For the chosen test $`(C,R,T)`$, color the reserved points by the following rule.

- For $`x\in H_i`$, give $`w_i-x`$ color $`C`$ exactly when $`x\in R`$ or $`x\in D\setminus T`$. Give it color $`D`$ otherwise.
- Give all selected pair endpoints and the reserved midpoint, if any, color $`D`$.

This colors all of $`X`$ since $`w_i\to\infty`$. Only the reserved colors depend on the tests.

### All other sums

Fix a finite $`K\subseteq X`$ and a desired color. For $`n\in U\setminus\{w_1,w_2,\ldots\}`$, keep the distinct two-point representations of $`n`$ avoiding $`E\cup K`$. They form a matching with

```math
m\ge r(n)-e(n)-|K|
```

edges. No edge is one of the pairs colored by a single coin, since every such pair sums to a test sum.

We claim that the probability of no edge with both endpoints of the desired color is at most $`q^m`$. Replace the common coin of each random pair meeting the matching, one pair at a time, by two independent fair coins. To compare probabilities in a single replacement, fix the coins of all other groups. If an edge disjoint from this pair already has the desired color at both ends, failure is impossible in either model. Otherwise failure requires avoiding the desired color at precisely those points of the pair whose matching neighbors have the desired color. The neighbors lie outside the pair. For zero, one or two such constraints, the conditional failure probabilities under opposite colors are respectively $`1,1/2,0`$. With independent colors they are $`1,1/2,1/4`$. Each replacement can only increase the failure probability. After all replacements disjoint edges use independent coins, giving $`(3/4)^m`$ as claimed.

This estimate is a case of Erdős and Nathanson's Lemma 1 on systems of distinct representatives, p. 92, <https://www.theoryofnumbers.com/melnathanson/pdfs/nath1979-38.pdf#page=4>. Give each singleton a distinct dummy partner of opposite color. Failure means that the representatives of the undesired color, one per pair meeting the matching, meet every matching edge.

The bound $`q^m\le q^{-|K|}q^{r(n)-e(n)}`$ is summable over these $`n`$. By the first Borel–Cantelli lemma, almost surely only finitely many of them fail. Intersect these events of probability one over both colors and all finite $`K\subseteq X`$, a countable family. Fix a coloring in the intersection. Away from the test sums, each color now represents every sufficiently large target even after any fixed finite deletion.

### The test sums

Consider an arbitrary finite deletion $`P\subseteq C`$ and addition $`J\subseteq D`$. Take $`i`$ large enough that $`P\cup J\subseteq H_i`$. When the test targets $`D`$, all $`i`$ selected pairs have color $`C`$ and survive the exchange.

When the test is $`(C,R,T)`$, two old points cannot sum to $`w_i`$ since $`w_i>2w_{i-1}`$. Later points exceed $`w_i`$. Among new points each distinct pair of sum $`w_i`$ is either split or entirely of color $`D`$, and the possible midpoint has color $`D`$. Thus every representation after the exchange has exactly one old point. By the rule for reflected points, the possible old points are precisely

```math
(R\setminus P)\ \sqcup\ (J\setminus T).
```

If $`|P|-|J|<d_C`$, this set cannot be empty. Indeed, $`R\subseteq P`$ and $`J\subseteq T`$ would imply $`|P|-|J|\ge |R|-|T|=d_C`$. Hence all sufficiently late test sums are represented. Taking $`K=P`$ in the preceding argument handles all sufficiently large remaining targets.

If $`|P|-|J|\ge d_C`$, choose $`R\subseteq P`$ with $`|R|=|J|+d_C`$ and put $`T=J`$. This test occurs infinitely often. Every sufficiently late occurrence gives a distinct missed target. Thus the exchanged set is a basis for $`U`$ exactly when $`|P|-|J|<d_C`$. For $`C=A`$ substitute $`(P,J)=(F,G)`$, and for $`C=B`$ substitute $`(P,J)=(G,F)`$. This proves (3) and completes Theorem 2.

## 5. The squarefree case

Take $`X=Q`$ and $`U`$ the positive integers. The two arithmetic inputs are in the proof of Lemma 2 and the statement of Lemma 3 of *Bases and nonbases of square-free integers*, pp. 199–200, <https://users.renyi.hu/~p_erdos/1979-02.pdf#page=3> and <https://users.renyi.hu/~p_erdos/1979-02.pdf#page=4>. Here are direct bounds sufficient for Theorem 2.

**Many representations.** For any $`X`$, write $`S=X\cap[1,n-1]`$ and $`s=|S|`$. The intersection $`S\cap(n-S)`$ has at least $`2s-(n-1)`$ points. Removing at most one fixed point and dividing by two gives $`r(n)\ge s-n/2`$. Among the first $`N`$ positive integers at most $`N\sum_{p\ {\rm prime}}p^{-2}`$ are divisible by a prime square. Since each prime at least five has the form $`2k+1`$ with $`k\ge2`$,

```math
\sum_{p\ {\rm prime}}\frac1{p^2}
\le \frac14+\frac19+\sum_{k\ge2}\frac1{4k(k+1)}
=\frac{35}{72}.
```

For $`X=Q`$ this gives $`s\ge37(n-1)/72`$ and $`r(n)\ge(n-37)/72`$, so the series converges.

**Simultaneous reflections.** Let $`H\subseteq Q`$ be finite and nonempty. Choose $`P`$ so large that $`|H|\sum_{m>P}m^{-2}<1/2`$ and fix $`M=\prod_{p\le P,\ p\ {\rm prime}}p^2`$. Try $`w=Mt`$ for $`1\le t\le L`$, discarding the bounded number with $`w\le\max H`$. For $`h\in H`$ no prime $`p\le P`$ has $`p^2\mid w-h`$, since this would give $`p^2\mid h`$. For $`p>P`$ each $`h`$ excludes at most $`L/p^2+1`$ choices of $`t`$, as $`M`$ is invertible modulo $`p^2`$. Only $`p\le\sqrt{ML}`$ matter. These larger primes together exclude at most $`L/2+|H|\sqrt{ML}`$ choices. The number left tends to infinity with $`L`$ for fixed $`M,H`$. Empty $`H`$ imposes no condition. Hence (1) holds and Theorem 2 proves Theorem 1.

More generally, any $`X`$ of lower asymptotic density greater than $`1/2`$ has a positive linear lower bound on $`r(n)`$ for all large $`n`$ by the same intersection argument. Reflection is still necessary. Take $`X`$ to consist of the positive integers in residues $`0,1,2,4`$ modulo seven. For $`H=\{7,1,2,4\}`$, the point $`7`$ forces $`w`$ into one of these four residues. In the respective cases, subtracting $`1,2,4,1`$ gives a residue outside the set. Thus this $`X`$ has density $`4/7`$ and admits no such basis.
