# Missing and attainable part sizes in complements of trees

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. Counting the exceptions

Let $`T`$ be a tree or forest of order $`n`$. At budget $`h`$, where $`0\le h\le n`$, partition its vertices into $`(A,B,D)`$ with $`|D|=h`$ and no edge between $`A`$ and $`B`$. Write $`F_h(T)`$ for the set of possible values of $`|A|`$. A size $`s`$ is **missing** if it belongs to $`[0,n-h]\setminus F_h(T)`$. All intervals of sizes are integer intervals. A **gap** of width $`w`$ is any interval $`[a,b]`$ of missing sizes with $`b-a+1=w`$. It need not be maximal. The endpoints $`0,n-h`$ are attainable and reflection about $`(n-h)/2`$ preserves both sets of sizes.

For $`0<s<n-h`$, membership in $`F_h(T)`$ means that the complement contains a complete bipartite graph with parts of sizes $`s,n-h-s`$. The two parts may depend on both the tree and the requested size. Erdős, Faudree, Rousseau and Schelp ask for the largest total $`f(n)`$ for which every positive split occurs in the complement of every tree of order $`n`$. Here we count the failures **within one tree** and then maximize that count. In particular a bound for each tree does not give the same bound for the union of the exceptional sets over different trees.

Let $`H_h(m)`$ be the maximum number of missing sizes in a forest of order **at most** $`m`$ and at least $`h`$, with value zero if no order is feasible. Joining components by edges preserves all exclusions, so trees give the same maximum.

**Theorem A (missing sizes).** Fix an integer $`r\ge0`$, put $`\lambda=3^r`$, and fix $`0<\varepsilon<4\lambda`$. As $`h\to\infty`$, uniformly for real $`0\le u\le(4\lambda-\varepsilon)h`$,

```math
H_h\!\left(\left\lfloor(2\lambda h+u)3^h\right\rfloor\right)
  = O_{r,\varepsilon}\!\left(h^r(1+u)\right).
\tag{1}
```

The matching lower bound holds throughout this range for $`r\ge1`$, and for $`u\ge4`$ when $`r=0`$. Thus for fixed $`2\cdot3^r<K<2\cdot3^{r+1}`$ the maximum up to order $`\lfloor Kh3^h\rfloor`$ is $`\Theta_K(h^{r+1})`$. At $`K=2\cdot3^r`$ with $`r\ge1`$ it is $`\Theta_r(h^r)`$. At $`K=2`$ this theorem supplies only an upper bound. The upper estimates hold at each admissible order. The examples for the lower estimates may use smaller orders than the cap.

For $`K=2`$ the exact value is $`H_h(2h3^h)=1`$ for all sufficiently large $`h`$. More generally, for such $`h`$ and integer caps $`2h3^h\le m\le(4(2h+1)/3-C')3^h`$ with an absolute $`C'>0`$, Corollary E of *The least tree order with a gap in the split sizes* gives

```math
 H_h(m)=\left\lfloor\frac{m+1/2}{3^h}-2h+\frac76\right\rfloor .
```

The maximum is taken over individual forests of order at most $`m`$. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-faudree-rousseau-schelp-tree-splits/EXACT.md>.

**Theorem B (covering).** Fix an integer $`r\ge0`$ and $`0<K<2\cdot3^{r+1}`$. As $`h\to\infty`$, in every tree or forest of order $`h\le n\le Kh3^h`$ the missing sizes can be covered by $`O_{r,K}(h^r)`$ intervals of $`h`$ consecutive integers. For $`2\cdot3^r<K<2\cdot3^{r+1}`$ some tree under the cap requires $`\Omega_{r,K}(h^r)`$ such intervals.

For example, between the coefficients $`2`$ and $`6`$ the maximum count grows linearly in $`h`$ and a bounded number of intervals suffice. Between $`6`$ and $`18`$ the count grows quadratically and the worst covering number grows linearly.

**Theorem C (attainable sizes and diameter).** Suppose a tree has a gap of width $`w\ge1`$ at budget $`h`$ and $`|n/3^h-B_0|\le C`$, where $`B_0=2h+w`$ and $`C`$ is fixed. For every fixed integer $`i\ge1`$, uniformly in $`w`$ as $`h\to\infty`$,

```math
\begin{aligned}
 h^i &\ll_{i,C} |F_i(T)| \ll_{i,C}(h+w)^i,
 \\ h &\ll_C \mathop{\mathrm{diam}}(T) \ll_C(h+w).
\end{aligned}
\tag{2}
```

Here $`X\ll Y`$ and $`Y\gg X`$ mean $`X=O(Y)`$, with permitted dependencies in subscripts. The maximum degree is $`O_C(h+w)`$ and there are $`\Omega_C(3^h)`$ leaves. At $`w=1`$ each such tree has $`\Theta_{i,C}(h^i)`$ attainable sizes at budget $`i`$ and diameter $`\Theta_C(h)=\Theta_C(\log n)`$.

To prove (1) we count translates of a common set of forbidden sizes. In a hypothetical sequence violating the bound, most translates would pass to each of three branches at a centroid. For the exceptions we can enter a branch **without spending a deletion**. At the next split this saves a factor of three in normalized order and lets us decrease $`r`$ by one. The dependence on $`u`$ will also give the upper bound in (2).

## 2. The input from the companion proof

Our two inputs from *Complete bipartite graphs in complements of trees* are Proposition 7 for the packing argument and Theorem 2 for the geometry in Section 10. The companion proof is at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-faudree-rousseau-schelp-tree-splits/PROOF.md>. We state each input where it is used.

An **expression** $`S`$ is an integer translate of a constrained sum of an ordered list of $`q`$ finite sets of integers. Each factor $`E_j`$ contains a designated pair of consecutive integers. Let its span be $`\max E_j-\min E_j`$. A short factor has span at most 11 and is unrestricted. In each prefix of length $`l`$ of the subsequence of long factors, at most $`\lfloor l/2\rfloor`$ chosen values may lie outside the designated pairs. Include all sums allowed by these rules. Put

```math
 G=1+\sum_{j=1}^q\min(6,\mathop{\mathrm{span}} E_j),
 \qquad W=\frac{n-6}{3^i}
```

at budget $`i`$. The empty list gives a singleton of score one. Using $`w-1`$ unit pairs gives an interval of score $`w`$. Translation or reflection preserves the score. Appending a factor of span $`v`$ gains $`\min(6,v)`$ and gives a subset of the ordinary sum with that factor, since the old prefix restrictions persist.

**Paired estimate.** If all members of $`S`$ and $`S+d`$, $`d\ge0`$, are missing in the same tree at budget $`i`$, then for an absolute constant $`C_*`$,

```math
 W \ge G+2i+\min\{d,(G+2i)/3\}-C_* .
\tag{3}
```

The copies may overlap or coincide. We use (3) for unrestricted exclusions of entire expressions, including expressions with long factors. The special case for two intervals alone would not supply this input. Coincident copies give the single-expression estimate. In particular, for all sufficiently large $`i`$, a gap of width $`w`$ requires order $`\gg (w+i+1)3^i`$. This follows for forests as well by joining their components.

### Marked exclusions

The following conditions record what happens when a cut moves across an edge. We write $`S+P=\{s+p:s\in S,\ p\in P\}`$. Each listed demand must be strictly inside $`[0,n-i]`$, even when its exclusion is conditional. The three kinds are denoted by $`U,M,E`$.

* In $`U`$ all members of $`S`$ are missing. Set $`\beta=0`$.
* In $`M`$ fix a vertex $`z`$ and an integer $`R\ge0`$. Put $`P=\{0,R\}`$, $`L=\{-1,0,R\}`$, $`J=\{0,R,R+1\}`$. Exclude $`S+P`$ unconditionally, $`S+L`$ when $`z\in A\cup D`$, and $`S+J`$ when $`z\in B\cup D`$. Set $`\beta=2`$.
* In $`E`$ use the same rule with an integer $`2\le \ell\le0.15n`$, adjoining $`-\ell`$ to $`L`$ and $`R+\ell`$ to $`J`$. Set $`\beta=3`$.

For both marked kinds require that **at budget one** there is no split with $`z\notin A`$ and $`0.735n\le |A|\le0.93n`$. We call this the attachment condition. Write $`\tau=G+2i+\beta`$. In estimates with a bounded additive error (3) applies with $`\tau`$ in place of $`G+2i`$, simply by using the unconditional copy $`S`$ and absorbing the bonus.

**Packing lemma.** A family consists of translates $`S+t`$ with the same factors, designated pairs, restrictions, kind, mark and parameters whenever present. Suppose each translate satisfies all the corresponding exclusions in one tree at a common budget $`i`$, and the $`m`$ distinct integer offsets $`t`$ have pairwise distance at least $`d`$, an integer $`d\ge1`$. Write $`x_+=\max(x,0)`$. For every fixed integer $`r\ge0`$, with $`\lambda=3^r`$ and $`0<\Lambda<3\lambda`$,

```math
 W\le\Lambda\tau
 \quad\Longrightarrow\quad
 m\le C_{r,\Lambda}\tau^r
 \left(1+\frac{(W-\lambda\tau)_+}{d}\right).
\tag{4}
```

All constants are independent of the spacing. In particular $`d=1`$ counts unrestricted distinct translates. A common restriction of the factors, a common translation, or reflection of the whole family preserves the offset count and their distances. Intersections between the sets being counted cause no loss.

## 3. Transferring a common set of exclusions

### Branch tests

At budget $`i\ge1`$ delete a vertex $`v`$. A union of components of $`T-v`$ of order $`u`$ gives every size in

```math
 [\,\max(0,u-i+1),\ \min(u,n-i)\,]
```

by distributing the other $`i-1`$ deletions between that union and its complement. For a gap $`[a,b]`$ every union therefore **loses** ($`u<a`$) or **wins** ($`u\ge b+i`$). For a single missing size $`s`$ this is the test with $`a=b=s`$. The same rule applies in a rooted tree if a size is excluded only with the root outside $`A`$, provided we test unions of child subtrees and put the exterior in $`B`$.

A branch $`H`$ is pivotal if some losing union of other branches of order $`x`$ wins upon adding $`H`$. We call that union a predecessor. Then $`H`$ has the ordinary gap $`[a-x,b-x]`$ at budget $`i-1`$. Indeed, delete $`v`$, put the predecessor in $`A`$ and the rest of the exterior in $`B`$. The inequalities $`a-x>0`$ and $`b-x\le |H|-i`$ ensure strict interiority. The same move transfers any list of demands for which the two decisions agree. For ordinary exclusions, replacing $`u`$ by $`n-1-u`$ interchanges the decisions upon reflecting demands by $`s\mapsto n-i-s`$.

Use the prescribed root, or choose an arbitrary root for an ordinary exclusion. At a deepest vertex with descendant subtree of order at least $`b+i`$ every child loses alone. All children together have order at least $`b+i-1\ge a`$ and hence win. A minimal winning collection gives at least two disjoint pivotal children. Each has order less than $`a`$ and inherits the gap. Thus by (3) for $`i-1`$, as $`i\to\infty`$,

```math
 a\gg (w+i+1)3^{i-1}.
\tag{5}
```

This also proves (5) with the root required outside $`A`$ whenever $`b+i\le n`$. In an ordinary gap we may bound the other end $`n-i-b`$ by reflection.

For an ordinary gap, orient by reflection so $`a+b\le n-i`$. If an edge has at least $`b+i`$ vertices on each side, the deepest-vertex argument on both sides rooted at the cut edge gives four disjoint pivots. Otherwise point each vertex toward any branch of order at least $`b+i`$ if one exists. There is no mutual pair of arrows, so there is a sink. Every single branch there loses, while all but any one have total order at least $`n-a\ge b+i`$. Nonpivotal branches can be toggled freely. At least three branches are pivotal. If exactly three are pivotal, a union wins precisely when it contains at least two of them. Call this **majority**. The sink is the unique centroid, since every branch has order strictly less than $`n/2`$. The three pivotal branches are the three largest, since a nonpivotal branch at least as large as a pivotal one could replace it in a winning pair. Majority persists upon reflection by the complement rule. Consequently all demands giving majority in a tree use the same vertex and triple. Every other demand gives four disjoint pivots.

### Agreement across many offsets

We will use this observation with $`i\to\infty`$, a scale $`N\asymp q+i+1`$, and an ambient order $`n=O(N3^i)`$. Ordinary or downward tests are allowed, as appropriate. First restrict up to the first twelve short factors to their pairs. If there are fewer than twelve, their sum is now an interval. Otherwise twelve pairs already give an interval of length thirteen, and adding each remaining short factor fills the full combined span since its span is at most eleven. Represent the resulting short sum by a translate of unit pairs, one per step. The number of steps is between the number of original short factors and eleven times that number. This **projection** retains score at least $`G-O(1)`$ and at most $`O(N)`$. An original choice moves by at most $`132`$ to a projected one with the same long coordinates. For $`i>132`$ no branch test distinguishes them, by the losing and winning inequalities.

Each projected tuple lies in a forbidden interval of width at least $`1+q/2`$ obtained by varying just the choices in their designated pairs. If a union of order $`u`$ distinguishes two projected demands $`s<s'`$, it wins for the whole such interval $`[a,b]`$ through $`s`$, and $`u<s'`$. The interval is then forbidden in the union itself at cost $`i-1`$, by deleting the tested vertex and keeping the other branches in $`B`$. Join components if necessary. The reflected bound (5) gives

```math
 s'-s > u-b \gg N3^i.
\tag{6}
```

The fixed powers of three lost in the two deletions are absorbed in the constant. This argument works even when the two tuples belong to different offsets.

Divide the offsets into bins of length $`cN3^i`$ for sufficiently small fixed $`c>0`$. Their range is at most $`n`$, so there are boundedly many bins. In each bin all corresponding projected tuples give identical decisions at every vertex. We need agreement also within a portion of the expression. Declare long positions of span at least $`cN3^i`$ exceptional. There are boundedly many, since every second one in order, starting at the second, can use its entire factor simultaneously with the others set to designated choices. The sum of those spans is at most $`n`$.

Fix the exceptional values of a chosen projected tuple. Any two permitted choices agreeing there can be connected by changing one free coordinate at a time, first returning the free choices to their pairs, then reversing such a path. By (6) their decisions all agree. The resulting group contains a common subexpression of score at least $`G-O(1)`$. In detail, if there are $`b_0`$ fixed long positions, fix also the first $`2b_0`$ long positions, or all if fewer, using designated choices at the additionally fixed positions. Earlier prefixes remain legal by the original tuple. In later prefixes the initial $`2b_0`$ positions provide the allowance for all prescribed exceptions, so the usual prefix rule on the remaining free positions suffices. Absorb the fixed choices into the translation.

Thus one failing projected tuple can supply a common set of decisions and a high-score subexpression **for every offset in its bin**. We never sum over all possible values of an exceptional position. This matters because factor cardinalities are unbounded.

## 4. What a counterexample to (4) would force

Induct on $`r`$, including $`r=0`$ in the argument below. Suppose (4) fails for a fixed cutoff $`\Lambda<3\lambda`$. Take sequences with $`W/\tau\le\Lambda`$ on which the quotient of $`m`$ by the right side of (4) without its constant tends to infinity. Bounded $`\tau`$ would bound $`i,n,m`$, so $`\tau\to\infty`$. Choose the smallest possible limit $`\alpha`$ of $`W/\tau`$ along such sequences. This is possible by (3), compactness and diagonal choice, taking the quotient arbitrarily large as the limit approaches its infimum. Write $`N,m_0,W_0`$ for the initial $`\tau,m,W`$ on this sequence. The spacing $`d`$ may vary along the sequence but will remain unchanged in each descent.

By (3), $`\alpha\ge1`$. For $`r\ge1`$, a limit below $`\lambda`$ would allow induction at $`r-1`$ with a cutoff strictly between that limit and $`\lambda`$. It gives $`m_0=O(N^{r-1}(1+N/d))=O(N^r)`$, impossible. For $`r=0`$, a limit of one is impossible too. Apply (3) to the extreme translates, at distance at least $`(m_0-1)d`$. The minimum cannot saturate since $`W_0-N=o(N)`$, so $`(m_0-1)d\le(W_0-N)_++O(1)`$. This contradicts the diverging quotient.

It follows that exactly the following cases need consideration.

* If $`\alpha>\lambda`$, then $`m_0/[N^r(1+N/d)]\to\infty`$.
* If $`\alpha=\lambda`$, then $`r\ge1`$ and $`m_0/[N^r(1+(W_0-\lambda N)_+/d)]\to\infty`$. In particular $`m_0/N^r\to\infty`$.

For **any** sequence of instances with $`\tau'\asymp N`$ retaining a fixed positive fraction of $`m_0`$ offsets at spacing at least $`d`$, we have

```math
 W'\ge\alpha\tau'-o(N).
\tag{7}
```

Indeed, in the first case a shortfall of order $`N`$ on a subsequence gives a smaller limiting ratio, still below the cutoff and still with diverging quotient. In the second case induction below $`\lambda`$ would bound the retained number by $`O(N^r)`$. Both arguments allow a common restriction or reflection. In both cases $`m_0\to\infty`$ and $`m_0d/N\to\infty`$. Thus whenever also $`W'=O(N)`$, the budget must tend to infinity, since $`(m'-1)d\le n'=6+3^{i'}W'`$.

### Fixed depth

Consider any sequence of states with at least half the original offsets, $`\tau\asymp N`$ and $`W\le\alpha\tau+o(N)`$. By (7), $`W=\alpha\tau+o(N)`$. In particular $`n\asymp N3^i`$ and $`q+i+1\asymp N`$. For a marked kind track both unconditional sets $`S+t`$ and $`S+R+t`$.

Apply Section 3 to each unconditional family. If a projected tuple fails majority in one bin, the whole bin has a common subexpression giving the same four disjoint pivots, after a common reflection if necessary. Choose a pivot of order at most $`n/4`$. The ordinary expression there at budget $`i-1`$ has $`\tau'\ge\tau-O(1)`$, $`\tau'=O(N)`$, and $`W'\le3W/4+O(1)`$. By (7) this bin cannot contain a fixed positive fraction of the original offsets. The union of such bins costs $`o(m_0)`$. All remaining original choices give majority by agreement with their projections.

Transfer the **full** surviving unconditional expressions to each of the three large branches, subtracting one fixed other large branch as predecessor in each case. The child has parameter $`\tau-2-\beta`$ as an ordinary expression. By (7) each child's normalized order is at least $`W-o(N)`$. Their sum is at most $`3W`$, since the three orders sum to at most $`n-1`$ and normalization subtracts six in each branch. Thus each normalized order is $`W+o(N)`$. In vertex counts, each large branch has order $`(1/3+o(1))n`$ and the others together have order $`o(n)`$.

Repeat at any fixed depth, using (7) for positive fractions and intersecting the finitely many surviving lists. The losses are still $`o(m_0)`$. The centroids and triples are actual features of the tree, independent of the demands tested. After $`j`$ levels, subtracting one sibling per step and bounding the residual between zero and the last branch order places every surviving original demand $`s`$ within

```math
 \left|\frac{s}{n}-\frac12\right|
 \le\frac{1}{2\cdot3^j}+o(1).
\tag{8}
```

Indeed the subtracted fraction is $`\sum_{k=1}^j3^{-k}+o(1)`$. Letting $`j`$ tend to infinity sufficiently slowly by diagonal choice gives a subfamily losing only $`o(m_0)`$ in which every unconditional demand is $`n/2+o(n)`$, uniformly. In a marked state this implies $`R=o(n)`$.

### The attachment condition in every large branch

Write $`v`$ for the centroid. Suppose the neighbor of $`v`$ in one large branch $`H`$ fails the attachment condition there. In $`H`$ take the offending split at cost one with fraction $`p\in[0.735,0.93]`$ in $`A`$. Delete the centroid of a second large branch $`Y`$ and put two of its large branches avoiding the attachment to $`v`$ in $`A`$. Put the rest in $`B`$, including $`v`$ and the third large branch $`Z`$. The provisional size $`s_0`$ satisfies

```math
 \frac{s_0}{n}=\frac{p+2/3}{3}+o(1),
 \qquad \left|\frac{s_0}{n}-\frac12\right|<0.034
```

for large indices, with a fixed positive margin. Pass to a subsequence with a limiting fraction. There remain $`k=i-2`$ deletions.

If the limit is below half, every centered demand $`s`$ gives a forbidden size $`s-s_0`$ in $`Z`$ at cost $`k`$ with the attachment outside $`A`$. If it is above half, take one of the two separated components of $`Y`$ currently in $`A`$, of order $`(1/9+o(1))n`$. The number to put in $`B`$ there after the deletions would be $`s_0-k-s`$. This size is ordinarily forbidden, by exchanging the names of the two sides. In either case all residuals are strictly interior and at most $`0.034n`$.

Use a bin containing a fixed positive fraction of the centered offsets and take the common projected subexpression of Section 3 for downward tests. A deepest pivot for one residual is a pivot for this whole group. Its order is less than the residual. But it carries an ordinary expression at budget $`i-3`$ with $`\tau'\ge\tau-O(1)`$ and $`\tau'=O(N)`$, hence by (7) has order at least $`n/27-o(n)`$. This contradicts $`0.034<1/27`$.

If the limit equals half, use one centered interval of $`q+1`$ demands obtained using all designated pairs. Arbitrary trimming of the provisional split attains every size in $`[s_0-k,s_0]`$, since both sides have order comparable with $`n`$. The forbidden interval lies wholly on one side of this band. The corresponding construction just given produces a rooted or ordinary forbidden interval of width $`q+1`$ starting at $`o(n)`$. By (5) its start is $`\gg n`$, again impossible.

These arguments apply along every sequence of states satisfying the hypotheses at the start of this section. In particular, if the estimates failed to be uniform for later choices of such states, selecting a failing sequence would give the same contradictions.

## 5. Moving the deletion and the mark

At a state of Section 4, retain only offsets for which every unconditional demand gives majority at the centroid $`v`$ and is within $`0.001n`$ of $`n/2`$. Section 6 bounds this local loss. Here we construct a single common transfer for all retained offsets. Suppress the offset in the notation. We use $`H,X,Y`$ for the three large branches and also for their orders in formulas. Let $`s_*`$ be the total order of all other branches. Enter $`H`$ at budget $`i-1`$ and use its neighbor of $`v`$ as the new mark whenever one is required.

Each move below uses one exterior deletion. Its meaning is that a realization of a proposed demand in $`H`$ would extend to a realization of a forbidden demand in the old tree. When the exterior puts $`v`$ in $`A`$ or $`B`$, the new mark must be outside $`B`$ or outside $`A`$, respectively. If a factor has gain $`g`$ and the new bonus is $`\beta'`$, then

```math
 \tau'-\tau=g+\beta'-2-\beta.
\tag{9}
```

### Basic move

For any choice of $`H`$, the unconditional set $`S`$ gives kind $`M`$ in $`H`$ with base $`S-X-s_*`$ and $`R'=s_*`$. Delete $`v`$, put $`X`$ in $`A`$, $`Y`$ in $`B`$, and put the small branches all on either side. This gives both unconditional shifts. For the further shift $`-1`$, put $`v`$ and the small branches in $`A`$, delete the attachment of $`Y`$ and put the rest of $`Y`$ in $`B`$, keeping $`X`$ in $`A`$. For $`R'+1`$, put $`v`$ and the small branches in $`B`$, delete the attachment of $`X`$ and put the rest of $`X`$ in $`A`$, keeping $`Y`$ in $`B`$. The attachment condition follows from Section 4. This move has $`\tau'-\tau=-\beta`$.

### Moves with nondecreasing score

In kind $`U`$ use the basic move on a smallest branch. For a marked kind we give the remaining choices. In each case a specified factor is appended to the old expression with any displayed change of origin. It suffices to verify every member of the ordinary sum with that factor. The prefix rule can only restrict the sum further.

**The old mark is $`v`$.** Take a smallest $`H`$. Deleting $`v`$ allows all shifts in $`L\cup J`$. With $`v`$ on $`A`$ or $`B`$ we may use $`L`$ or $`J`$, respectively.

* For $`M`$, append $`\{-1,0,R\}`$ if $`R>0`$, and $`\{-1,0,1\}`$ otherwise, to $`S-X-s_*`$. Use $`M`$ with $`R'=s_*`$. The basic move works for each factor value except possibly $`1`$ on the lower side when $`R=0`$, and $`-1`$ on the upper side. The needed shifts there are $`1-1=0`$ and $`-1+1=0`$ relative to the respective unconditional copies. Both already follow by deleting $`v`$. The gain is at least two.
* For $`E`$ with $`R+2\ell\ge5`$, append $`L\cup J`$ to $`S-X-s_*`$ and use $`U`$, gaining at least five. Otherwise $`R=0,\ell=2`$. Append $`[-2,2]`$ and use $`M`$ with $`R'=s_*`$. On the lower side the old interval $`[-2,0]`$ with $`v\in A`$ gives $`[-3,-1]`$, completed by the unconditional interval. On the upper side $`[0,2]`$ with $`v\in B`$ gives $`[1,3]`$ relative to the upper copy, again completed by deleting $`v`$. Here the gain is four.

**The old mark is in a small branch.** Take a smallest $`H`$. Delete $`v`$, put $`X`$ in $`A`$, $`Y`$ in $`B`$, and put all small branches in $`A`$ or all in $`B`$. Append $`(L-s_*)\cup J`$ to $`S-X`$. The span is $`s_*+R+2`$ in $`M`$ and $`s_*+R+2\ell`$ in $`E`$. These pay for $`U`$ by (9), except in $`M`$ with $`s_*=1,R=0`$. In this case the factor is $`[-2,1]`$. Use $`M`$ with $`R'=0`$. To obtain $`-3`$, put $`v,z,X`$ in $`A`$, delete the attachment of $`Y`$, put its rest in $`B`$ and use old shift $`-1`$. To obtain $`2`$, put $`v,z,Y`$ in $`B`$, delete the attachment of $`X`$, put its rest in $`A`$ and use old shift $`1`$.

**The old mark is in a large branch $`X`$.** Choose $`H`$ to be the smaller of the other two large branches, so $`H\le Y`$. Append

```math
 (L-X)\ \cup\ (J-Y)
\tag{10}
```

to $`S-s_*`$. The whole factor supports $`M`$ with $`R'=s_*`$ by the basic move. For its first part put $`X`$ on $`A`$, and for its second part put $`X`$ on $`B`$, interchanging $`X,Y`$ in the move. In either case the attachment of $`X`$ may instead be deleted, which still permits the indicated old shifts.

The factor contains a unit pair and both $`-X,-Y`$. If $`X<Y-6`$, its gain is six and $`\tau'-\tau=6-\beta\ge3`$. Otherwise a gain of $`\beta`$ suffices. Each part separately has span $`R+1`$ in $`M`$ or $`R+\ell`$ in $`E`$. A shortfall therefore requires two coincident pairs in $`M`$ or two coincident triples in $`E`$. In both cases

```math
 R=0,\qquad X=Y-e,\qquad L=[-e,0],\qquad J=[0,e],
```

where $`e=1`$ in $`M`$ and $`e=\ell=2`$ in $`E`$.

### The two coincidences

We upgrade the new kind to $`E`$. First we need one deletion in $`X`$ leaving $`p\le(1/9+o(1))X`$ vertices on the side of $`v`$ and the others on the opposite side, compatibly with the edge to $`v`$. We require $`p\ge1`$ unless $`z`$ is deleted.

Let $`x`$ be the attachment in $`X`$. If $`z=x`$, delete $`x`$ and take $`p=0`$. If $`x`$ is a leaf of $`X`$ and $`z\ne x`$, delete its neighbor and take $`x`$ alone on the side of $`v`$. Otherwise we can delete $`x`$ and take a small nonempty component of $`X-x`$, as follows.

No union of components of $`X-x`$ can have a limiting fraction of $`X`$ in $`[2/9,7/9]`$ along a subsequence. Indeed, choose that union or its complement in $`X-x`$ to avoid $`z`$, and put it together with the entire $`v`$-side in $`A`$ after deleting $`x`$. The limiting fraction of $`n`$ lies in $`[20/27,25/27]\subset(0.735,0.93)`$, contradicting the old attachment condition.

In particular $`x`$ is not the centroid of $`X`$. Consider its branch $`U_0`$ at that centroid. If $`U_0`$ is small the claim follows. If it is large and $`x`$ is its centroid, the outward parts have order at most $`(1/9+o(1))X`$ by the fixed-depth structure. Otherwise the part of $`U_0-x`$ containing the centroid of $`U_0`$ has order at least $`(2/9-o(1))X`$, since it contains at least two of that centroid's large branches. It must join the centroid of $`X`$ in $`X-x`$ by the prohibited range. All other parts of $`U_0-x`$ together have order at most $`(1/9+o(1))X`$. In each case an outward part exists because $`x`$ is not a leaf.

The new base from (10) is $`S-Y-s_*+[0,e]`$. Put $`v,Y`$ and all small branches in $`A`$ and use this deletion in $`X`$. The exterior count in $`A`$ is $`Y+s_*+1+p`$. If $`z\in B`$, use old shifts $`[0,e]`$, giving the entire new base shifted down by $`\ell'=1+p`$. If $`z\in A\cup D`$, use $`[-e,0]`$, giving $`\ell'=1+p+e`$. Reverse exterior colors. Now the exterior count in $`A`$ is $`X-1-p=Y-e-1-p`$. The opposite old interval, choosing $`[0,e]`$ if $`z`$ was deleted, gives the new base shifted up by $`s_*+\ell'`$ in both cases. These are the two required conditional shifts. We have $`2\le\ell'\le0.15H`$ for large indices and $`e+3=2+\beta`$ in (9).

All choices made here are common to every retained offset. The ordinary shifted sizes in $`H`$ are within $`0.001n+o(n)`$ of $`n/6`$ before any extra $`E`$ shift. The old extra displacement is at most $`0.15n`$, leaving a positive margin since $`0.151<1/6`$. The new one in the coincidence case is at most $`0.15H`$. Since $`i=o(n)`$ and $`H=(1/3+o(1))n`$, all required exclusions are strictly interior.

## 6. Counting the discarded offsets

At a state as in Section 4 we discard an offset if any member of either unconditional set fails majority at the current centroid or lies farther than $`0.001n`$ from $`n/2`$. This definition uses only the current state.

Choose a fixed integer $`j_*`$ with $`1/(2\cdot3^{j_*})<0.0005`$. Take **any** path of $`j_*+2`$ successive large branches. In this section $`W_l`$ is the normalized order at level $`l`$ along this path, starting with $`W_0=W`$ at the current state. Normalize children at budget one less than their parent. Put

```math
 \delta_l=W_l-\min_{\text{three large children}} W_{\rm child}.
```

The sum of the three child values is at most $`3W_l`$. Consequently $`\delta_l\ge0`$ and every child value lies between $`W_l-\delta_l`$ and $`W_l+2\delta_l`$. All these deviations are $`o(N)`$ at fixed depth by Section 4.

Test the original unconditional demands as ordinary exclusions along the path. At each level where every demand for an offset gives majority, subtract one fixed sibling order for all passing offsets and continue into the prescribed child. A pass through the first $`j_*`$ levels implies centrality at the current state by (8). Hence failures along the path cover all the local discards, possibly more. The tested expressions have parameter $`\tau-O_{j_*}(1)`$. These tests do not append factors or retain conditional shifts.

### Why a failing bin costs a factor of three

At level $`l<j_*`$ write $`k=i-l`$ and let the current piece have order $`n_l`$. Bin the still tested offsets as in Section 3. For a bin with a failure, choose one failing projected tuple and the common subexpression with the same decisions throughout that bin. Reflect the whole group if necessary so that its representative demand is on the smaller side.

At this piece's centroid, every pair of large branches wins for the representative, since their combined order is $`(2/3+o(1))n_l`$. A small branch cannot be pivotal. It would inherit the forbidden interval through the projected tuple, of width at least $`1+q/2`$, at budget $`k-1`$. By (3) its order would be $`\gg N3^{k-1}`$, whereas the small branches have total order $`o(n_l)`$. If every large branch lost singly the decision would therefore be majority. At least one must win singly.

In fact **all three win singly**. In a winning branch the interval through the representative is ordinarily forbidden at cost $`k-1`$, taking the empty predecessor. By the reflected endpoint estimate (5) the branch order exceeds the representative by $`\gg N3^k`$. A losing branch would be smaller than the representative, but the three large orders differ by $`o(N3^k)`$. The identical tests of the chosen group give the same conclusion for that whole group in the bin.

Enter the prescribed child $`C`$ **at cost $`k`$**, retaining the current centroid in $`B`$. Each selected demand $`s`$ satisfies $`s+k\le |C|`$. If realized in $`C`$ with the attachment outside $`A`$, it would extend by putting the entire exterior in $`B`$. Apply the deepest-vertex argument in $`C`$ rooted at the attachment to one such demand. It gives two disjoint pivotal children. Their downward tests are unions of branches at vertices of the parent piece, so the same pivots and predecessors work for the entire selected group. At least one pivotal subtree $`P_0`$ avoids the centroid of $`C`$, hence lies inside a single branch at that centroid.

This subtree inherits an ordinary expression at budget $`k-1`$. The branches at the centroid of $`C`$ are normally measured at budget $`k-2`$. The saved deletion therefore gives

```math
 W'=\frac{|P_0|-6}{3^{k-1}}
 \le \frac{W_{l+1}+2\delta_{l+1}}{3}
 \le \frac{W}{3}+\frac{2}{3}\sum_{t=0}^{j_*}\delta_t .
\tag{11}
```

The inherited parameter satisfies $`\tau'\ge\tau-O_{j_*}(1)`$ and $`\tau'=O(N)`$. Its family has as many offsets as the bin and retains their spacing. It is the factor $`1/3`$ in (11), stronger than the earlier bound $`3/4`$ from four pivots, that allows induction on $`r`$.

### Cost of one step

We have $`W'/\tau'\le\alpha/3+o(1)<\lambda`$. When $`r=0`$, (3) rules out such a bin. For $`r\ge1`$ use (4) at $`r-1`$ with any fixed cutoff strictly between $`\alpha/3`$ and $`\lambda`$. If $`\alpha>\lambda`$ the loss per step is $`O(N^{r-1}(1+N/d))`$. If $`\alpha=\lambda`$, (11) yields

```math
 \#\{\text{locally discarded offsets}\}
 \le C N^{r-1}
 \left(1+\frac{(W-\lambda\tau)_++\sum_{t=0}^{j_*}\delta_t}{d}\right).
\tag{12}
```

Indeed $`(W'-(\lambda/3)\tau')_+`$ is bounded by $`(W-\lambda\tau)_+/3+(2/3)\sum\delta_t+O(1)`$. There are boundedly many bins, levels and unconditional sets, and $`d\ge1`$. Without specifying a continuation the crude bound $`O(N^{r-1}(1+N/d))`$ holds in this case too. The constants are uniform by the sequential argument in Section 4.

Equation (12) bounds the same locally defined set for **every** continuation of the fixed length. Only the branch orders on that continuation enter the bound. Later transfers may append factors and change marks, whereas the test along the path follows just the original unconditional sets. Once we know which path the transfers take, we may use that path in (12).

## 7. Choosing a branch and summing the losses

Return to the initial notation $`W_0,N,m_0`$ of Section 4. Fix a slope $`\gamma=W_0/N`$ if $`\alpha>\lambda`$ and $`\gamma=\lambda`$ if $`\alpha=\lambda`$. Thus $`\gamma\to\alpha>0`$ and $`W_0/\gamma=N+o(N)`$. For each current state write $`\delta`$ for its normalized order minus the least of the three large child values. After the local discard, we choose a single common transfer satisfying

```math
 W_{\rm new}-\gamma\tau_{\rm new}\le W-\gamma\tau.
\tag{13}
```

* If $`\delta\ge6\gamma`$, enter a smallest child by the basic move. The score drops by at most three, so the left side of (13) falls by at least $`\delta/2`$ from its previous value.
* Otherwise use the nondecreasing moves of Section 5. A smallest child has normalized order at most $`W`$. If we must avoid a marked branch $`X`$ and take $`H\le Y`$, then $`X\ge Y-6`$ still gives $`3H\le n+5`$, hence $`W_H\le W`$ with the subtraction of six in the normalization. If $`X<Y-6`$, then $`2W_H\le3W-W_X`$, so $`W_H-W\le\delta/2<3\gamma`$. The gain-six move raises $`\tau`$ by at least three. This proves (13) throughout.

We continue while at least half the original offsets remain. To check that the hypotheses of Section 4 persist, consider any prefix already traversed. There are at most $`N`$ steps since the budget falls by one each time. Let $`D_*`$ be the sum of the $`W`$ drops on the first kind of step and $`G_*`$ the sum of the $`\tau`$ gains on the second kind. Each gain is bounded by (9), so $`G_*=O(N)`$. On the first kind the total score loss is at most $`D_*/(2\gamma)`$. On the second kind (13) bounds any increase of $`W`$ by $`\gamma`$ times the corresponding gain. Since $`W\ge-6`$,

```math
 \begin{aligned}
 D_*&\le W_0+6+\gamma G_*,
 \\ \tau&\ge N+G_*-\frac{D_*}{2\gamma}
 \ge N-\frac{W_0+6}{2\gamma}+\frac{G_*}{2}
 \ge (1/2-o(1))N .
 \end{aligned}
```

Also $`\tau=O(N)`$, $`\sum\delta\le D_*+6\gamma N=O(N)`$, and (13) implies $`W\le\alpha\tau+o(N)`$. These bounds use only completed moves. A first state retaining half the offsets where the needed structure failed would therefore contradict Section 4 along a sequence of such first failures.

For $`\alpha>\lambda`$ there are no losses when $`r=0`$. For $`r\ge1`$ the sum of losses over any prefix is $`O(N^r(1+N/d))=o(m_0)`$. For $`\alpha=\lambda`$ apply (12) using the actual path on that prefix wherever enough steps remain. The last at most $`j_*+2`$ steps use the crude bound from Section 6. Each actual $`\delta`$ occurs in at most $`j_*+1`$ sums and $`(W-\lambda\tau)_+`$ never increases by (13). Thus the total is

```math
 O\!\left(
 N^r\left(1+\frac{(W_0-\lambda N)_+}{d}\right)
 +N^{r-1}(1+N/d)
 \right)
 =o(m_0).
```

Here $`r\ge1`$ and $`d\ge1`$. This accounts also for a prefix ending with the first discard that would leave fewer than half the offsets. Such a discard is impossible. Continuing to budget zero would give order $`O(N)`$ with at least $`m_0/2`$ offsets at spacing $`d`$, contradicting $`m_0d/N\to\infty`$. This proves (4).

## 8. The count, the cover and the examples

### Upper bounds

Use a singleton expression translated to each missing size. At budget $`h`$ its parameter is $`\tau=2h+1`$. Under the order cap in (1),

```math
 W\le2\lambda h+u,\qquad
 W/\tau\le3\lambda-\varepsilon/2,\qquad
 (W-\lambda\tau)_+\le u .
```

Equation (4) with $`d=1`$ proves the upper bound in Theorem A. For Theorem B, start an interval of $`h`$ consecutive integers at the least uncovered missing size and repeat. The starts have pairwise distance at least $`h`$. Now $`W/\tau\le K/2<3\lambda`$, and $`(W-\lambda\tau)_+=O_K(h)`$. Taking $`d=h`$ in (4) gives the covering bound. Both arguments extend to forests by joining components.

### A ternary calculation

We use the balanced ternary construction and signed digits of Bollobás, Chung and Graham. We record the calculation for several specified targets, since counting targets is essential here.

A sum of at most $`b`$ terms $`c/3^j`$, where $`j\ge1`$ and $`c\in\{\pm1,\pm2,\pm3\}`$, has distance at least $`1/(2\cdot3^b)`$ from every half-integer in $`\mathbb Z+1/2`$. Carry a coefficient of magnitude three up one place. Combine two terms of magnitudes at most two at a repeated position by writing the sum of their coefficients as $`3a+c'`$ with $`|a|,|c'|\le1`$. Discard zero and integral terms. The number of terms never increases and the sum of their depths decreases at each move. In the resulting expansion the positions are distinct. If the first position is empty the absolute tail is at most $`\sum_{j\ge2}2/3^j=1/3`$, enough for $`b\ge1`$. Otherwise multiply by three, discard the integral first term and use induction on $`b`$, since three times a half-integer is a half-integer. The empty sum starts the induction.

Take $`k=h+r`$ complete ternary levels and at each vertex of depth $`k`$ identify that vertex with the root of an arbitrary tree of common order $`L`$. With the initial root at depth zero,

```math
 n=(L+1/2)3^k-1/2.
```

For each $`r`$-element subset $`I\subseteq\{2,\ldots,k\}`$ put

```math
 Z_I=2(L+1/2)\sum_{j\in I}3^{k-j}.
```

The centers are distinct integers separated by at least $`2L+1`$ by uniqueness of ternary digits. They lie between zero and $`(n+1/2)/3`$, by summing the geometric series. Every split at cost $`h`$ satisfies

```math
 \left|\Delta-Z_I\right|\ge L-2h,
 \qquad \Delta=|A|-|B|=2|A|-(n-h).
\tag{14}
```

To see this, assign signs $`+1,-1`$ on $`A,B`$ and extend a sign to each deleted vertex by inheritance from its parent, choosing either sign at a deleted root. Let the extended root sign be $`\sigma_0`$. A sign change can only leave a deleted parent. Starting from $`\sigma_0 n`$, the contribution from a deleted vertex of sign $`\sigma`$ is $`-\sigma(1+2U)`$, where $`U`$ is the sum of the subtree orders of its children switching sign. Indeed telescope the signs down each root path, sum over vertices, and subtract the deleted signs. This counts nested deletions correctly.

Suppose $`t`$ deletions are at depths at least $`k`$. Each contributes at most $`2L-1`$ in absolute value. For an upper deletion with $`p`$ switching children at depth $`j`$, each such subtree has order $`(L+1/2)3^{k-j}-1/2`$. The contribution is $`-2\sigma p(L+1/2)3^{k-j}+\sigma(p-1)`$. Consequently

```math
 \begin{aligned}
 \Delta-Z_I &=(L+1/2)Q+E,
 \\ Q&=3^k\left(\sigma_0-2\sum_{\rm upper}\sigma p\,3^{-j}
                      -2\sum_{j\in I}3^{-j}\right),
 \\ |E|&\le1/2+2(h-t)+t(2L-1).
 \end{aligned}
```

The two sums together contain at most $`h-t+r=k-t`$ nonzero terms. Compare them with $`\sigma_0/2`$ by the half-integer bound to get $`|Q|\ge3^t`$. Thus

```math
 |\Delta-Z_I|\ge(3^t-2t)L-2h+(3^t-1)/2+3t\ge L-2h,
```

which proves (14).

### Fitting the cap

If $`u\ge4\lambda`$, take $`L=\lfloor 2h+u/\lambda-1/2\rfloor`$. Then $`n\le\lfloor(2\lambda h+u)3^h\rfloor`$. The open intervals around the $`Z_I`$ of integer radius $`L-2h`$ are disjoint and lie strictly inside the feasible imbalance range $`[-(n-h),n-h]`$ for large $`h`$. Each has at least $`L-2h-1\ge u/\lambda-5/2`$ integers of parity $`n-h`$. Each such integer corresponds to one missing size by (14). There are $`\binom{h+r-1}{r}=\Theta_r(h^r)`$ choices of $`I`$, including the single empty choice for $`r=0`$. This gives $`\Omega_r(h^r u)`$ missing sizes.

If $`0\le u<4\lambda`$ and $`r\ge1`$, instead use $`h+r-1`$ levels with $`L=3h`$. The normalized order is at most $`(3h+1/2)\lambda/3\le2\lambda h`$. Apply the same calculation with $`r-1`$ in place of $`r`$. It gives $`\Omega_r(h^{r-1})`$ centers, each supplying $`\Omega(h)`$ missing sizes. This proves all asserted lower bounds in Theorem A.

For the lower bound in Theorem B use $`u=(K-2\lambda)h`$ in the first construction. For each center choose an integer of the required parity at distance at most one. The corresponding missing sizes are separated by at least $`(2L+1-2)/2>h`$ for large $`h`$. Thus each interval of $`h`$ consecutive integers covers at most one chosen size.

## 9. From missing to attainable sizes

Before proving Theorem C, consider the weaker hypothesis $`n\le Kh3^h`$ for fixed $`K>0`$, with at least one missing size in a tree at budget $`h`$. At every fixed budget $`i`$ the number of attainable sizes is polynomially bounded in $`h`$, with exponent depending only on $`K,i`$.

Write the forbidden split as $`s,t`$ with $`s+t=n-h`$ and $`s\le t`$. By (5), $`s\gg_K n`$. Repeatedly remove a centroid from every remaining component larger than $`s`$. A centroid exists by following branches larger than half the current order until none remains. After $`j`$ rounds every component still larger than $`s`$ has order at most $`n/2^j`$. Each of its ancestors in those rounds was larger than $`s`$ and was split at a centroid. Thus at most $`\lceil\log_2(n/s)\rceil`$ rounds suffice. In a round at most $`n/s`$ components need a cut. Thus we use $`b=O_K(1)`$ cut vertices. Group the remaining components into forests of orders at most $`s`$ by filling one group until the next component would exceed the limit. Consecutive groups have combined order greater than $`s`$, so their number is $`O_K(1)`$.

In a group of order $`v`$, take a feasible local budget $`j\le i`$. Every attainable $`x`$ gives a missing size $`s-x`$ on the union of the other groups at budget $`k=h-b-j`$. Indeed the two required residual sizes are

```math
 s-x\ge0,\qquad t-v+x+j\ge0,
```

and a realization would extend by deleting the $`b`$ cut vertices and using the local split. In fact neither residual is zero, since endpoints are attainable. The remaining forest has order at most $`O_{K,i}(k3^k)`$, as $`h-k`$ is bounded. Choose a fixed $`r`$ large enough for (4) at this coefficient and use singleton expressions. This bounds the number of distinct $`x`$ by a polynomial in $`h`$.

An arbitrary split at budget $`i`$ restricts to one such choice in each group and contributes at most $`b`$ more vertices to $`A`$ from the cut vertices. There are boundedly many groups and local budgets. Multiplying the bounds proves the claim. Along a path rooted at one end, the descendant orders after the first vertex strictly decrease and each belongs to $`F_1(T)`$ by deleting the corresponding parent. It follows that the diameter is $`(\log n)^{O_K(1)}`$ at most, since (3) gives $`h=O(\log n)`$.

## 10. Sharp bounds near the first possible order

Assume now the hypotheses of Theorem C. The start $`a`$ of a gap $`[a,a+w-1]`$ satisfies

```math
 a=(n-h-w+1)/2+O_C(1).
\tag{15}
```

Indeed its reflection is another gap with starts separated by $`|n-h-2a-w+1|`$. Use (3) with $`G=w`$. The cap $`B_0/3`$ in the minimum tends to infinity, while $`W-B_0`$ is bounded.

Here is the precise geometry used from Theorem 2 of *Complete bipartite graphs in complements of trees*. Fix $`\rho=1/100<2/11`$. Starting at $`T`$ and repeatedly choosing any of the three largest branches of the current centroid, at each depth $`j\le\lfloor\rho h\rfloor`$ the current tree of order $`v`$ has a unique centroid with three branches of order $`v/3+O_C(j+1)`$ each. The remaining branches together have order $`O_C(j+1)`$. The bounds are uniform in $`w`$ and the path. In particular the three top orders are $`n/3+O_C(1)`$. Throughout this range the child to parent ratios are $`1/3+o(1)`$ uniformly, since iteration gives order $`n/3^j+O_C(j+1)`$ at depth $`j`$.

### Upper bound on attainable sizes

Denote the three top branches by $`H,X,Y`$. Fix $`p`$ with $`1\le p\le i`$. For $`x\in F_p(H)`$, delete the centroid and put all small branches in $`B`$. At cost $`k=h-1-p`$ the forest $`X\cup Y`$ must have the gap

```math
 [a-x,\ a+w-1-x].
```

This interval is strictly inside its domain for large $`h`$, by (15), $`0\le x\le |H|`$ and $`h+w=o(n)`$. Taking $`Y`$ on $`A`$ and trimming both sides realizes the full band $`[|Y|-k,|Y|]`$. The gap is therefore wholly below this band or wholly above.

* Below it, the same gap lies strictly inside $`Y`$ at cost $`k`$, with $`X`$ on $`B`$.
* Above it, subtract $`|Y|`$ to obtain a gap strictly inside $`X`$ at cost $`k`$, with $`Y`$ on $`A`$.

Within each case the gap start depends injectively on $`x`$. In the receiving branch the width-$`w`$ expression and its normalized order satisfy

```math
 \tau'=2k+w=B_0-2(p+1),\qquad
 W'=3^p B_0+O_{p,C}(1).
```

Thus $`W'-3^p\tau'=O_{p,C}(1)`$. Use (4) with $`r=p`$, $`d=1`$ and any fixed cutoff between $`3^p`$ and $`3^{p+1}`$. Each case gives $`O_{p,C}((h+w)^p)`$ starts. The bounded excess over $`3^p\tau'`$ saves a full power of $`h+w`$ here.

For $`p=0`$ a connected branch gives just two endpoints. Restrict any split at budget $`i`$ to the three branches, with local costs summing to at most $`i`$. Multiply the branch bounds, allow the $`O_C(1)`$ remaining vertices, and sum over the boundedly many cost choices. This proves the upper count in (2).

Root at one end of a diameter path. The descendant orders along it, omitting the initial root, give distinct members of $`F_1(T)`$ as in Section 9. This proves the upper diameter bound. Deleting a vertex of degree $`b`$ gives at least $`b+1`$ sizes by successive partial sums of its branch orders. The degree bound follows. Root-to-leaf paths cover the tree, so there are at least $`n/(1+\mathop{\mathrm{diam}}(T))=\Omega_C(3^h)`$ leaves.

### Lower bounds and witnesses

At the first centroid set aside one large branch and continue into a second. The continuing piece has only one edge to the exterior. At its centroid choose two large branches avoiding the inside endpoint of that edge, set one aside and continue into the other. At least two choices are available, even when the inside endpoint equals the centroid. Both chosen branches again have just one exterior edge. This yields $`\Omega(h)`$ disjoint branches set aside and a nested sequence of continuing pieces. The path from the initial centroid into the last piece must cross each successive exterior edge. Hence the diameter is $`\Omega(h)`$.

Choose any $`i`$ of the branches set aside. Delete each chosen branch's inside attachment, put all its remaining vertices in $`A`$, and put everything else in $`B`$. The contributions are the branch orders minus one. In the full list of branches set aside along the descent, the contributions decrease with successive ratios $`1/3+o(1)`$, uniformly, hence at most $`0.4`$ for large $`h`$. Each exceeds the sum of the entire subsequent tail since $`0.4/(1-0.4)<1`$. Distinct choices therefore have distinct sums. The binomial count is $`\Omega_i(h^i)`$, proving (2).

For examples take $`h`$ ternary levels in Section 8 with $`L=2h+w+1`$ and $`I=\varnothing`$. By (14), $`|\Delta|\ge w+1`$. The central imbalance interval $`[-w,w]`$ contains at least $`w`$ integers of the required parity, so there is a gap of width $`w`$ within bounded normalized slack. Stars rooted at their centers give maximum degree of order $`h+w`$. Paths rooted at an end give exactly $`3^h`$ leaves.

### Comparison with edge boundaries

Bharadwaj and Chandran call the number of distinct rooted subtree orders the weight index. At $`w=1`$, in **every** rooting it is $`\Theta_C(h)`$. Each proper subtree order belongs to $`F_1(T)`$, while some root path has length at least half the diameter and supplies distinct orders. For fixed $`i\ge1`$ the number of cardinalities of sets with at most $`i`$ edges to their complements is also $`\Theta_{i,C}(h^i)`$. The indicator of a set telescopes from the root along the edges where it changes. Its sum is either zero or $`n`$ as a starting value, plus at most $`i`$ signed subtree orders. This gives the upper bound by the weight index. Taking whole branches from the same disjoint collection gives the lower bound by the same decreasing-ratio argument. The hypothesis forcing this weight index concerns vertex deletions.

## Sources and scope

P. Erdős, R. J. Faudree, C. C. Rousseau and R. H. Schelp, *An extremal problem for complete bipartite graphs*, Studia Sci. Math. Hungar. 23 (1988), 319–326. The family is defined on p. 319, <https://users.renyi.hu/~p_erdos/1988-03.pdf#page=1>. Problem 2 on p. 325 asks about the complement of a tree, <https://users.renyi.hu/~p_erdos/1988-03.pdf#page=7>. The printed family requires total size greater than one. For the two-vertex tree there is no such total, and $`f(2)=1`$ uses the vacuous extension.

B. Bollobás, F. R. K. Chung and R. L. Graham, *On complete bipartite subgraphs contained in spanning tree complements*, Studies in Pure Mathematics (1983), 83–90, <https://doi.org/10.1007/978-3-0348-5438-2_8>. The question circulated before its 1988 printing. Their theorem gives $`n-f(n)\sim\log_3 n`$, <https://fanchung.ucsd.edu/mypaps/fanpap/27bipartite.pdf#page=2>. Their grouping of signed contributions by deletion, ternary carries and balanced trees underlie Section 8, <https://fanchung.ucsd.edu/mypaps/fanpap/27bipartite.pdf#page=3>, <https://fanchung.ucsd.edu/mypaps/fanpap/27bipartite.pdf#page=5> and <https://fanchung.ucsd.edu/mypaps/fanpap/27bipartite.pdf#page=7>. Their closing questions discuss almost all pairs and almost all trees, <https://fanchung.ucsd.edu/mypaps/fanpap/27bipartite.pdf#page=8>. Our counting estimates concern one tree at a time. They do not determine a typical-tree threshold or give an all-order formula for $`f(n)`$.

B. V. Subramanya Bharadwaj and L. Sunil Chandran, *Bounds on Isoperimetric Values of Trees*. See Definitions 6–7 and Theorem 1 for the weight index and the count based on edge boundaries, <https://arxiv.org/pdf/math/0701587#page=4> and <https://arxiv.org/pdf/math/0701587#page=5>. See also the signed subtree identity and counting argument, <https://arxiv.org/pdf/math/0701587#page=7> and <https://arxiv.org/pdf/math/0701587#page=9>.
