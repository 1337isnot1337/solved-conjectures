# The weighted count of decorated boundary pairs

This proves both bounds in [Elias Botsford, *Decorated hub graphs and the number of cycle spectra of graphs*, Question 10.3, p. 21](https://zenodo.org/records/24356011/files/erdos_bound_paper.pdf#page=21). We will count **all** headers and use a general exponential weight. The graph problem motivating these bounds is [Erdős 84](https://www.erdosproblems.com/84).

## 1. Statement and notation

Write $`I_L=\{0,\ldots,L-1\}`$. For a header $`U\subseteq I_L`$ and a source $`s`$ with marker $`m`$ the output row is

```math
 \{m\}\cup\{u-s:u\in U,\ u\ge s\}.
```

A plain selected position $`x`$ supplies $`(s,m)=(x,x)`$. One pendant path has attachment $`a`$, height $`h`$ and a set of marked depths $`I\subseteq\{1,\ldots,h\}`$ with $`\max I=h`$. It supplies $`(a-i,a+i)`$ for each $`i\in I`$ and costs $`h`$, **once for the whole path**. Require $`0\le a-h`$ and $`a+h\le L-1`$. The representation consists of the selected plain positions and a finite family of these paths. Its cost is the sum of the heights. This is the incidence rule of [Sections 4–5 of the paper](https://zenodo.org/records/24356011/files/erdos_bound_paper.pdf#page=8).

Let $`S`$ be the set of sources, $`M`$ the set of markers and $`Z`$ the union of the rows. For fixed height bound $`h_{\max}`$ let $`j(U,Z)`$ be the **minimum** representation cost of the pair, with infinite cost if impossible. In particular, we count pairs and do not count representations.

**Theorem.** For every fixed $`\lambda>0`$,

```math
 \sum_{U,Z\subseteq I_L} 2^{-\lambda j(U,Z)}
 \ \ll_\lambda\ 2^{3L/2} . \tag{1}
```

The constant is uniform over $`L`$ and the allowed heights. One can allow every height. With an anchored header $`L-1\in U`$, the number of pairs of cost $`j`$ is Botsford's $`N_j(L)`$. Thus $`\lambda=1/2`$ answers the first question in the affirmative, uniformly in all three parameters, and

```math
 S(L;h_{\max},J)\ll 1,\qquad
 N(L)=\sum_{j=0}^J N_j(L)\ll 2^{J/2}2^{3L/2}.
```

This gives the second bound even uniformly over the height. The exponent of $`L`$ is sharp. For each anchored $`U`$, choose any plain subset of $`\{\lceil L/2\rceil,\ldots,L-1\}`$. The output there is exactly the chosen subset, giving at least $`2^{L-1+\lfloor L/2\rfloor}`$ pairs of cost zero.

Put $`D=I_L\setminus Z`$. There is no solution of

```math
                    s+d=u,\qquad s\in S,\ d\in D,\ u\in U. \tag{2}
```

The idea is to remove as many outer positions as possible until either a source or a missing output is at the left endpoint. In what remains there is a strict exponential saving. The case of many pendant paths requires a separate argument because their marked depths need not be close to their sources.

## 2. Two counting tools

**Containers.** All triples of sets satisfying (2) on $`I_r`$ can be covered by $`2^{o(r)}`$ triples $`(A,B,W)`$ with $`S\subseteq A,D\subseteq B,U\subseteq W`$ and

```math
 \#\{(s,d):s\in A,\ d\in B,\ s+d\in W\}=o(r^2). \tag{3}
```

Indeed take three disjoint copies of $`I_r`$ and the three-uniform hypergraph of the displayed relation. It has $`3r`$ vertices, $`r(r+1)/2`$ edges, average degree of order $`r`$ and codegrees at most one for every pair or triple. In [Saxton and Thomason, Corollary 3.6, p. 14](https://arxiv.org/pdf/1204.6595v3#page=14) take $`\tau=r^{-1/3}`$. The codegree function is $`O(1/(r\tau)+1/(r\tau^2))=O(r^{-1/3})`$, so the corollary applies with error $`r^{-1/6}`$ for large $`r`$. Its logarithmic count bound is $`O(r^{2/3}\log^2 r)`$. The same reasoning works with two copies when edges are $`\{x,y,d\}`$ for $`x,y`$ in the first copy, $`x>y`$, and $`d=x-y`$ in the second. The pair codegree is then at most two.

**Sparse sources.** Suppose total path cost is at most $`Cr`$ and $`E`$ is a set of $`o(r)`$ source positions. Then markers arising from sources in $`E`$ occupy just $`o(r)`$ distinct positions. This statement allows paths to extend outside the interval being counted.

To see this, fix $`\eta>0`$. Each path corresponds to the integer interval $`[a-h,a+h]`$ of size $`2h+1\le3h`$. Call it sparse if the interval contains at most $`\eta(2h+1)`$ members of $`E`$. On this path each source produces at most one marker. The sparse paths give at most $`3\eta Cr`$ marked positions from $`E`$. For the other intervals choose a disjoint subfamily greedily in nonincreasing order of length, removing at each choice all intervals intersecting the chosen one. The union of the intervals removed at a choice has size at most three times the size of that choice. The selected intervals have total size at most $`|E|/\eta`$ by disjointness and their density. All markers in this part therefore occupy at most $`3|E|/\eta`$ positions. Add $`|E|`$ for plain selections, then let $`r`$ tend to infinity and $`\eta`$ tend to zero. The estimate is uniform when $`C`$ is fixed and $`|E|/r`$ tends to zero uniformly.

## 3. A strict saving with a position fixed at zero

Consider the following more permissive data on $`I_r`$. Sources $`S\subseteq I_r`$ come from plain positions and marked paths translated by an integer. We retain only individual source-marker pairs whose source belongs to $`I_r`$. A marker beyond the right endpoint is ignored in the output. The cost still charges the full heights of the paths used. Allowing some of the marked depths of a path to be discarded does not affect the estimates. Define

```math
 I_r\setminus D
   = (M\cap I_r)\cup\big((U-S)\cap I_r\big),
 \qquad 0\in S\cup D. \tag{4}
```

Here $`U-S`$ denotes the set of all differences. Empty sets are allowed. Give a data pair $`(U,D)`$ cost $`j`$ from any one representation satisfying (4), choosing one per pair, for instance the least-cost one.

**Lemma.** For every $`\lambda>0`$ there are constants $`\gamma>0`$ and $`C_\lambda`$ such that the total weight $`2^{-\lambda j}`$ of distinct pairs in (4) is at most

```math
                       C_\lambda\,2^{(3/2-\gamma)r}. \tag{5}
```

**Proof.** Pairs of cost $`j>Cr`$ together have weight at most $`2^{(2-\lambda C)r}`$, by counting all pairs of subsets. Fix $`C>1/\lambda`$. If (5) fails, there is a sequence $`r\to\infty`$ on which the remaining weight is at least $`2^{3r/2-o(r)}`$. Choose representations as above. Restrict to a common integer cost $`j\le Cr`$, one of the two cases $`0\in S`$ or $`0\in D`$, and a common container $`(A,B,W)`$. There are only $`2^{o(r)}`$ choices, so the lower bound on the selected weight persists with a changed $`o(r)`$. Throughout the proof the number of ways to choose a subset of at most $`o(r)`$ positions is $`2^{o(r)}`$ by the binomial bound.

Write $`v=r-|W|`$. If $`|A|=o(r)`$ along a subsequence, the sparse-source estimate shows that we can specify $`S`$ and all markers in the interval with $`o(r)`$ bits. With $`U`$ fixed this determines $`D`$, a contradiction. We may pass to a subsequence with $`|A|`$ at least a fixed positive fraction of $`r`$.

By (3) there is a $`c\in A`$ with just $`o(r)`$ elements of $`A`$ below it and with

```math
 \#\{d\in B:c+d\in W\}=o(r).
```

Indeed all but $`o(r)`$ elements of $`A`$ have this second property by averaging, with the error threshold taken to be the square root of the error proportion in (3) times $`r`$, plus one. Use the smallest such element. It follows by translating by $`c`$ that

```math
                  |B\cap [0,r-c)|\le v+o(r). \tag{6}
```

Choose $`U\subseteq W`$. Specify $`S\cap[0,c)`$ and its markers in the interval using $`o(r)`$ bits by the sparse-source estimate. The part of $`D`$ below $`r-c`$ now needs at most $`v+o(r)`$ bits by (6). On the remaining interval $`[r-c,r)`$, sources at least $`c`$ cannot contribute differences, since $`u\le r-1`$. They can only mark positions at least $`c`$. Therefore on $`[r-c,r)\cap[0,c)`$ the output is already fixed by the specified early data. At most $`\min(c,r-c)`$ more bits suffice. Altogether the selected weight is at most

```math
 2^{r-v+v+\min(c,r-c)-\lambda j+o(r)}.
```

The lower bound now forces $`c=r/2+o(r)`$ and $`j=o(r)`$. In particular $`|A|\le r/2+o(r)`$.

A second count gives more information. Apart from at most $`j`$ marked depths, all selected pairs are plain. Thus $`S`$ and $`M\cap I_r`$ differ in at most $`2j`$ positions, including the possibility of ignored markers. We can specify the whole output given $`U,S`$ with $`o(r)`$ further bits. This bounds the weight by $`2^{r-v+|A|+o(r)}`$, forcing $`v=o(r)`$ and $`|A|=r/2+o(r)`$. Also $`|B|\le v+c+o(r)=r/2+o(r)`$ by (6), and counting $`U,D`$ requires $`|B|\ge r/2-o(r)`$.

The endpoint condition in (4) now gives a contradiction.

* If $`0\in S`$, then $`U\cap D=\varnothing`$. The number of choices for $`U,D`$ is at most $`2^{|W|+|B|}(3/4)^{|W\cap B|}`$.
* If $`0\in D`$, then $`U\cap S=\varnothing`$. The number of choices for $`U,S`$ is at most $`2^{|W|+|A|}(3/4)^{|W\cap A|}`$, with only $`2^{o(r)}`$ possibilities for the remaining marker changes.

Both intersections have size $`r/2+o(r)`$. The bounds are exponentially smaller than $`2^{3r/2-o(r)}`$. This proves (5).

## 4. Removing the outer positions

Return to width $`L`$ and choose a minimum-cost representation of every pair. Put $`k=\min(S\cup D)`$. This minimum exists for $`L\ge1`$ because an empty source set gives an empty output. If $`k\ge L/2`$ then $`U`$ has at most $`2^L`$ choices and $`D`$ at most $`2^{\lfloor L/2\rfloor}`$, which suffices.

Otherwise put $`r=L-2k`$. Restrict $`S,D`$ to $`[k,L-k)`$ and shift them down by $`k`$. Restrict $`U`$ to $`[2k,L)`$ and shift it down by $`2k`$. These data satisfy (4). Indeed a source at least $`L-k`$ can only produce differences below $`k`$ and markers at least $`L-k`$. For a source and an output position both at least $`k`$, a header contributing their sum must be at least $`2k`$. Markers of retained sources beyond the restricted interval are allowed by the lemma. Translation of both source and marker by $`-k`$ preserves the attachment description of every retained path. At least one of the two restricted sets contains zero.

For a given restricted pair, there are at most $`2^{2k}`$ choices for the discarded header positions and $`2^k`$ choices for the discarded high part of $`D`$. Its discarded low part is empty. The minimum permissible cost in the restricted data is at most the original cost, so the original weight is bounded by the weight used in (5) with minimum costs. Hence the contribution for this $`k`$ is at most

```math
 C_\lambda 2^{3k+(3/2-\gamma)(L-2k)}
    = C_\lambda 2^{3L/2-\gamma(L-2k)}. \tag{7}
```

Summation of the geometric series proves (1).

We record a consequence used for ordinary difference sets. For plain pairs with **some** representation having a source $`s\le L/2-h`$, where $`h\ge1`$, their number is

```math
                       O(2^{3L/2-2\gamma h}). \tag{8}
```

Indeed choose that plain representation for each pair, so $`k\le s`$. Apply (7) with $`\lambda=1`$ and sum only over $`L-2k\ge2h`$.

By [Botsford's Proposition 10.2](https://zenodo.org/records/24356011/files/erdos_bound_paper.pdf#page=21), unbounded normalized weighted counts would imply the Erdős–Faudree lower-limit assertion. Estimate (1) rules out that sufficient condition. It does not give an upper bound for arbitrary cycle spectra.

Here is also a consequence for the earlier, undecorated count $`H_L`$ in [Botsford, Section 11](https://zenodo.org/records/22966207/files/bound_paper.pdf#page=14). This is the number of anchored pairs using only plain positions. For some $`\eta>0`$ we have

```math
             0\le H_{L+2}-8H_L\ll 2^{(3/2-\eta)L}.
```

The lower inequality is Botsford's Lemma 11.2. For the upper inequality separate the pairs whose chosen plain representation has $`0\in S\cup D`$. Lemma (5) with $`\lambda=1`$ bounds these by the error term. For every other pair remove one position at each end as in the restriction above, shifting the header by two. The restricted pair is plain and still anchored. There are at most eight choices for the discarded data. This proves the estimate. Summing the normalized increments shows that $`H_L/2^{3L/2}`$ converges **exponentially** to a finite positive limit on each parity class.

## 5. Convergence for the weighted counts

The same rate of convergence holds even for the anchored weighted counts, uniformly over height bounds and cost cutoffs. For fixed $`\lambda>0`$ let $`W_L`$ denote the sum in (1) restricted to anchored pairs of cost at most $`J`$. For some $`\eta=\eta(\lambda)>0`$,

```math
                         0\le W_L-8W_{L-2}\ll_\lambda 2^{(3/2-\eta)L}
                         \qquad (L\ge3). \tag{9}
```

Both widths here use the same height and cost bounds, either of which may be infinite. To see the lower inequality, use the extension in [Botsford, Lemma 5.3](https://zenodo.org/records/24356011/files/erdos_bound_paper.pdf#page=9). Shift an old header up by two and choose the two new low bits freely. Shift a minimum-cost representation up by one, then choose whether to add a plain position at $`L-1`$. The output in $`[1,L-2]`$ is exactly the shifted old output and the last bit records the last choice. The extension has not increased the cost, and all eight extensions per pair are distinguishable.

For the upper inequality use a small constant $`\epsilon>0`$. By (1) at $`\lambda/2`$, pairs whose least cost exceeds $`\epsilon L`$ have total weight $`O_\lambda(2^{3L/2-\lambda\epsilon L/2})`$. Choose a minimum-cost representation for each other pair. Those with $`0\in S`$ are already negligible by (5).

For a representation with $`0\notin S`$ and cost $`j\le\epsilon L`$, delete any plain selection at $`L-1`$ and all paths reaching marker $`L-1`$. Denote the resulting output by $`Z'`$. The removed paths have sources and markers at least $`L-1-2j`$. Thus changes are confined to

```math
                   [0,2j]\cup[L-1-2j,L-1].
```

Suppose $`Z'`$ misses a position at most $`2j`$. For the pair $`(U,Z')`$ any minimum-cost representation has $`\min(S'\cup D')\le2\epsilon L`$ because $`D'=I_L\setminus Z'`$. By summing (7) for these minima, its class has total weight at most

```math
                O_\lambda\big(2^{3L/2-\gamma(1-4\epsilon)L}\big).
```

For each such pair there are at most $`2^{4\epsilon L+2}`$ original outputs, each of no greater weight since deletion cannot increase minimum cost. Choosing $`4\epsilon<\gamma(1-4\epsilon)`$ gives the desired saving.

Otherwise $`Z'`$ already contains $`[0,2j]`$. Replace every marker of the deleted paths below $`L-1`$ by a plain selection there. Its new differences are all at most $`2j`$ and so change nothing in $`Z'`$. These selections restore the original output on $`[1,L-2]`$. All remaining paths lie entirely in that interval, since their smallest source is positive and their largest marker is below $`L-1`$. Shift down by one and restrict the header as in Section 4. This is an ordinary anchored representation of width $`L-2`$ of cost at most $`j`$, with the same height bound. For each restricted pair, the original header loses two bits, the original output contains zero and its last bit has two possibilities. Thus the weight of these original pairs is at most $`8W_{L-2}`$. This proves (9).

In particular the normalized sums $`2^{-3L/2}W_L`$ converge exponentially on each parity class, with a uniform error constant for fixed $`\lambda`$.
