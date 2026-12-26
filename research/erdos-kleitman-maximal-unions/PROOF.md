# Counting maximal unions of intersecting families

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. Which unions to count

On the labelled set $`[n]=\{1,\ldots,n\}`$, a family is **intersecting** if $`X\cap Y\ne\varnothing`$ for every two members, allowing $`X=Y`$. Maximality is by inclusion. Let $`M_k(n)`$ count the distinct families $`U`$ maximal among unions of $`k`$ different maximal intersecting families. A union strictly containing $`U`$ rules it out even if it uses a completely different decomposition. We take $`n,k\ge1`$.

This is our reading of question (3) following (2) in P. Erdős and D. J. Kleitman, *Extremal problems among subsets of a set*, p. 285, <https://users.renyi.hu/~p_erdos/1974-09.pdf#page=5>. Their questions (b) and (c) on p. 282 separate the minimum size from the count by size, <https://users.renyi.hu/~p_erdos/1974-09.pdf#page=2>. We give the logarithmic asymptotic for the total count at $`k=2`$ and a finite formula recording every size, including the minimum. The logarithmic precision is level (4) on p. 283, <https://users.renyi.hu/~p_erdos/1974-09.pdf#page=3>.

**Theorem 1.** Write $`W_n=\binom{n}{\lfloor n/2\rfloor}`$.

(i) As $`n`$ tends to infinity,

```math
\frac{\log_2 M_2(n)}{W_n}\longrightarrow\frac12.
\tag{1}
```

(ii) For each fixed $`k\ge3`$,

```math
\liminf_{n\to\infty}\frac{\log_2 M_k(n)}{W_n}
\ \ge\ \frac{\log_2 3}{3}\ >\ \frac12.
\tag{2}
```

The strict inequality follows from $`9>8`$. The leading term for fixed $`k\ge3`$ remains open here. We obtain neither a ratio asymptotic for $`M_2(n)`$ itself nor an asymptotic count restricted to smallest maximal unions.

**Two descriptions.** Write $`\bar X=[n]\setminus X`$. A maximal intersecting family is increasing and contains exactly one of each complementary pair. Indeed, supersets can be added, and every absent nonempty set is disjoint from some member, so its complement belongs. The full set belongs as well. Conversely, an increasing family with this complementary choice is intersecting, since disjoint members would put a set and its complement in the family. It is then maximal. We call its indicator increasing and self-dual.

A family of nonempty sets is $`k`$-colorable if its members can be colored from $`[k]`$ so that disjoint members have different colors. For $`n\ge k`$, the maximal such families are precisely those counted by $`M_k(n)`$. In one direction, choose one covering color per member of a union. In the other, extend each color class to a maximal intersecting family, drop duplicates and pad to $`k`$ distinct families using the $`n`$ stars $`\{X:i\in X\}`$. Thus every colorable family is contained in a union of the required kind. This proves the assertion about maximal elements and gives $`M_k(n)\ge1`$ in this range.

Even for the exact union property, testing one-set additions suffices. Suppose $`U\subsetneq V`$ are two such unions. Choose an inclusion-maximal $`X\in V\setminus U`$. Then $`S=U\cup\{X\}`$ is increasing, is $`k`$-colorable and meets each complementary pair. Enlarge each class of a coloring as far as possible **within** $`S`$, allowing overlap. If only one side of a complementary pair belongs to $`S`$, it meets every member of $`S`$ by upward closure, so it belongs to each enlarged class. When both sides belong, a class missing both would have members witnessing that neither side can be added. Those witnesses would be disjoint. Thus each enlarged class chooses exactly one side of every pair and is maximal intersecting on the whole cube. If there are duplicates, pad with classes from the original decomposition of $`U`$. This realizes $`S`$ using exactly $`k`$ different classes.

For two colors, maximality lets us recover one private color from the other. Sections 2 and 3 use this to save half the bits in a description. The lower bounds require choices that survive *every* recoloring. Section 4 forces lists of possible colors by a few disjoint sets. Sections 5 and 6 arrange many independent choices with two and three outcomes respectively. Section 7 gives the finite formula.

## 2. Private members and a short description of a monotone function

Take $`n\ge2`$ and any decomposition of a counted two-color union into families with indicators $`f,g`$. Let $`R`$ and $`B`$ be the points with respective values $`(1,0)`$ and $`(0,1)`$. Call them red and blue.

**Lemma 2.** The true sets of $`f`$ and $`g`$ are the upward closures of $`R`$ and $`B`$ respectively. A point is blue exactly when it is comparable by inclusion to no red point, allowing equality.

*Proof.* Every minimal true set $`X`$ of $`f`$ is red. Otherwise $`g(X)=1`$. Replace $`X`$ in the first family by $`\bar X`$. This complement is nonempty since a family of size $`2^{n-1}>1`$ cannot have $`[n]`$ as a minimal member. Every other member meets $`\bar X`$ by minimality. The new family is intersecting and still has size $`2^{n-1}`$, hence is maximal. The second family retains $`X`$, and the union gains $`\bar X`$, a contradiction. The same reasoning applies to $`g`$, proving the closure assertions.

Monotonicity makes opposite colors incomparable. A point of type $`(1,1)`$ contains a red point and a blue point. Complementation interchanges red with blue and gives both kinds of supersets for a point of type $`(0,0)`$. A red point is comparable to itself. This proves the criterion. $`\square`$

The next argument uses the idea of recording a small set of choices that remove many points, as in Sapozhenko's method described by Ilinca and Kahn at <https://arxiv.org/pdf/1202.4427#page=7>.

**Lemma 3.** For an increasing self-dual function, $`o(W_n)`$ bits suffice to specify a set $`T`$ of undecided points and all values off $`T`$, with the following properties. Put $`D=\lceil n^{3/4}\rceil`$.

- $`T`$ is closed under complementation and contains every interval between two of its points. Known ones are upward closed and known zeros downward closed.
- $`|T|\le(1+o(1))W_n`$. Each point of $`T`$ has fewer than $`D`$ strict supersets in $`T`$.

*Proof.* First specify the values outside $`\bigl||X|-n/2\bigr|\le\sqrt{n\ln n}`$. The binomial tail bound gives at most $`2^{n+1}/n^2=o(W_n)`$ such points. Propagate every value, initially and after each query, by self-duality and monotonicity until neither gives a new value. The undecided points have the first stated properties, since a known value inside an interval would decide an endpoint.

While an undecided point has at least $`D`$ undecided strict supersets, query the first such point in a fixed order. Record the **set** of queried points answered one. Each such query removes at least $`D`$ points from further consideration. The decoder repeats the rule, answering zero at all queries outside the recorded set. Writing $`N=2^n`$, the number of possible records is bounded by

```math
\sum_{j\le N/D}\binom Nj
   \le 2^{O((N/D)\log_2 D)}=2^{o(W_n)},
```

using $`N/W_n=O(\sqrt n)`$. Use the final undecided set as $`T`$.

A uniformly random maximal chain visits $`Z`$ points of $`T`$ with $`\mathbb E Z=\sum_{X\in T}\binom n{|X|}^{-1}\ge |T|/W_n`$. Conditional on visiting $`X\in T`$, the chance of also visiting a specified strict superset $`Y\in T`$ is

```math
\binom{n-|X|}{|Y|-|X|}^{-1}\le 3/n
```

for large $`n`$, since both ranks lie in the window and $`Y\ne[n]`$. Counting pairs by their lower point gives

```math
\mathbb E Z\le 1+\mathbb E\binom Z2
            \le 1+(3D/n)\mathbb E Z .
```

This proves the size bound. $`\square`$

## 3. Recording red on half the cube

Apply Lemma 3 separately to $`f,g`$, giving $`T_f,T_g`$. Within either remainder, a strict comparable pair at distance $`h`$ forces all $`2^h`$ points of its interval to be undecided. Thus $`2^h-1\lt D`$. Across the two remainders there are $`O(DW_n)`$ such pairs in total. Each pair is separated by exactly $`h`$ of the $`n`$ coordinate cuts. Some coordinate therefore separates at most

```math
O\bigl(DW_n\log_2(D+1)/n\bigr)=o(W_n)
```

pairs. Record that coordinate and the red indicator at both ends of each separated pair. The decoder knows which pairs these are.

Inside $`T_f\cup T_g`$, reserve a red bit wherever $`f`$ is not known zero and $`g`$ is not known one. The number of positions is

```math
|T_f\cap T_g|+\tfrac12|T_f\setminus T_g|
              +\tfrac12|T_g\setminus T_f|
       =\tfrac12(|T_f|+|T_g|).
```

Indeed, on each difference the known function takes opposite values on complementary pairs. Record the side of the cut with fewer reserved positions, breaking ties arbitrarily, and its reserved bits. These cost at most $`(1/2+o(1))W_n`$ bits. We now know red everywhere on this side.

To find blue at $`Y`$ on the recorded side, discard it if $`f(Y)`$ is known one or $`g(Y)`$ is known zero. Otherwise use Lemma 2, testing equality and both strict directions.

- If $`f(Y)`$ is known zero there is no red subset. If it is undecided, every red strict subset $`X`$ lies in $`T_f`$, since a known one there would already have decided $`f(Y)`$.
- If $`g(Y)`$ is known one there is no red superset. If it is undecided, every red strict superset $`X`$ lies in $`T_g`$, since a known zero there would already have decided $`g(Y)`$.

Consequently every red bit needed across the cut was recorded at a separated pair. Complementation now supplies both colors on the other side. Their upward closures recover the union. The number of possible descriptions proves the upper bound in (1).

## 4. Choices that survive recoloring

Fix $`k\ge2`$. Split $`[n]`$ into a point $`z`$, a set of $`q`$ markers and a base $`V`$ of size $`m=n-q-1`$. We fix $`q`$ as $`n`$ tends to infinity. For a marker subset $`S`$ and $`Y\subseteq V`$, write

```math
L(S,Y)=S\cup Y,\qquad R(S,Y)=\overline{S\cup Y}.
```

The left sets omit $`z`$ and the right sets contain it. The notation $`R(S,Y)`$ is independent of the earlier red family.

Give each color $`i\in[k]`$ an increasing integer height $`h_i(S)`$ on the marker cube. Here increasing allows equality. We require that in each color the distinct comparable pairs of equal height form a matching. Call such a pair $`S\subsetneq T`$ a link of that color. Define the lists

```math
I_L(S)=\arg\max_i h_i(S),\qquad I_R(T)=\arg\min_i h_i(T).
```

We use only links of a color $`i\in I_L(S)\cap I_R(T)`$. Draw each used link between the positions $`L(S)`$ and $`R(T)`$, keeping the two sides separate.

**Lemma 4.** Suppose we select disjoint groups of positions of the following kinds.

- A pair consists of one link of color $`i`$ with list $`\{i\}`$ at both ends.
- A triple consists of two links of distinct colors $`i,j`$ sharing a center on either side. The center has list $`\{i,j\}`$. Each leaf has just its link color on its list.

If there are $`p`$ pairs and $`u`$ triples, then

```math
\liminf_{n\to\infty}\frac{\log_2 M_k(n)}{W_n}
\ \ge\ \frac{p+u\log_2 3}{2^{q+1}}.
\tag{3}
```

*Proof.* Take $`t=\lceil\log_2 n\rceil`$ and disjoint blocks $`P_1,\ldots,P_k\subset V`$ of size $`t`$. Put $`H=\max_{i,S} h_i(S)`$ and

```math
r_i(S)=\lfloor m/2\rfloor+2kt\bigl(1+H-h_i(S)\bigr).
\tag{4}
```

For large $`n`$ these thresholds are above $`m/2`$ and below $`m`$. In color $`i`$ give $`L(S,Y)`$ value one above threshold, zero below, and a bit at equality. On a link $`S\subsetneq T`$ of color $`i`$, use the same bit at $`L(S,Y)`$ and $`L(T,Y)`$ when $`|Y|=r_i(S)=r_i(T)`$. The matching condition allows independent bits for different links of the same color. Fix all unused bits to zero.

These rules give an increasing indicator on the left. Indeed, along a comparison the base size can only increase and the threshold can only decrease. Two distinct comparable points both at equality must therefore use the same $`Y`$ on a link. Extend the indicator by self-duality to the right. It is increasing there by complementation. A true left set below a false right set would give two disjoint true left sets, impossible by their base sizes. Thus each color defines a maximal intersecting family.

**Choosing endpoints.** At a used link the bit selects exactly one of the disjoint sets $`L(S,Y),R(T,Y)`$. A triple has one common threshold for both links, since their colors tie at the center. For each group use every $`Y`$ at its threshold satisfying

```math
0\lt |Y\cap P_j|\lt t\qquad(1\le j\le k).
\tag{5}
```

In each pair choose either endpoint. In each triple choose both leaves, or choose the center in one of its two colors and the leaf of the other color. The link bits realize all these choices independently. Distinct groups use disjoint positions, and the position and $`Y`$ can both be read from a given endpoint. Using the same marker once on each side causes no conflict. Its incoming and outgoing links must have different colors by the matching condition.

**Forcing the lists.** For every candidate endpoint $`A`$ and every color $`j`$ outside its list, $`A`$ stays absent from color $`j`$ after adjoining any set of at most $`kt`$ base points. On the left, the threshold for $`j`$ exceeds the selected level by at least $`2kt`$. On the right, the complementary left set starts at least $`2kt`$ above the threshold for $`j`$ and stays strictly above it after deleting those points. Thus in color $`j`$ we may keep the set

```math
B_j(A)=\overline{A\ \cup\ \bigcup_{\ell\ne j}P_\ell}.
\tag{6}
```

Keep all such sets, including those for endpoints left out, together with the selected endpoints in their assigned colors. Discard everything else from the auxiliary families and then add the anchor $`P_j`$ to class $`j`$. Each retained class is still intersecting. Every selected endpoint meets each anchor by (5), and $`B_j(A)`$ contains $`P_j\setminus A\ne\varnothing`$. If classes overlap, one may choose any covering color for each set.

In every coloring of every enlargement, the disjoint anchors have distinct colors. Name these colors by the anchors. Each $`B_j(A)`$ misses all anchors other than $`P_j`$, forcing its color to be $`j`$. Since it misses $`A`$, this rules out $`j`$ at $`A`$. In a pair the two endpoints cannot coexist. In a triple, the two leaves together exclude the center. With the center and one leaf present, the leaf forces the center to take the missing leaf's color, excluding that leaf. Thus every maximal colorable extension preserves the selected uncolored pattern. Such extensions exist by finiteness and count towards $`M_k(n)`$ for $`n\ge k`$. No extension serves two different choices.

**Counting the base sets.** Each level $`r`$ used differs from $`m/2`$ by $`O(\log n)`$, with the heights and $`k`$ fixed. Multiplying the consecutive binomial ratios, each $`1+O((\log n)/m)`$, gives $`\binom mr=(1+o(1))W_m`$. For a uniform $`r`$-set, the probabilities of containing and of avoiding a given block are at most $`(r/m)^t`$ and $`(1-r/m)^t`$ respectively, by sampling without replacement. Their sum over all blocks is $`o(1)`$. So each group admits $`(1-o(1))W_m`$ independent choices of positions indexed by $`Y`$, with two or three outcomes at each. Since $`W_m/W_n\to 2^{-q-1}`$ by Stirling's formula, this proves (3). $`\square`$

## 5. Alternating links and the lower bound for two colors

Use the Greene–Kleitman symmetric chains on $`d`$ coordinates, <https://doi.org/10.1016/0097-3165(76)90079-0>. Read a marker word from left to right, matching each zero to the most recent unmatched one if available. The free digits are zeros followed by ones. No matched pair straddles a free digit, so the intervening matched blocks are balanced. Keeping these blocks and the free positions fixed, vary the free word through all strings of zeros followed by ones. These words retain precisely the prescribed matching and form a chain, going up by changing the last free zero. This partitions the cube. The endpoint ranks sum to $`d`$, so each chain contains one point of rank $`\lfloor d/2\rfloor`$. There are $`W_d`$ chains and $`2^d-W_d`$ successive links.

At each $`P\subseteq[d]`$ let $`c(P)`$ be 1 for an even number of free ones, 2 for an odd number. Put $`D_0=8(d+1)`$ and define

```math
a(P)=D_0|P|+\sum_{i\in P}i,\qquad
b(P)=
\begin{cases}
a(Q)&\text{if }Q\text{ immediately precedes }P\text{ in its chain},
\\ a(P)-D_0/2&\text{if }P\text{ is a chain bottom}.
\end{cases}
\tag{7}
```

**Lemma 5.** Give color $`c(P)`$ height $`a(P)`$ and the other of colors 1 and 2 height $`b(P)`$. Both height functions are increasing. The only equalities between distinct comparable markers are from $`P`$ to its chain successor in color $`c(P)`$. In particular, each color has a matching of equalities. The functions $`a,b`$ themselves are strictly increasing.

*Proof.* Across a cover $`X\subset T`$, the increment of $`a`$ lies in $`[D_0+1,D_0+d]`$. The gap $`a-b`$ lies in $`[D_0/2,D_0+d]`$, so the increment of $`b`$ is at least $`1-d+D_0/2>0`$. The high value at $`T`$ exceeds both values at $`X`$. If $`T`$ is a bottom, even $`b(T)>a(X)`$.

Otherwise write $`X=T\setminus\{i\}`$ and let $`P=T\setminus\{j\}`$ be the predecessor, so $`j`$ is the first free one of $`T`$. The low color at $`T`$ is $`c(P)`$. For $`i=j`$ this color ties across the link. For $`i>j`$ we have $`a(X)\lt a(P)=b(T)`$ by the index sum.

For $`i\lt j`$, the number of free ones is unchanged by the deletion. Indeed it equals the maximum excess of ones over zeros in a suffix, including the empty suffix. Each matched one in a suffix has its zero there, and the suffix starting at $`j`$ attains the maximum. The deletion cannot increase any excess and leaves that suffix intact. Thus $`c(X)=c(T)`$, so the low color at $`T`$ has value $`b(X)\lt b(T)`$ at $`X`$. This proves the claim on covers. Successive chain links alternate colors, hence ties of one color never meet and cannot extend over longer intervals. $`\square`$

For $`k=2`$ take $`q=d`$. Each successive link gives a pair in Lemma 4, with its color uniquely highest at the lower marker and uniquely lowest at the upper marker. A marker can be used once on each side. Thus

```math
\liminf_{n\to\infty}\frac{\log_2 M_2(n)}{W_n}
 \ge \frac{2^d-W_d}{2^{d+1}} .
```

Letting $`d\to\infty`$ proves the other half of (1).

## 6. Three choices for every three positions

Fix $`k\ge3`$ and add $`s`$ pairs of marker coordinates to the $`d`$ coordinates of Section 5, so $`q=d+2s`$. A marker is now a point $`P`$ in the original cube together with a word of $`s`$ pairs. Write $`u_1,u_2`$ for the heights of Lemma 5 at $`P`$, with $`a=a(P)`$ and $`b=b(P)`$. The objective is to use each vertical chain link twice, once with its lower end as center and once with its upper end as center, in different columns.

When no pairs remain use $`|P|`$ in every color. Otherwise group the markers by their first pair. For three of the four columns take the following heights for the first three colors, before adding a common shift.

```math
\begin{array}{c|ccc}
 &1&2&3\\ \hline
 A=00 & u_1 & u_2 & a
 \\ C=01 & K+b & (K+b+a)/2 & a
 \\ B=11 & K+b & K+u_1 & K+u_2
\end{array}
\tag{8}
```

In each row give all further colors the midpoint of the extreme heights. Add to all entries the number of ones in the remaining pairs. Take the integer $`K`$ large enough that the whole range of $`A`$ lies strictly below that of $`B`$, allowing for all $`P`$ and shifts. In column $`10`$ use the construction on the remaining pairs, applying one increasing affine map with positive rational slope and rational intercept to place its entire finite range strictly in this gap. After completing the recursion, multiply all heights by a common positive denominator.

**Checking the links.** Column $`10`$ is incomparable with $`C`$ in the first pair and lies strictly between $`A`$ and $`B`$ in every color. Within each displayed column, increasing a tail bit strictly increases all heights. Vertically, as $`P`$ increases by a cover, the only ties occur on successive chain links $`P\to Q`$. They are in color $`c(P)`$ in $`A`$ and $`c(P)+1`$ in $`B`$, by Lemma 5. All entries of $`C`$ increase strictly because $`a,b`$ do.

Across $`A\to C`$ just color 3 ties. Across $`C\to B`$ just color 1 ties. Indeed $`a\lt (K+b+a)/2\lt K+b`$. The minimum and maximum, before the common shift, are successively $`(b,a)`$, $`(a,K+b)`$ and $`(K+b,K+a)`$. Thus each extra color increases strictly at both steps. Horizontal ties use no vertical tie color at either end. The horizontal ties meeting in $`C`$ have distinct colors. Together with the recursive construction this proves that the heights are increasing and the equalities in each color form a matching, since a longer comparable equality would require consecutive equalities of that color.

**The triples.** Fix the tail, and write $`A(P)`$ and similarly $`B(P),C(P)`$ for the corresponding markers. For each vertical chain link $`P\to Q`$ take two triples.

- The left center $`L(A(P))`$ has list $`\{c(P),3\}`$. Its right leaves $`R(A(Q))`$ and $`R(C(P))`$ have singleton lists $`\{c(P)\}`$ and $`\{3\}`$.
- The right center $`R(B(Q))`$ has list $`\{c(P)+1,1\}`$. Its left leaves $`L(B(P))`$ and $`L(C(Q))`$ have singleton lists $`\{c(P)+1\}`$ and $`\{1\}`$.

These are the maxima on the left and minima on the right in (8), using $`c(Q)\ne c(P)`$. Each marker has at most one successor and at most one predecessor. In $`A`$ and $`B`$ we use lower ends on the left and upper ends on the right, and in $`C`$ we use lower ends on the right and upper ends on the left. Thus no position is used twice. Recursion adds only positions with first pair $`10`$.

The first pair other than $`10`$ can be in any place $`j=1,\ldots,s`$, leaving $`4^{s-j}`$ tails. The total number $`u`$ of triples satisfies

```math
\frac{u}{2^q}
 =\frac{2(2^d-W_d)}{2^d4^s}\sum_{j=1}^s4^{s-j}
 =\frac23(1-4^{-s})(1-W_d/2^d).
```

Apply (3) with $`p=0`$ and these fixed $`d,s`$. Letting both grow after taking the lower limit in $`n`$ proves (2), completing Theorem 1. $`\square`$

## 7. Exact counts by size

Let $`\mathcal D`$ be the lattice of increasing families of subsets of $`[n]`$, including the empty family. For an array $`a`$ on this lattice use the two zeta transforms

```math
(Za)(U)=\sum_{V\subseteq U}a(V),\qquad
(Z^*a)(U)=\sum_{V\supseteq U}a(V),
\qquad U,V\in\mathcal D .
```

Let $`s(U)`$ indicate that $`U`$ contains exactly one side of each complementary pair. Form the arrays

```math
F(U)=\binom{(Zs)(U)}k,\qquad b=Z^{-1}F,\qquad c=Z^* b,
```

taking the binomial coefficient to be zero when the upper entry is less than $`k`$.

**Theorem 6.** For all $`n,k\ge1`$ the polynomial

```math
P_{n,k}(x)=\sum_{U\in\mathcal D}
       \mathbf 1_{\{b(U)=c(U)>0\}}\ x^{|U|}
\tag{9}
```

has coefficient of $`x^r`$ equal to the number of maximal unions of size $`r`$. In particular $`M_k(n)=P_{n,k}(1)`$. For a nonzero polynomial the least occurring degree gives the smallest size from question (2) and its coefficient counts the minimizers.

*Proof.* By Section 1, $`Zs`$ counts the maximal intersecting families contained in the argument. Thus $`F(U)`$ counts unordered selections of $`k`$ distinct such families inside $`U`$. Each selection has one union, itself increasing. Grouping by this union shows that $`b(U)`$ counts selections with union exactly $`U`$, since $`Z`$ is triangular with ones on the diagonal in a linear extension. Consequently $`c(U)-b(U)`$ counts selections whose union strictly contains $`U`$. The positive equality in (9) counts each maximal union once regardless of multiplicity. $`\square`$

One size already accounts for the logarithmic bounds of Theorem 1. If $`C_{n,k}`$ is the largest coefficient of (9), then

```math
2^{-n}M_k(n)\le C_{n,k}\le M_k(n),
```

since the empty set cannot occur in a union and there are at most $`2^n`$ possible sizes. The logarithms therefore differ by at most $`n=o(W_n)`$ when $`M_k(n)>0`$. This does not locate the most frequent size.

For another expression let $`\min U`$ denote the set of inclusion-minimal members. An increasing subfamily of $`U`$ equals $`U`$ if it contains all these members. Inclusion-exclusion therefore gives

```math
b(U)=\sum_{J\subseteq\min U}(-1)^{|J|}F(U\setminus J).
```

**Evaluation.** For fast lattice transforms see Björklund et al., <https://doi.org/10.1145/2629429>. Here we can implement $`Z`$ by processing the $`N=2^n`$ cube points $`X`$ in a fixed order with strict supersets first. At step $`X`$, for each $`U`$ with $`X\in\min U`$, add the entry at $`U\setminus\{X\}`$ to that at $`U`$. For every $`V\subseteq U`$ in the lattice, its contribution reaches $`U`$ once along the unique path adding the members of $`U\setminus V`$ in that order. Every intermediate family is increasing. Reversing the steps with subtraction computes $`Z^{-1}`$. Reversing them and transposing the additions computes $`Z^*`$.

For $`1\le k\le n`$ this takes $`|\mathcal D|`$ times a polynomial in $`N`$ bit operations. Enumerate increasing families by deciding the $`N`$ bits in the same order, permitting a one only if all strict supersets were included. Each prefix extends by zeros. Sorting these strings permits binary search for the neighbors above. The entries of $`F`$ are at most $`|\mathcal D|^n`$, with $`|\mathcal D|\le2^N`$. Each transform step increases the maximum bit length by at most one, since no source is also a target in a step. For $`k>n`$, compare $`k`$ with the total $`(Zs)(2^{[n]})`$. Above that total the polynomial is zero. Otherwise the stars and extra distinct classes realize all nonempty sets, giving $`P_{n,k}(x)=x^{2^n-1}`$.

Finally $`\log_2|\mathcal D|=(1+o(1))W_n`$. For the upper bound apply the query argument of Lemma 3 to any increasing function, omitting self-duality. The same upward queries suffice, since the chain estimate uses only strict supersets. Record the remaining $`(1+o(1))W_n`$ bits directly. Arbitrary choices on the middle level, with all higher levels included and lower levels excluded, give the reverse bound. Thus the evaluation for $`1\le k\le n`$ takes $`2^{(1+o(1))W_n}`$ bit operations. The resulting general upper bound $`M_k(n)\le|\mathcal D|`$ still leaves a gap above (2).
