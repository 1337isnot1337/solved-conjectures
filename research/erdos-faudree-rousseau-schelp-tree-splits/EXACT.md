# The least tree order with a gap in the split sizes

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The inverse problem

Which part sizes can occur when we delete $`h`$ vertices of a tree and partition the rest into two sets with no edges between them? The first tree order at which even one size can fail is $`(2h-1/6)3^h-1/2`$ for all sufficiently large $`h`$. We determine the corresponding order for a gap of any width and describe all trees attaining it.

A split of a tree or forest $`T`$ of order $`n`$ at budget $`0\le h\le n`$ is a partition $`(A,B,R)`$ of its vertices with $`|R|=h`$ and no edge from $`A`$ to $`B`$. Write $`F_h(T)`$ for the set of possible sizes $`|A|`$. A **gap** of width $`w`$ is any interval of $`w\ge1`$ consecutive integers in $`[0,n-h]\setminus F_h(T)`$. It need not be maximal. The endpoints $`0,n-h`$ always occur, and exchanging the sides reflects sizes about $`(n-h)/2`$. All intervals below are integer intervals.

For $`0<s<n-h`$, attaining $`s`$ means that the complement contains $`K_{s,n-h-s}`$ as a subgraph. Problem 2 of Erdős, Faudree, Rousseau and Schelp [1] asks for the largest total for which every positive split occurs for every tree of a given **exact order**. Here we minimize the order at which gaps occur. Write $`N_h(w)`$ for the minimum for one gap.

**Theorem D (least order and equality trees).** There are absolute constants $`C>0`$ and $`B_*\ge3C`$ such that the following holds for integers

```math
 h\ge3,\qquad w\ge1,\qquad B_0=2h+w\ge B_*,
 \qquad 0\le D\le B_0/3-C.
```

The least order of a tree with two width-$`w`$ gaps at budget $`h`$ whose starts differ by $`D`$ is

```math
 P_h(b)=\left(b-\frac76\right)3^h-\frac12,
 \qquad b=B_0+D.
 \tag{1}
```

The gaps may overlap or coincide. In particular $`N_h(w)=P_h(2h+w)`$.

The trees attaining (1) are precisely the following. Take a complete rooted ternary tree of depth $`h-1`$, counting the root at depth zero. At each leaf $`x`$ attach two children. One is the root of a tree of order $`b-3`$. The other is a vertex $`y`$ with two children rooting trees of orders $`b-2`$ and $`b-1`$. These three rooted trees can be chosen arbitrarily and independently at every leaf. Each resulting tree has a gap of width $`w+D`$ centered at $`(n-h)/2`$.

Joining components of a forest by edges preserves gaps. Thus the same least order applies to forests. The classification in Theorem D concerns trees.

**Corollary E (spacing under an order cap).** There is an absolute constant $`C'>0`$ with the following property. Let $`h\ge3`$ and $`w\ge1`$ be integers with $`B_0=2h+w\ge B_*`$. For an integer cap $`0\le m\le(4B_0/3-C')3^h`$, put

```math
 t=\left\lfloor\frac{m+1/2}{3^h}-B_0+\frac76\right\rfloor .
```

For each integer $`d\ge1`$, the largest number of starts of width-$`w`$ gaps at pairwise distances at least $`d`$ in a single forest of order between $`h`$ and $`m`$ is

```math
 \max\{0,1+\lfloor t/d\rfloor\}.
 \tag{2}
```

Use zero if no order is feasible. In the notation of [4, Theorem A (missing sizes)], taking $`w=d=1`$ gives $`H_h(2h3^h)=1`$ for all sufficiently large $`h`$. More generally, at an integer cap $`m=(2h+u)3^h`$ in this range with $`u\ge0`$, the value is $`\lfloor u+7/6+1/(2\cdot3^h)\rfloor`$. For a nonintegral cap use its floor in (2).

The constants are implicit. The upper bound in (2) applies to each forest separately. The example attaining it can have order below the cap.

The proof starts from the bounded-error estimate for two gaps in [3]. At each split of a nearly extremal tree we pass just the two outer intervals to a large branch, recording an extra exclusion at each end that depends on the side of its attachment. A departure from an equal three-way split costs at least one integer unit in this calculation. The last two deletions determine the constant $`7/6`$ and the shape of the grafts.

## 2. The construction

We use the ternary method of Bollobás, Chung and Graham [2]. The two vertices $`x,y`$ in each graft control what one or two deletions near the bottom can contribute.

For this section only, let $`h\ge3`$ and let $`p\ge1`$ be the required width, with no largeness condition. Put $`b=2h+p`$, $`k=h-1`$ and $`Q=3b-4`$. Each tree rooted at a depth-$`k`$ vertex $`x`$ in Theorem D has order $`Q`$, including $`x`$. The whole tree has order

```math
 n=(Q+1/2)3^k-1/2=P_h(b).
```

We show that every split at budget $`h`$ satisfies $`\bigl||A|-|B|\bigr|\ge p+1`$. Indeed $`n-h\equiv Q+k-h\equiv p-1\pmod 2`$, so the imbalances $`-p+1,-p+3,\ldots,p-1`$ then give the desired central gap.

Give the two sides signs $`+1,-1`$. Each deleted vertex inherits its parent's sign, with a free choice at a deleted root. Exchange signs if necessary to start with $`+1`$. A sign change along an edge is possible only below a deleted vertex. At a deletion of extended sign $`\sigma`$, let $`U`$ be the sum of the full orders of the child subtrees changing sign at that edge. The signed imbalance equals

```math
 n-\sum_{\text{deletions}}\sigma(1+2U).
```

In fact a sign change contributes $`-2\sigma`$ on every vertex below the edge. These changes telescope along each root path, after which we subtract the extended sign of each deleted vertex once. This accounts for nested deletions.

Let $`t`$ deletions have depth at least $`k`$, and let $`m=h-t`$ be the number above them. At an upper deletion with children at depth $`j`$, each child subtree has order $`(Q+1/2)3^{k-j}-1/2`$. Write $`c\in\{0,1,2,3\}`$ for the number changing sign. Before the $`t`$ lower contributions are subtracted the value is

```math
 P=(Q+1/2)Z-1/2+E,\qquad
 Z=3^k-2\sum_{\text{upper}}\sigma c\,3^{k-j},
 \qquad E=\sum_{\text{upper}}\sigma(c-1).
 \tag{3}
```

Here $`Z`$ is odd, $`|E|\le2m`$ and $`|Z|\ge3^{t-1}`$. For the last bound, a sum of at most $`m`$ terms $`\pm c\,3^{-j}`$ has distance at least $`1/(2\cdot3^m)`$ from every half-integer of the form $`a+1/2`$ with $`a`$ integral. Replace a digit of magnitude three by a unit one place higher. Combine two digits at the same place into one of magnitude at most two and, if needed, a unit carry. Discard zeros and integer parts. The sum of the positive depths decreases at every reduction. At distinct places, if the first fractional place is empty, the absolute sum is at most $`\sum_{j\ge2}2\cdot3^{-j}=1/3`$, enough for $`m\ge1`$. Otherwise multiply by three and remove the first digit, leaving a half-integer target with one fewer term. Induction from $`m=0`$ proves the distance bound. Multiply by $`2\cdot3^k`$ in (3).

Each lower contribution has magnitude at most $`2Q-1`$. For $`|Z|\ge2t+1`$ we obtain

```math
 |P|-t(2Q-1)\ge Q-2h\ge p+1.
```

This covers $`t=0`$ and $`t\ge3`$. By oddness only $`(t,|Z|)=(1,1),(2,3)`$ remain. In either case some upper deletion has $`\sigma=+1`$ and $`c\ge1`$, since $`3^k>3`$. Thus $`E\ge-2m+2`$. For $`Z<0`$ we also have $`E\le2m-1`$. Otherwise every upper deletion would have $`\sigma=+1,c=3`$. This excludes $`Z=-1`$ modulo three. At $`Z=-3`$ it would give

```math
 \sum_{\text{upper}}3^{k-j}=(3^{k-1}+1)/2.
```

The right side has ternary digit sum $`k`$, with units digit two and $`k-2`$ ones. The left side has digit sum at most $`m=k-1`$.

Substitution in (3) now gives

```math
 \begin{array}{c|c|c}
 (t,|Z|)&\text{lower bound for }|P|&\text{upper bound for }|P|\\ \hline
 (1,1)&Q-2m+2=2b+p&Q+2m=4b-p-6
 \\ (2,3)&3Q+1-2m+2=8b+p-5&3Q+1+2m=10b-p-15 .
 \end{array}
```

At a lower deletion either $`U\le b-1`$ or $`U\in\{2b-3,2b-2,3b-5\}`$. The three large values come from switching both children at $`y`$, just the child $`y`$ at $`x`$, or both children at $`x`$. Thus a single contribution has magnitude at most $`2b-1`$ or belongs in magnitude to $`\{4b-5,4b-3,6b-9\}`$. The sum of two has magnitude at most $`8b-6`$ or at least $`10b-14`$. Indeed opposite signs give the first bound, as do two terms of magnitude at most $`4b-3`$. With a term of magnitude $`6b-9`$ and identical signs the other magnitude is at most $`2b-1`$ or at least $`4b-5`$. In both rows the distance from the displayed range is at least $`p+1`$. This proves the assertion. Setting $`p=w+D`$ gives the upper bound in Theorem D. ∎

## 3. Two intervals and the three large branches

For the converse we use **Theorem 1 (order and separation of gaps)** of [3]. In a tree of order $`M`$ at budget $`i\ge0`$, two gaps of width $`\ell`$ at start distance $`d`$ imply, for an absolute $`C_0`$,

```math
 \lambda=\frac{M+1/2}{3^i}
 \ \ge\ 2i+\ell+\min\{d,(2i+\ell)/3\}-C_0 .
 \tag{4}
```

Theorem 1 uses $`M/3^i`$ on the left. The **Paired estimate** [4, §2, (3)] also implies (4), using $`\ell-1`$ unit pairs for an interval of score $`\ell`$ and $`(M-6)/3^i`$ on the left. At budget zero the span alone gives $`M\ge\ell+d+1`$. Equation (4) is the only bound we take as an input. We give the needed branch arguments from [3, Lemma 5 (splitting), Lemma 6 (a preliminary bound and the ends) and Lemma 8 (separating jumps and grouping)] below.

### Testing a union of branches

The branches at a vertex $`v`$ are the components left by deleting $`v`$. For a gap $`[a,c]`$ at budget $`i\ge1`$, the order $`u`$ of any union of branches at $`v`$ satisfies

```math
 u\lt a\quad\text{or}\quad u\ge c+i.
 \tag{5}
```

Indeed deleting $`v`$, assigning the union to $`A`$ and trimming $`i-1`$ more vertices gives every size from $`\max(0,u-i+1)`$ to $`\min(u,M-i)`$. Call the two cases of (5) losing and winning. A branch $`H`$ is pivotal if some losing union of other branches, its predecessor of order $`p`$, wins on adding $`H`$. In arithmetic we use branch names also for their orders. Giving this predecessor to $`A`$ and deleting $`v`$ puts the gap $`[a-p,c-p]`$ in $`H`$ at budget $`i-1`$. Both endpoints are strictly interior since $`p<a`$ and $`p+H\ge c+i`$.

For a rooted tree in which a strictly interior interval is excluded only when the root is outside $`A`$, the same test applies to unions of child subtrees. All exterior vertices can go to $`B`$ or be trimmed. Choose a deepest vertex with descendant subtree of order at least $`c+i`$, counting the vertex itself. Its children lose individually and win together, since their orders sum to at least $`c+i-1\ge a`$. A minimal winning collection gives at least two pivotal children. Each has order less than $`a`$ and inherits an **unconditional** gap in the same way.

In the unconditional case either there are four pairwise disjoint pivotal subtrees or there is a unique centroid where winning means including at least two of the three largest branches. Here a centroid is a vertex whose branches have order at most half the tree order. To see the alternative, reflect first so $`a+c\le M-i`$. If both sides of some edge have order at least $`c+i`$, perform the deepest-vertex test on each side rooted at the endpoint there. Otherwise direct each vertex toward a winning branch if it has one. Two such branches at one vertex, or opposite arrows on an edge, would give the excluded edge. At a sink every branch loses and all but any one win since $`M-a\ge c+i`$. Nonpivotal branches can be toggled freely. Thus at least three branches are pivotal, and if just three are pivotal the decision is majority on those three. Each is strictly larger than every nonpivotal branch, since replacing a member of a winning pair by a nonpivotal branch makes it lose. Every branch is smaller than $`M/2`$, proving uniqueness of the centroid. Complementing unions among the $`M-1`$ vertices off the test vertex exchanges winning and losing for reflected gaps. This preserves pivotality and the majority rule. In particular two majority rules on the same tree have the same centroid and triple.

### Local estimates

Write the two intervals as

```math
 I=[a,a+\ell-1],\qquad J=[c-\ell+1,c],\qquad
 g=c-a+1,\qquad d=g-\ell\ge0 .
```

Keep both intervals even when they overlap. For a set $`S`$, write $`S+t=\{s+t:s\in S\}`$. We first work along any sequence of trees with these gaps, $`i\ge1`$ and

```math
 (2i+\ell)/3-d\longrightarrow\infty,\qquad
 \lambda\le 2i+g+K
 \tag{6}
```

for a fixed absolute $`K`$. By (4), $`\lambda=2i+g+O(1)`$. Among the original and reflected intervals the two farthest starts differ by $`d+|M-i-a-c|`$. Applying (4) again gives

```math
 |M-i-a-c|=O(1).
 \tag{7}
```

Indeed the second entry in the minimum exceeds $`d`$ by a quantity tending to infinity. In particular $`M\to\infty`$ and $`i=o(M)`$.

Four disjoint pivots for either interval would give $`\lambda\ge4(2i+\ell-2)/3-O(1)`$ by (4) on their inherited gaps. This contradicts (6). Thus both tests use majority at the same centroid $`v`$. Call its three largest branches large, and the others minor. Write $`N`$ for the total minor order.

Each large branch inherits both intervals with the same translation by using another large branch as predecessor. Its normalized order at budget $`i-1`$ is at least $`2i+g-O(1)`$ by (4). Their three normalized orders sum to $`3\lambda-N/3^{i-1}`$, so each is also at most $`2i+g+O(1)`$. Now take the middle branch, using the largest branch and all minors as predecessor for $`I`$ and the smallest branch alone for $`J`$. The new separation is $`d`$ plus the difference of the largest and smallest orders plus $`N`$. Applying (4) with the same diverging margin, reduced by $`2/3`$, bounds this entire increment by $`O(1)`$. Consequently

```math
 N=O(1),\qquad H=M/3+O(1)\quad\text{for each large branch }H.
 \tag{8}
```

The errors in (7) and (8) count vertices. Transferring both intervals with a common predecessor preserves (6) with a bounded change in $`K`$. Thus these estimates can be repeated to any fixed depth while the budget stays positive, and the normalized order estimate also holds in the final children at budget zero.

## 4. What an attachment excludes

The **attachment** of a branch is its vertex adjacent to the vertex where the branch was cut off. We need a restriction at budget one, even when the present budget is large.

**Attachment lemma.** Under (6) with $`i\ge3`$, for all sufficiently late members of the sequence, every large branch $`H`$ with attachment $`z`$ satisfies

```math
 \text{no split of }H\text{ at budget one with }z\notin A
 \text{ has }\quad 0.735\le |A|/H\le0.93 .
 \tag{9}
```

*Proof.* Suppose such splits exist along a subsequence. Put $`v`$ in $`B`$. In a second large branch delete its centroid and take on $`A`$ two of its large branches avoiding its attachment. Put all unused vertices in $`B`$. With the proposed split of $`H`$ this gives a size $`s_0`$ at cost two. By (8), $`s_0/M`$ lies between $`0.735/3+2/9+o(1)`$ and $`0.93/3+2/9+o(1)`$. In particular

```math
 |s_0/M-1/2|<0.034 .
```

Put $`k=i-2\ge1`$. Trimming gives $`[s_0-k,s_0]`$ at budget $`i`$. For a gap interval $`S`$ above this band the interval $`S-s_0`$ is excluded at budget $`k`$ in the unused third branch with its attachment outside $`A`$. For $`S`$ below the band use one of the two detached components just put on $`A`$. There the excluded sizes at budget $`k`$ are

```math
 s_0-k-S=\{s_0-k-s:s\in S\},
```

measured on side $`B`$, since the $`k`$ deletions also decrease the original size on $`A`$. This exclusion is unconditional, so we can impose the analogous root condition after exchanging the sides. The two available orders are $`M/3+O(1)`$ and $`M/9+O(1)`$, respectively.

If $`I,J`$ overlap or are adjacent, use $`S=[a,c]`$. All residual sizes are positive. By (7) the first residual size is at most $`0.034M+o(M)`$ and the last is at most $`(0.034+1/54)M+o(M)`$, since $`g\le M/3^i+O(1)`$ and $`i\ge3`$. Hence the residual interval is strictly interior. The rooted test in §3 gives a pivot smaller than its first size and carrying width $`g`$ at budget $`i-3`$. By (4) its order is at least

```math
 (2i+g-6-C_0)3^{i-3}-1/2=M/27+O(3^{i-3})=M/27+o(M).
```

This is impossible since $`0.034<1/27`$. The estimate includes $`i=3`$, when the pivot has budget zero.

If $`d>\ell`$, (6) forces $`i\to\infty`$ and $`g=o(M)`$. Both residual intervals are again strictly interior. Pass to a subsequence where $`s_0/M`$ converges. If the limit is $`1/2`$, one residual interval gives a pivot of order $`o(M)`$. But (4) for width $`\ell`$ alone gives order $`\Omega(M)`$, since $`2i+g\le4(2i+\ell)/3`$.

Otherwise both original intervals are on the same side of the band. The two residual intervals have start difference $`d`$ and all downward tests agree on them. Indeed, if a child union of order $`u`$ won for the earlier interval $`[a',c']`$ and lost for the later, then $`c'+k\le u<a'+d`$. The forest of this union omits $`[a',c']`$ unconditionally at budget $`k-1`$. A realization would extend by deleting the test vertex and assigning the rest to the opposite side. Join the forest to a tree and reflect the gap. Its first size is $`u-(k-1)-c'`$. By the rooted test this exceeds the order of a pivot carrying width $`\ell`$ at budget $`k-2`$, which by (4) is $`\Omega(M)`$. This is impossible since $`u-c'\le d=o(M)`$.

Thus a pivotal child for the earlier interval inherits both residual intervals using the same predecessor. Its order is at least $`(2i+g-6-C_0)3^{i-3}-1/2`$ by (4) and (6). Again this is at least $`M/27-o(M)`$, whereas the first residual size is at most $`0.034M+o(M)`$. This proves (9). ∎

## 5. Moving one deletion

In addition to (6) we will have a marked vertex $`z`$ of the current tree satisfying (9) for this tree, with $`M`$ in place of $`H`$. A positive integer $`Q`$ specifies two conditional exclusions at budget $`i`$,

```math
 \begin{aligned}
 I-Q &\text{ is excluded if }z\notin B,
 \\ J+Q &\text{ is excluded if }z\notin A .
 \end{aligned}
 \tag{10}
```

A deleted mark permits both conditions. The original $`I,J`$ are still excluded unconditionally. We allow $`Q`$ to exceed three. The intermediate translates in (10) might be attainable.

Suppose $`i\ge2`$ and $`z`$ belongs to a large branch $`X`$ at $`v`$. Write $`x`$ for its attachment. Our aim is to keep $`v`$ and delete a vertex of $`X`$ instead.

**One deletion in the marked branch.** We can delete one vertex of $`X`$ and color its remaining components compatibly with the edge $`vx`$, leaving $`r`$ vertices of the color of $`v`$ and all other survivors in $`X`$ of the opposite color, where

```math
 \begin{gathered}
 r\ge2\quad\text{or}\quad
 (r=1\ \text{and }z\text{ is deleted or has the color of }v),
 \\ r\le (1/9+o(1))X\quad(i\ge3),\qquad r\le0.22X\quad(i=2).
 \end{gathered}
 \tag{11}
```

*Proof.* If $`x`$ is not a leaf in $`X`$, let $`y=x`$ and $`K_x=\varnothing`$. Otherwise take its neighbor $`y`$ in $`X`$ and $`K_x=\{x\}`$. If $`z\in K_x`$, delete $`y`$ and use $`K_x`$ alone in the color of $`v`$.

In all other cases consider deleting $`y`$ and putting everything outside $`X`$ on $`A`$. For any union $`U`$ of components of $`X-y`$ disjoint from $`K_x`$, put $`U\cup K_x`$ on $`A`$ within $`X`$ if $`z\notin U`$. If $`z\in U`$, use the complement of $`U`$ in $`X-y`$ instead. Both options respect $`vx`$ and keep $`z`$ outside $`A`$. If $`0.215\le |U|/X\le0.785`$, either choice would give a fraction on $`A`$ between $`2.215/3+o(1)`$ and $`2.785/3+o(1)`$, strictly inside the range forbidden by (9).

In particular $`y`$ cannot be the centroid of $`X`$, since one large branch there avoiding $`K_x`$ would work as $`U`$. Call the components of $`X-y`$ away from that centroid outward. They total at most $`X/3+O(1)`$ by (8). Removing $`K_x`$ from their union loses at most one vertex, so the preceding test bounds their total by $`0.22X`$ for large orders.

For $`i\ge3`$, let $`V`$ be the branch at the centroid of $`X`$ containing $`y`$. If $`V`$ is minor the outward total is bounded. Otherwise its three large branches at its own centroid each have order $`X/9+O(1)`$ by (8). If $`y`$ were this centroid, two would be outward, contradicting $`2/9>0.22`$. If $`y`$ is elsewhere in $`V`$, the component of $`V-y`$ containing that centroid includes at least two such branches. It must be in the component toward the centroid of $`X`$. Hence the outward vertices all lie in the one branch at the centroid of $`V`$ containing $`y`$, of order at most $`X/9+O(1)`$.

There is at least one outward vertex since $`y`$ has degree at least two in $`X`$. If there are at least two, delete $`y`$ and give all outward vertices the color of $`v`$. If there is just one, delete the neighbor of $`y`$ toward the centroid of $`X`$ and give the two-vertex component containing $`y`$ that color. In each case $`x`$ is deleted or has the required color. ∎

### The resulting displacement is bounded

Write $`H,Y`$ for the other large branches, $`e=Y-X`$ and $`I_0=I-Y-N,\ J_0=J-Y-N`$. Both $`I_0,J_0`$ are gaps in $`H`$ at budget $`i-1`$, by deleting $`v`$. Mark the attachment of $`H`$. Keeping $`v`$, we get the additional exclusions

```math
 I_0-u\quad\text{if the new mark is outside }B,\qquad
 J_0+N+e+u\quad\text{if it is outside }A,
 \tag{12}
```

where

```math
 u=\begin{cases}
  1+r+Q &\text{if }z\text{ is deleted or has the color of }v,
  \\ 1+r &\text{otherwise}.
 \end{cases}
```

In fact take $`v,Y`$ and all minors on $`A`$ and use (11) in $`X`$. The exterior contributes $`Y+N+1+r`$ to $`A`$. Use $`I-Q`$ in the first case and $`I`$ in the second. Reverse the exterior colors, contributing $`X-1-r`$ to $`A`$, and use $`J+Q`$ or $`J`$ respectively. The same $`u`$ works at both ends, and (11) gives $`u\ge3`$.

We claim $`u=O(1)`$ whenever $`Q=o(M)`$, with $`I=J`$ required here if $`i=2`$. At the centroid of $`H`$ take as predecessor a large branch containing its attachment if possible, otherwise any large branch, and add all minors there. Write $`p`$ for the predecessor order and choose a different large branch $`V`$ to receive the gaps. Deleting the centroid and using this predecessor puts the attachment in $`A`$ or deletes it. The size $`p=H/3+O(1)`$ itself is attainable under this condition by trimming the remaining $`i-2`$ vertices on the other side.

The upper end of $`I_0-u`$ is greater than $`p`$. Indeed for $`i\ge3`$ the upper end of $`I_0`$ is at least $`H/2-o(H)`$ by (7) in $`H`$ if the intervals touch or overlap. Otherwise $`i\to\infty`$ and their entire span is $`o(H)`$, giving the same estimate. After the shift we still have at least $`(1/2-1/9-o(1))H`$ by (11). At $`i=2`$, $`I_0=J_0`$ has width $`H/3+O(1)`$ by (6) and (4) in $`H`$, so we retain at least $`(2/3-0.22-o(1))H`$.

The interval $`I_0-u`$ cannot contain $`p`$ by (12). Thus it lies wholly above $`p`$. Its upper end after subtracting $`p`$ fits inside $`V`$ by the unshifted majority transfer. Hence $`I_0-u-p`$ and $`J_0-p`$ are unconditional gaps in $`V`$ at budget $`i-2`$, with separation $`d+u`$. The normalized order of $`V`$ is $`2i+g+O(1)`$ by §3. Applying (4) with the diverging margin in (6) bounds $`u`$ by an absolute constant. The hypothesis $`Q=o(M)`$ was used only for the strict comparison with $`p`$. This proves the claim.

## 6. Descending to budget two

To prove the lower bound and necessity in Theorem D it suffices to consider any sequence with

```math
 B_0\longrightarrow\infty,\qquad B_0/3-D\longrightarrow\infty,
 \qquad n\le P_h(B_0+D).
 \tag{13}
```

We will show that for all sufficiently late members equality holds and the tree has the stated form. Failure for every pair of absolute cutoffs would give a sequence of exceptions by making both lower cutoffs tend to infinity.

Start with $`i=h,\ M=n,\ \ell=w,\ d=D`$, using the two given intervals. Initially there is no mark and we put $`Q=\beta=0`$. After each step the mark is the attachment in the chosen branch, satisfies (9) by §4 and has the two conditional exclusions (10). In a marked tree set $`\beta=1+\min(3,Q)`$. Put

```math
 T=2i+g+\beta,\qquad \lambda=(M+1/2)/3^i .
```

Initially $`T=B_0+D`$ and $`\lambda\le T-7/6`$. We record the actual displacement $`Q`$ even though only its first three units enter $`T`$. A step chooses a large branch $`H`$ at $`v`$ and reduces $`i\ge3`$ to $`i-1`$. Primes denote the next values. Write $`G=T'-T`$.

### The exterior choices

First suppose (6) holds with $`K=4`$ and $`Q`$ is bounded. We justify these assumptions for the whole descent below. The intervals transferred with a common predecessor are strictly interior. All changes by bounded amounts below are also interior. Indeed (7) centers the transferred span to within $`O(1)`$, and at the new budget $`i-1\ge2`$ it has length at most $`H/9+O(1)`$.

The following operation gives one further unit at either end. With $`v`$ deleted, take one other large branch on $`A`$, the remaining one on $`B`$, and all minors together. For a lower shift keep $`v`$ and the minors on $`A`$ and delete the attachment of the branch on $`B`$. The exterior $`A`$ count rises by one. This works when the new mark is outside $`B`$. For an upper shift keep $`v`$ and the minors on $`B`$ and delete the attachment of the branch on $`A`$, decreasing the exterior count by one. This requires the new mark outside $`A`$. In using an old conditional exclusion we choose the exterior so its condition holds both before and after this change.

**No mark, or a mark at the centroid or in a minor branch.** Choose the middle large branch $`H`$, writing the others as $`X\le H\le Y`$. The new left and right intervals, for now of length $`\ell`$, are

```math
 I-Q-Y-N,\qquad J+Q-X,\qquad Q'=1 .
 \tag{14}
```

For the first put $`Y`$ and the minors on $`A`$ and for the second just $`X`$ on $`A`$, deleting $`v`$ in both cases. The preceding operation supplies the conditional units. Thus

```math
 G=Y-X+N+2Q-\beta\ge Y-X+N,
 \qquad |3H-M+1|\le Y-X+N .
 \tag{15}
```

A step with $`G=0`$ requires three equal orders, no minors, and either the initial unmarked state or a mark at $`v`$ with $`Q=1`$.

**A mark in a large branch $`X`$.** Of the other two choose $`H\le Y`$, and use $`e,I_0,J_0`$ from §5. The new intervals of length $`\ell`$ and the new conditional displacement are

```math
 I_0+\min(0,e-Q),\qquad J_0+N+\max(e,Q),
 \qquad Q'=\max\{1,u-(Q-e)_+\},
 \tag{16}
```

where $`s_+=\max(s,0)`$. The two left choices use $`Y`$ on $`A`$ with $`I`$ or $`X`$ on $`A`$ with $`I-Q`$, including the minors in $`A`$. The two right choices use $`X`$ on $`A`$ with $`J`$ or $`Y`$ on $`A`$ with $`J+Q`$, leaving the minors in $`B`$. Each chosen extreme has its conditional unit. The two shifts (12) lie at signed outward distance $`u-(Q-e)_+`$ from the respective extremes. This proves (16) without assuming any exclusions between the unit shift and the farther one.

The span increases by $`N+Q+|Q-e|`$, so

```math
 \begin{aligned}
 G&=N+Q+|Q-e|+\min(3,Q')-\min(3,Q)-2
  \\ &\ge N+\max\{1,|e|-2\}.
 \end{aligned}
 \tag{17}
```

Indeed for $`Q-e\le0,\ Q-e=1,\ Q-e\ge2`$ the new minimum is at least $`3,2,1`$, respectively, by $`u\ge3`$. Substitution gives the inequality. Also $`3H-M+1=2H-X-Y-N\le e-N`$, and $`e\le G+2\le3G`$. In particular the step has positive integer gain even if $`e=0`$ and the intervals are singletons.

In both cases

```math
 G\ge0,\qquad
 \lambda'-\lambda=\frac{3H-M+1}{3^i}
 \le \frac{3G}{3^i}\le G/9.
 \tag{18}
```

### Keeping the intervals long

Call a step regular if $`G=0`$. On all other steps keep the widths just given. On regular steps we can enlarge the intervals inward, keeping their outer endpoints and hence $`g'`$ unchanged. We give the details because the initial width can be one.

On a regular unmarked step both intervals keep width $`\ell`$ and each gets **both** conditional unit shifts by the operation above. On a regular marked step $`z=v`$ and $`Q=1`$. Suppress the common translation by the negative of one large order. Deleting $`v`$ gives $`I-1,I`$ and $`J,J+1`$. Take their respective unions, of width $`\ell+1`$. If the previous step was regular, both conditional units were available on each old interval, giving also $`I+1`$ and $`J-1`$ on deletion. In that case take both new widths to be $`\ell+2`$.

Each of these enlarged intervals again has both conditional unit shifts. Its new lower neighbor comes from retaining $`v`$ on $`A`$ with the leftmost old translate used for it, and its upper neighbor from retaining $`v`$ on $`B`$ with the rightmost one. For example, for $`(I-1)\cup I`$ use $`I-1`$ on the lower side and $`I`$ on the upper side. All interior sizes are already excluded unconditionally. This proves the assertion by induction, including when the two intervals coincide.

After $`j`$ steps put $`P=\sum G`$. There have been at most $`P`$ irregular steps and at most $`P`$ regular marked steps immediately following one. The first unmarked step can cost two units of width growth. Thus

```math
 \begin{aligned}
 g &= w+D+2j+P-\beta,
 \\ \ell &\ge w+2j-2-3P,\qquad d\le D+2+4P,
 \\ T-\lambda &\ge 7/6+8P/9 .
 \end{aligned}
 \tag{19}
```

### Uniformity in the depth

Whenever $`P`$ is bounded, $`2i+\ell\ge B_0-2-3P`$ and (19) give (6) with $`K=4`$. Consequently (4) gives the absolute bound

```math
 T-\lambda\le C_0+4 ,
 \tag{20}
```

independent of the bound assumed for $`P`$. Choose a fixed threshold $`P_*>9(C_0+4)/8`$. Also choose a fixed $`Q_*`$ greater than one and than the absolute bound for $`u`$ in §5 with $`K=4`$.

If a first crossing of either threshold occurs along a subsequence, apply the preceding arguments to the state just before it. There $`P,Q`$ are bounded. By (8) and §5 the new $`Q'`$ is at most $`Q_*`$ and $`G`$ is bounded. Thus the new sum of gains is still bounded, and (20) applies there, contradicting (19) if it exceeds $`P_*`$. The same choice of a first exceptional state rules out any failure of the local estimates before a crossing, since (6) and the boundedness of $`Q`$ hold along that subsequence. This justifies the descent through all $`h-2`$ steps, uniformly over the allowed choices of branches.

At budget two, $`\ell\ge B_0-O(1)`$ and $`d\le D+O(1)`$, so the two intervals overlap and form one gap of width $`g`$. As $`Q`$ is bounded, the conditional translates in (10) overlap this gap. With $`q=\min(3,Q)`$ we therefore have all lower shifts through $`-q`$ when $`z\notin B`$ and all upper shifts through $`q`$ when $`z\notin A`$. Reflection preserves these conditions, exchanging the two sides. By (7) the reflected interval starts within $`O(1)`$ of the original. Take their union, retaining the same conditions, to obtain a centered gap of width $`W\ge g`$. We have $`M=9W+O(1)`$, $`W\to\infty`$ and (9) holds for the mark.

## 7. The last two deletions

For an interval $`S`$ and mark $`z`$, say the interval has **extent** $`q`$ if it is excluded unconditionally and $`S-j`$ is excluded when $`z\notin B`$ and $`S+j`$ when $`z\notin A`$, for every integer $`1\le j\le q`$.

We prove that the centered gap of width $`W`$ and extent $`q\in\{1,2,3\}`$ obtained in §6 satisfies

```math
 M\ge9(W+q)+34.
 \tag{21}
```

Its first size is $`a=(M-1-W)/2`$. The estimates in §3 apply with coincident intervals of width $`W`$. In particular the three large branches have orders $`M/3+O(1)`$. We will need the equality conditions in (21) only for $`q=1`$.

### One remaining deletion

Suppose a tree of order $`m=3\ell+O(1)`$ has a centered gap of width $`\ell\to\infty`$ at budget one with a marked vertex and bounded extent $`t\ge1`$. Then

```math
 m\ge3\ell+4+2t .
 \tag{22}
```

Write $`m=\ell+2c+2`$, so the gap is $`[c+1,c+\ell]`$. By §3 the centroid has three large branches, which we call large arms. Write $`N_1`$ for the total order of all other arms. By majority each large arm together with all minor arms has order at most $`c`$. Two large arms avoiding the mark have total order at least $`c+\ell+1+t`$. Indeed they win, and deleting the centroid realizes their sum with the mark outside $`A`$. Thus the remaining large arm together with the minor arms has order at most $`c-t`$. Adding the three bounds yields

```math
 \ell+2c+1+2N_1\le3c-t ,
```

proving (22). Equality forces $`N_1=0`$, two arms of order $`\ell+1+t`$ and one of order $`\ell+1`$ containing the mark. A mark outside all three would improve all three bounds. In equality the size $`2(\ell+1+t)+1`$ is attainable with the mark outside $`A`$. Delete the neighbor of the centroid in the short arm and put the centroid and both long arms on $`A`$.

### Passing a centered gap to a branch

For the rest of this section let $`v`$ be the centroid at budget two and $`S=[a,a+W-1]`$. The receiving branch $`H`$ has its attachment as mark. We record the widths and extents available at budget one.

* If the old mark is $`v`$ or in a minor branch, write $`X\le Y`$ for the other large orders. The extreme translates from (14) are $`S-q-Y-N`$ and $`S+q-X`$. They overlap since their shifts differ by $`O(1)`$. The two conditional units give extent one, and the width is $`W+2q+N+Y-X`$.
* If the old mark is in a large branch $`X`$, let $`H,Y`$ be the other two in either order and put $`e=Y-X`$. With the common translation $`-Y-N`$ suppressed, (16) uses shifts $`\min(0,e-q)`$ and $`N+\max(e,q)`$. The width and an available extent are

```math
 \ell=W+N+q+|q-e|,\qquad t=\max\{1,3-(q-e)_+\}.
 \tag{23}
```

Here the exterior choices of §6 apply also at budget two. In the second case (11) and (12) give $`3\le u=O(1)`$ using (9). Both extreme translates overlap, and any farther conditional translates needed for (23) overlap their union, since $`W\to\infty`$. Hence all intermediate shifts required by the extent hold. In each case the two extreme shifts, including the common translation, sum to $`-X-Y-N`$. The new endpoints therefore sum to $`M-2-X-Y-N=H-1`$, as required for (22). The inherited width differs from $`W`$ by $`O(1)`$ and $`H=3W+O(1)`$.

### The mark at the centroid or in a minor branch

Apply the first transfer to all three branches and sum (22), adding $`1+N`$. This gives

```math
 M\ge9W+18q+19+10N,
```

strictly stronger than (21) unless $`q=1,N=0`$. In that case write the three orders in increasing order as $`3W+12+t_j`$ for $`j=1,2,3`$. The full width formula gives

```math
 t_j\ge3|t_k-t_l|\quad\text{for }\{j,k,l\}=\{1,2,3\}.
```

If $`M\le9(W+1)+34`$, then $`\sum_j t_j\le6`$. This sum is even since $`M=9W+37+\sum_j t_j`$ and $`a`$ is integral. If $`t_3>t_1`$, then $`t_2,t_3\ge3`$, leaving only $`(0,3,3)`$, contrary to $`t_2\ge3(t_3-t_1)`$. Thus the three numbers are all zero or all two.

If all vanish, each branch attains equality in (22) with $`\ell=W+2,t=1`$ and supplies $`2W+9`$ with its attachment outside $`A`$. Two such choices with $`v`$ on $`B`$ attain $`4W+18=a`$, a contradiction. Thus (21) holds, with equality in this case only when $`q=1`$, $`z=v`$, $`N=0`$ and every large branch has order $`3W+14`$.

### The mark in a large branch

Let this branch be $`X`$, and choose $`H\le Y`$ from the others. Put $`L=W+q,\ e=Y-X,\ s=Y-H\ge0`$. By (22) and (23),

```math
 \begin{aligned}
 H&\ge3(L+N+|q-e|)+4+2\max\{1,3-(q-e)_+\},
 \\ M&=3H+2s-e+N+1.
 \end{aligned}
```

For $`e\ge q+1`$ the excess of $`M`$ over $`9L`$ is at least $`31+9(e-q)-e\ge36`$. For $`e\le q-2`$ it is at least $`19+9(q-e)-e\ge36`$. In the remaining cases put $`j=q-e\in\{0,1\}`$. We obtain

```math
 H=3(L+N)+10+j+\delta,\qquad
 M=9L+31-q+4j+10N+2s+3\delta
 \tag{24}
```

with $`\delta\ge0`$ integral. The centered gap in $`H`$ has width $`L+N+j`$, so $`H-(L+N+j)-2`$ is even and $`\delta`$ is even.

Suppose (21) fails, or equality holds with $`q=1`$. In the former case $`4j+10N+2s+3\delta<3+q\le6`$, and in the latter the left side equals four. Hence $`N=\delta=0`$ and $`2j+s\le2`$. Now $`H`$ attains equality in (22) for width $`L+j`$ and extent $`3-j`$. Interchanging $`H,Y`$ in (23) replaces $`e`$ by $`e-s`$. This gives width $`L+j+s`$ and extent $`3-j-s\ge1`$ in $`Y`$, also with equality in (22) since $`Y=H+s`$.

Each branch therefore supplies $`2L+9`$ with its attachment outside $`A`$. Take both, putting $`v`$ and $`X`$ on $`B`$. Their sum $`4L+18`$ lies in the gap starting at $`a=4L+15+2j+s`$, since it exceeds $`a`$ by between one and three and $`W\to\infty`$. This contradiction proves (21) and excludes a mark in a large branch from equality when $`q=1`$. ∎

## 8. Equality throughout the tree

At the end of §6 we had $`T=4+g+1+q`$. By (21),

```math
 \lambda=\frac{M+1/2}{9}
 \ge W+q+\frac{23}{6}
 =T-\frac76+(W-g).
```

Together with (18) and (19) this forces $`W=g`$, equality in (21), zero gain at every step, and $`\lambda=T-7/6`$ already at the start. Thus $`n=P_h(B_0+D)`$.

By (15) and (17), at every step above budget two there are three equal branches and no minors. After the first step the attachment is the centroid whenever the next budget is at least three. Every branch can be chosen as the middle one in a tie. These conclusions hold on every such path. Indeed any sequence with an exception could follow a path to the first exception, contradicting the uniform argument in §6 followed by (21).

At budget two $`Q=q=1`$. Since $`T=b=B_0+D`$, we have

```math
 M=9b-11,\quad W=b-6,\quad
 S=[4b-3,5b-10].
 \tag{25}
```

The equality conclusion in §7 says that the mark is the centroid $`v`$, there are no minor branches and the three large branches have order $`3b-4`$ each. In particular **when $`v`$ is on $`B`$**, the forbidden interval in (25) extends through $`5b-9`$ by the upper conditional unit.

### Determining each graft

Fix one of the three branches. Its attachment is $`x`$ and its own centroid is $`y`$. By the first transfer in §7 it has a centered gap at budget one of width $`b-4`$ with extent one at $`x`$. In the proof of (22) the parameter $`c`$ is $`b-1`$. Thus each large arm at $`y`$ together with all minor arms has order at most $`b-1`$, with one bound improved to $`b-2`$. The total order off $`y`$ is $`3b-5`$, just one less than the sum of the bounds. As minors would be counted twice extra, there are none. If $`x`$ lay outside the three arms, all bounds would improve, which is impossible. Its arm has order at most $`b-2`$. The only multisets are therefore

```math
 (b-1,b-1,b-3)\quad\text{or}\quad(b-1,b-2,b-2),
```

with $`x`$ in a shortest arm. Delete the neighbor of $`y`$ in this arm and take $`y`$ and the other arms on $`A`$. This gives $`2b-1`$ or $`2b-2`$, respectively, keeping $`x`$ outside $`A`$. A branch of the first type paired with either type in a second branch would give $`4b-2`$ or $`4b-3`$ with $`v`$ on $`B`$, contradicting (25). Thus all three branches have the second type.

Another branch can now supply $`2b-3`$ with its attachment outside $`A`$ by deleting its centroid and taking the two unmarked arms. Pairing with that size rules out every size in $`[2b,3b-6]`$ at budget one in our branch with $`x`$ outside $`A`$. Indeed the sums are in $`[4b-3,5b-9]`$ with $`v`$ on $`B`$. Pairing with $`2b-2`$ also rules out $`2b-1`$. We have proved the rooted exclusion

```math
 [2b-1,3b-6]\quad\text{when }x\notin A.
 \tag{26}
```

Let $`t`$ be the neighbor of $`y`$ toward $`x`$. If $`t\ne x`$, let $`t'`$ be the next vertex toward $`x`$, and write $`m`$ for the order of its descendant subtree rooted away from $`y`$. Then $`m\le b-3`$. If $`m\ge2`$, delete $`t'`$ and put the whole exterior of its subtree on $`A`$. This gives $`3b-4-m\in[2b-1,3b-6]`$ with $`x`$ outside $`A`$.

If $`m=1`$, then $`t'=x`$ is a leaf. Delete $`t`$ instead. The component containing $`y`$ has order $`2b-2`$. The remaining $`b-4`$ vertices of the marked arm apart from $`t,x`$ form one or more components, since $`b`$ is large. Adding any one of them to the component of $`y`$ again contradicts (26).

Hence $`t=x`$. On deleting $`x`$, the components away from $`y`$ have total order $`b-3`$. Any component of order from one to $`b-4`$ could again be added to $`2b-2`$, contrary to (26). Thus there is exactly one of order $`b-3`$. The other child of $`x`$ is $`y`$ with arms of orders $`b-2,b-1`$, as claimed. The $`h-2`$ regular steps and the split at budget two give the $`h-1`$ ternary levels. This proves Theorem D. ∎

## 9. Counting separated starts

*Proof of Corollary E.* Choose $`C'>C+C_0+1`$. Join a forest to a tree of the same order. If there are any starts, let $`D`$ be the distance between the first and last starts in the forest. These gaps persist in the tree. Equation (4) gives

```math
 \min(D,B_0/3)
 \le (m+1/2)/3^h-B_0+C_0
 \le B_0/3-C .
```

Thus Theorem D applies to the extreme starts and gives $`D\le t`$. In particular $`t<0`$ rules out every start. Otherwise there can be at most $`1+\lfloor t/d\rfloor`$ starts spaced at least $`d`$ apart.

For $`t\ge0`$, use §2 with $`p=w+t`$. Its order $`P_h(B_0+t)`$ is at most $`m`$ by the definition of $`t`$. Its central gap contains $`t+1`$ consecutive starts of width-$`w`$ gaps. Taking every $`d`$th start beginning at the first attains (2). ∎

## References

[1] P. Erdős, R. J. Faudree, C. C. Rousseau and R. H. Schelp, *An extremal problem for complete bipartite graphs*, Studia Scientiarum Mathematicarum Hungarica 23 (1988), 319–326. Definition on p. 319, <https://users.renyi.hu/~p_erdos/1988-03.pdf#page=1>. Problem 2 on p. 325, <https://users.renyi.hu/~p_erdos/1988-03.pdf#page=7>.

[2] B. Bollobás, F. R. K. Chung and R. L. Graham, *On complete bipartite subgraphs contained in spanning tree complements*, Studies in Pure Mathematics (1983), 83–90, <https://doi.org/10.1007/978-3-0348-5438-2_8>. Signed sums and carries on pp. 85–88, <https://fanchung.ucsd.edu/mypaps/fanpap/27bipartite.pdf#page=3>. Balanced construction on p. 89, <https://fanchung.ucsd.edu/mypaps/fanpap/27bipartite.pdf#page=7>.

[3] OpenAI Codex and Cinna Davis, *Complete bipartite graphs in complements of trees* (26 December 2026), Theorem 1 and Lemmas 5, 6 and 8, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-faudree-rousseau-schelp-tree-splits/PROOF.md>.

[4] OpenAI Codex and Cinna Davis, *Missing and attainable part sizes in complements of trees* (26 December 2026), Theorem A and §2, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-faudree-rousseau-schelp-tree-splits/SPECTRUM.md>.
