# Complete bipartite graphs in complements of trees

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The problem and the results

How many vertices must one discard from a tree so that the remaining vertices can be divided into two sets of any prescribed sizes with no edge between them? The vertices discarded may depend on the two sizes. On $`n`$ vertices the worst possible number of deletions is

```math
p(n)=\log_3 n-\log_3\log_3 n+O(1).
```

We prove this by estimating the smallest order at which a prescribed deletion budget can fail. For $`h`$ deletions this order is $`(2h+O(1))3^h`$. A tree witnessing failure near this order has three nearly equal branches at its centroid. The same conclusion holds recursively for a positive fraction of the levels.

Erdős, Faudree, Rousseau and Schelp [1, Problem 2] ask for the largest $`m=f(n)`$ such that for every tree $`T`$ of order $`n`$ and every positive pair $`a+b=m`$, the complement $`\overline T`$ contains $`K_{a,b}`$ as a subgraph. Edges within the parts do not matter. The authors mention having bounds. Their definition requires $`m>1`$, so there is no admissible value at $`n=2`$. We extend it by $`f(2)=1`$, using the empty family of positive pairs. For $`n\ge3`$ the complement always has an edge.

The question circulated before its 1988 publication. Bollobás, Chung and Graham [2, pp. 83–90] credit the question to the same authors and prove that the deficit $`n-f(n)`$ is asymptotic to $`\log_3 n`$. Their function is our deficit. Allowing all smaller totals is equivalent by trimming the two parts. The balanced ternary trees, the grouping of signed contributions by deletion and the carrying of ternary digits in §§7–8 come from their method. Our estimates require a converse for arbitrary trees and control of the error in the ternary construction.

### Splits and missing sizes

At budget $`0\le h\le n`$, a split is a partition $`(A,B,D)`$ of the vertices with $`|D|=h`$ and no edge from $`A`$ to $`B`$. Put

```math
F_h(T)=\{\,|A|:(A,B,D)\text{ is a split at budget }h\,\}.
```

All intervals of sizes are integer intervals. The set $`F_h(T)`$ contains $`0,n-h`$ and is invariant under $`s\mapsto n-h-s`$. A gap of width $`w`$ is any interval $`[a,b]\subseteq[0,n-h]`$ disjoint from $`F_h(T)`$, with $`w=b-a+1\ge1`$. It need not be maximal. Write $`N_h(w)`$ for the least order of a tree with such a gap.

Let $`I_T(s)`$ be the minimum size of the external neighborhood of an $`s`$-vertex set. For $`s\le n-h`$ a split with $`|A|=s`$ exists precisely when $`I_T(s)\le h`$. One deletes the outside neighbors and pads the deletion set to size $`h`$. For larger $`s`$ the bound on $`I_T(s)`$ is automatic. Thus the vertex isoperimetric peak

```math
p(T)=\max_{0\le s\le n} I_T(s)
```

is the least budget for which every size is attainable, and every larger budget also works. Taking the worst tree gives $`p(n)=\max_{|T|=n}p(T)=n-f(n)`$.

**Theorem 1 (order and separation of gaps).** There is an absolute constant $`C`$ such that if two width-$`w`$ gaps in the same tree at budget $`h\ge0`$ have starting points at distance $`d`$, then, with $`B_0=2h+w`$,

```math
\frac{n}{3^h}\ge B_0+\min\{d,B_0/3\}-C.
```

The intervals may overlap or coincide. For all $`h,w\ge1`$,

```math
(2h+w-C)3^h\le N_h(w)
 \le (2h+w-\tfrac12)3^h-\tfrac12.
```

In particular the coefficients of both $`h`$ and $`w`$ are sharp. At budget zero $`N_0(w)=w+1`$. Reflection gives $`d=|n-h-a-b|`$ for a gap $`[a,b]`$ and its reflection. When $`n/3^h=2h+O(1)`$ and $`h`$ grows, every missing size is within $`O(1)`$ of $`(n-h)/2`$.

A centroid of a tree of order $`m`$ is a vertex whose removal leaves components of order at most $`m/2`$. We call the components at any vertex its branches.

**Theorem 2 (rigidity).** Fix $`K\ge0`$ and $`0\le\rho\lt2/11`$. Suppose $`T`$ has a gap of width $`w\ge1`$ at budget $`h`$ and

```math
\left|\frac n{3^h}-(2h+w)\right|\le K.
```

For all sufficiently large $`h`$, start at $`T`$ and at each step pass to any of the three largest branches at the current centroid. At every depth $`0\le j\le\lfloor\rho h\rfloor`$ the current tree of order $`m`$ has a unique centroid. Its three largest branches each have order $`m/3+O_{K,\rho}(j+1)`$ and the others together have order $`O_{K,\rho}(j+1)`$. Each large branch has a width-$`w`$ gap at budget $`h-j-1`$. The bounds are uniform in $`w`$ and in the path of choices.

**Theorem 3 (equal-order ternary grafts).** Start with a complete rooted ternary tree of depth $`h\ge1`$, with the root at depth zero. At every leaf identify the leaf with the root of an arbitrary rooted tree of order $`L\ge1`$. These trees may differ. The resulting order is $`n=(L+1/2)3^h-1/2`$. At budget $`h`$ there is a gap of width $`w`$ if and only if

```math
L\ge 2h+w-1.
```

For $`L\ge2h`$ even a split with $`\big||A|-|B|\big|\le1`$ fails. A complete ternary tree of depth $`b\ge1`$ has peak

```math
\min\{k\in[1,b]:3^{b-k+1}\le4k-1\}.
```

**Theorem 4 (all orders).** For $`n\ge2`$ let $`K`$ be the largest nonnegative integer satisfying $`n+1/2>(4K+3/2)3^K`$. For all sufficiently large $`n`$,

```math
p(n)\in\{K+1,K+2\}.
```

For fixed $`\varepsilon>0`$, only $`K+1`$ occurs if also $`n\le(2-\varepsilon)(K+1)3^{K+1}`$ and $`n`$ is sufficiently large. In addition to the asymptotic formula above,

```math
\limsup_{n\to\infty}
 \big(p(n)-\log_3 n+\log_3\log_3 n\big)=1-\log_3 2.
```

There is an exact recurrence for $`f(n)`$ taking at most $`n^{O(1)}1.88^n`$ time.

The recurrence optimizes over trees. Brandes and Fleischer [3, Theorem 4] give a dynamic program for a prescribed tree with complementary cardinalities. In their Algorithm 1 the last term in the update for $`M_1`$ should read $`A_1[x]+B_3[y]`$. Our analytic bounds leave open how to choose the exact value at every order without the exponential recursion. Knowing the first order of failure at each budget alone would be insufficient, as the example in §8 shows.

The main difficulty is the lower bound in Theorem 1. A gap passes to three branches with the loss of one deletion. Merely iterating this observation gives a factor $`3^h`$. To recover the extra $`2h`$ in normalized order we keep track of additional forbidden sizes obtained by moving a deletion across an edge. Sections 2–5 prove the lower bound, §6 deduces rigidity, and §7 proves the matching construction. Sections 8 and 9 treat the estimates and the exact recurrence for individual orders.

## 2. Passing gaps to branches

Suppose $`[a,b]`$ is a gap at positive budget $`i`$ in a tree of order $`m`$. At any vertex $`v`$, a union of branches of order $`u`$ gives all sizes in

```math
[\max(0,u-i+1),\min(u,m-i)]
```

by deleting $`v`$ and trimming $`i-1`$ more vertices on the two sides. Hence $`u\lt a`$ or $`u\ge b+i`$. Call these alternatives losing and winning. A branch $`H`$ is pivotal with predecessor $`X`$ if a losing union of the other branches of order $`X`$ becomes winning on adding $`H`$. Deleting $`v`$ and putting the predecessor on $`A`$ gives the gap

```math
[a-X,b-X]\subseteq [1,|H|-i]
```

in $`H`$ at budget $`i-1`$. In particular it is strictly interior. We use the same symbol for a branch and its order in arithmetic expressions.

**Lemma 5 (splitting).** Either there are four disjoint pivotal subtrees, with at least one vertex outside them, or there is a unique centroid at which a union wins exactly when it contains at least two of the three largest branches. In the second alternative every one of the three is pivotal with either of the other two as predecessor, with any selection of smaller branches added.

*Proof.* Reflect the gap if needed so $`a+b\le m-i`$, and put $`q=b+i`$. If an edge separates two sides each of order at least $`q`$, root each side at its endpoint. On each side choose a deepest vertex whose descendant subtree has order at least $`q`$. Its child subtrees lose individually, and together they have order at least $`q-1\ge a`$, so they win. A minimal winning subfamily has at least two members, each pivotal. The two sides supply four disjoint pieces.

Otherwise point each vertex toward a branch of order at least $`q`$ if one exists. There cannot be two such branches at one vertex, or two opposite arrows along an edge. A sink therefore exists. Each branch there has order at most $`a-1`$, and all but any one have total order at least $`m-a\ge q`$. Toggling a nonpivotal branch never changes a decision. Hence there are at least three pivotal branches and if there are exactly three, the rule is majority. Each of the three is larger than every other branch, since replacing a member of a winning pair by a nonpivotal branch makes it lose. All branches have order strictly below $`m/2`$. Moving to any other vertex leaves more than half the tree on the side of the sink, so the centroid is unique.

Complementing the union among the $`m-1`$ vertices exchanges winning and losing for the reflected gap. This preserves pivotality, exchanging a predecessor with its complement among the other branches. Majority is self-dual, so its description holds in the original orientation. In particular any two majority decisions on a given tree have the same centroid and triple. ∎

**Lemma 6 (a preliminary bound and the ends).** At budget $`i\ge0`$ a gap of width $`w`$ forces

```math
m\ge L_i(w):=3^i\left(w+1+\frac23\left\lfloor\frac i2\right\rfloor\right)
                 +\frac{3^i-1}{2}.
```

For $`i\ge1`$, even if $`[a,b]`$ is excluded only for splits with a specified root outside $`A`$, we have $`a\ge1+L_{i-1}(w)`$, provided the interval lies strictly inside $`[0,m-i]`$. For an unconditional gap the same lower bound holds for $`m-i-b`$.

*Proof.* At budget zero only the endpoints occur. At budget one use three pivotal branches and a spare vertex. At any positive budget four pieces suffice since $`1+4L_{i-1}(w)\ge L_i(w)`$, using $`L_{i-1}(w)\ge2\cdot3^{i-1}`$.

Consider the majority case with $`i\ge2`$. Fix a large branch $`H`$, another large branch $`X`$ as predecessor, and write $`[c,e]=[a-X,b-X]`$. In addition to this gap in $`H`$, size $`e+1`$ is impossible with the attachment $`z`$ of $`H`$ outside $`A`$. Otherwise put the centroid on $`B`$, delete the attachment in $`X`$ and put its other $`X-1`$ vertices on $`A`$, achieving $`b`$.

Split $`H`$ by Lemma 5. If there are four pieces they give at least $`1+4L_{i-2}(w)`$ vertices. In an inner majority at least two large branches avoid $`z`$. Each can use the other as predecessor of order $`Y`$, putting the remaining exterior vertices on $`B`$ except for the deleted inner centroid. This puts $`z`$ on $`B`$ or deletes it. Thus both branches inherit $`[c-Y,e+1-Y]`$. The extra endpoint is in range by strict interiority of the original transfer, and equality to an attainable endpoint is impossible. The third inherits width $`w`$. Either way,

```math
|H|\ge1+3L_{i-2}(w)+2\cdot3^{i-2}.
```

Summing over the three branches and adding the centroid gives $`L_i(w)`$ by substitution.

For the rooted assertion choose a deepest descendant subtree of order at least $`b+i`$, allowing the root itself. At its top the same test applies to downward unions, since all exterior vertices can be put on $`B`$ or trimmed. The children lose individually and win together. A pivotal child has order below $`a`$ and inherits an unconditional gap at budget $`i-1`$. This proves the assertion. Reflection gives the other end when no root condition is imposed. An unconditional exclusion in a forest also satisfies these bounds, since adding edges to form a tree can only remove splits. ∎

## 3. Families of excluded sizes

Two features of the argument require more than a single interval. Different predecessors translate a gap by different amounts. Also, moving a deletion from a centroid to a neighbor gives extra exclusions conditional on the side of one vertex. We first describe how to keep these data through several splits.

### Sums and marks

An expression $`S`$ consists of an integer translate of a sum of $`q\ge0`$ finite sets of integers, called factors. Each factor has a designated pair of consecutive integers. The span of a set is its maximum minus its minimum. A short factor has span at most eleven and permits every choice. In the ordered subsequence of long factors, at most $`\lfloor j/2\rfloor`$ of the first $`j`$ choices may be outside their designated pairs, for every $`j`$. We use $`S`$ also for the resulting set of sums. A list of length zero gives a singleton. Define

```math
G=1+\sum_{r=1}^q\min\{6,\mathop{\mathrm{span}}(S_r)\}.
```

The score $`G`$ belongs to the expression, even if the same set has other representations. Appending a factor $`J`$ gives a subset of the ordinary sum $`S+J`$ and increases the score by $`\min\{6,\mathop{\mathrm{span}}(J)\}`$. Translation and reflection preserve the score. Taking just the designated pairs produces an interval of width $`q+1`$. Unit pairs alone represent any width-$`w`$ interval with score $`w`$.

Use one of the following three conditions in a tree of order $`n`$ at budget $`h`$. Every size specified for exclusion must lie strictly between $`0`$ and $`n-h`$, including conditioned sizes.

* **U (unconditional).** All of $`S`$ is excluded. Set $`\beta=0`$.
* **M (marked).** Take a marked vertex $`z`$ and an integer $`R\ge0`$. Put $`P=\{0,R\}`$, $`L=\{-1,0,R\}`$ and $`J=\{0,R,R+1\}`$. Exclude $`S+P`$ unconditionally, $`S+L`$ when $`z\notin B`$, and $`S+J`$ when $`z\notin A`$. Impose the additional restriction below and set $`\beta=2`$.
* **E (extended).** Use M with an integer $`2\le\ell\le0.15n`$, adjoining $`-\ell`$ to $`L`$ and $`R+\ell`$ to $`J`$. Set $`\beta=3`$.

The additional restriction in M and E is that **at budget one** there is no split with $`z\notin A`$ and $`0.735n\le |A|\le0.93n`$. These constants will separate two ranges of branch sizes in §§4–5.

A second copy at integer distance $`d\ge0`$ imposes the same condition on $`S+d`$, with the same mark and parameters. For $`d=0`$ there is just one condition. Write

```math
\tau=G+2h+\beta,\qquad W=\frac{n-6}{3^h},\qquad
\Phi(\tau,d)=\tau+\min\{d,\tau/3\}.
```

**Proposition 7.** For any of U, M or E with two copies as above, $`W\ge\Phi(\tau,d)-O(1)`$ with an absolute constant.

For fixed $`d`$ the increase in $`\Phi`$ when $`\tau`$ increases by $`x\ge0`$ lies between $`x`$ and $`4x/3`$. The proof will first handle $`d=0`$, then use that result in the proof for arbitrary $`d`$. We give the common parts of the argument once.

### Keeping the same decisions

The span of $`S`$ is at least $`G-O(1)`$. Use all short spans, full spans at the even long positions and just the designated pairs at odd long positions. The even positions alone contribute at least twelve each.

Fixing $`b`$ jointly permissible long entries leaves a subexpression of score at least $`G-18b`$. Fix also the first $`2b`$ long positions, or all if fewer, using designated values wherever unspecified. Reimpose the prefix rule on the remaining free long positions. In any prefix beyond the first $`2b`$, the original allowance covers the $`b`$ possible exceptions as well as half the free positions, rounded down. Shorter prefixes work by joint permissibility.

Temporarily restrict the first twelve short factors, or all if fewer, to their pairs. Their sum is an interval. If any short factors remain, this initial interval has thirteen points, so adding a factor of span at most eleven still gives an interval with the full combined span. Replace the short sum by a translated sum of as many unit pairs as its span. We call this the projection. It gives a subset of $`S`$ of score at least $`G-60`$, with between one and eleven unit pairs per original short factor on average. Every original choice is within $`132`$ of a projected choice with the same long entries.

**Lemma 8 (separating jumps and grouping).** Suppose $`S`$ is excluded at budget $`i\ge1`$ in a tree of order $`m`$. A test at a vertex compares a union size $`u`$ with a demanded size $`s`$, asking whether $`u\ge s`$. For a rooted exclusion with the root outside $`A`$, test only unions of child branches. Suppose every demand is strictly interior.

If $`s\le u\lt t`$ separates two excluded demands and $`s`$ lies in an excluded interval of width $`w`$ ending at $`b`$, then for $`i\ge2`$,

```math
t-s>u-b\ge i-1+1+L_{i-2}(w).
```

Suppose $`m\le C_0(q+i+1)3^i`$ and $`q+i`$ tends to infinity. In the projection one may group the choices by fixing $`O_{C_0}(1)`$ long coordinates so that all tests agree within each group. Every nonempty group contains a subexpression of score at least $`G-O_{C_0}(1)`$. For $`i>132`$ the same conclusions hold for the original choices.

*Proof.* The trimming test gives $`u\ge b+i`$. The forest of the union excludes the interval unconditionally at budget $`i-1`$, since any realization can be extended by deleting the test vertex and putting the rest on $`B`$. Apply the reflected end estimate of Lemma 6 in the forest. The same reasoning applies to downward tests in the rooted case.

Suppose one projected coordinate changes and a test changes. Varying the unchanged entries that are in their designated pairs gives two translated intervals of the same width, at least $`\max(1,q/2-1)`$. Indeed all projected unit factors and at least half the long positions use their pairs before the change. When $`i=1`$ the separating union lies between the two intervals, since it cannot equal any of their sizes. The jump is then at least their width. When $`i\ge2`$ use the displayed inequality. Since $`L_j(w)`$ is bounded below by an absolute positive multiple of $`(w+j+1)3^j`$, a separating change in either case has magnitude at least $`\delta(q+i+1)3^i`$ for some absolute $`\delta>0`$ and all sufficiently large $`q+i`$.

Only long factors can have such span for large $`q+i`$. Among all long factors with at least that span we may vary every second one freely, starting with the second, taking designated values elsewhere. This respects every prefix and the combined span is at most $`m`$. Hence there are boundedly many such factors. Fix their entries. Any two permissible choices agreeing there are joined by changing one free coordinate at a time, first returning free entries to designated pairs and then reversing the corresponding path for the other choice. No test can change. The fixing bound gives the claimed score within each group.

Finally, for $`i>132`$ an original choice and its nearby projection have identical tests. A separating union would have to reach the smaller size plus $`i`$ and stay strictly below the larger. Thus the projected subexpressions also certify the groups of the original choices. ∎

A pivotal branch with a fixed predecessor for one member of a group consequently inherits the whole group by the same translation. If a comparison was made after reflection, the complementation rule of Lemma 5 gives the comparison in the original orientation. The grouping argument never requires a bound on the number of groups.

## 4. What a large defect forces

We prove Proposition 7 by contradiction, first for one copy and then for two. In the first proof restrict to $`d=0`$ throughout. In the second proof the one-copy bound is available for every budget. In either proof define the defect to be

```math
\Phi(\tau,d)-W.
```

### Bounded budgets and records

Whenever we sum bounds for disjoint pieces of orders $`m_1,\ldots,m_r`$ in a tree of order $`m`$ at budget $`i`$, the normalization gives

```math
\sum_{k=1}^r\frac{m_k-6}{3^{i-1}}\le 3\,\frac{m-6}{3^i}\qquad(r\ge1).
```

For each fixed $`h`$ the defect is bounded above. At $`h=0`$ the span of the two copies together is $`\mathop{\mathrm{span}}(S)+d`$, which suffices. Assume the assertion at $`h-1`$. For an unbounded positive defect at $`h`$ we would have $`q\to\infty`$ and $`n/3^h=O(q+h+1)`$. Use the projection in Lemma 8 and ignore the mark.

For one copy take one nonempty group. There are at least three disjoint pivotal subtrees, each inheriting an unconditional expression of score at least $`G-O(1)`$. Summing their bounds at the preceding budget gives $`W\ge G-O_h(1)`$, a contradiction. For two copies, if any projected group in either copy gives four pieces, the one-copy theorem gives $`W\ge4G/3-O_h(1)`$, again sufficient. Otherwise all projected demands of both copies use the same majority triple. For each large branch choose one of the two other large branches as predecessor for every demand. That branch inherits the entire projected expression twice with the same distance $`d`$. The child parameter $`\tau`$ drops by at most a constant, since the projection loses at most sixty, the budget drops by one and the bonus is at most three. The induction hypothesis and the bound on the increase of $`\Phi`$ now give $`W\ge\Phi(\tau,d)-O_h(1)`$ on summing. This proves the fixed-budget assertion.

Suppose there is no uniform bound. For arbitrarily large thresholds take the least budget at which a defect exceeds the threshold, and take such an example. Along a sequence of these examples, $`h\to\infty`$, the defects go to infinity, and each strictly exceeds every defect at smaller budgets. Call these examples records. In what follows all limits are along records. By the width-$`q+1`$ interval, Lemma 6 and positivity of the defect,

```math
W\asymp q+h+1,\qquad W\to\infty.
```

In particular $`h=o(n)`$. In a tree of order $`m`$ at a smaller budget $`h-j`$, let $`W_m=(m-6)/3^{h-j}`$. For fixed $`j\ge1`$ any unconditional expression of score at least $`G-O_j(1)`$ with the same copy distance as the record satisfies

```math
W_m\ge W-O_j(1). \qquad (1)
```

Indeed its target $`\Phi`$ is at least the old target minus a bounded amount, and its defect is strictly smaller. In the one-copy proof this comparison requires only one expression. In the two-copy proof we will also use the already proved one-copy bound $`W_m\ge\tau-O_j(1)`$ when just one copy is inherited.

### Repeated majority splits

At the first level four pivotal pieces for any demand are impossible. By Lemma 8 the pieces inherit subexpressions of score at least $`G-O(1)`$. In the one-copy proof, (1) gives $`W\ge4W/3-O(1)`$. In the two-copy proof the one-copy bound gives $`W\ge4\tau/3-O(1)`$, contradicting the diverging defect even if $`\Phi=4\tau/3`$.

Consequently all the original demands have the same majority triple. Here the budget eventually exceeds $`132`$, so Lemma 8 applies to the full expressions. With a common predecessor for both copies the whole expression passes to each large branch, without losing any score. When present, the unconditional translate by $`R`$ also passes. By (1) each large branch has normalized order at least $`W-O(1)`$ and hence at most $`W+O(1)`$, by summing over all three.

For every fixed depth $`j`$, this argument gives normalized orders $`W+O_j(1)`$ at all nodes reached by following the three largest branches. To see the induction, at a node of depth $`j`$ the same bound on its order allows Lemma 8. Four pieces there would force its normalized order to be at least $`4W/3-O_j(1)`$ in the one-copy proof or $`4\tau/3-O_j(1)`$ in the two-copy proof. Both contradict the established upper bound. Transferring the full expressions and applying (1) to the children proves the next step. This argument works for the translates by $`R`$ as well, with the same majority at each vertex.

Thus every fixed number of levels consists of successive thirds up to relative error $`o(1)`$. All the unconditionally excluded sizes just considered are $`(1/2+o(1))n`$, uniformly. Indeed for any one of them descend $`j`$ levels, subtracting one sibling order per level. The subtracted fraction tends to $`\sum_{k=1}^j3^{-k}`$ and the residual lies between zero and $`(3^{-j}+o(1))n`$. Let $`j`$ grow after taking the limit along records. In particular $`d=o(n)`$ and $`R=o(n)`$ when present.

### The restriction at a new attachment

Let $`v`$ be the first centroid. In each large branch $`H`$ write $`x_H`$ for the neighbor of $`v`$. We show that $`x_H`$ satisfies the budget-one restriction of M inside $`H`$ for all sufficiently large records.

Suppose along a subsequence that a split at cost one puts a fraction $`t\in[0.735,0.93]`$ of $`H`$ on $`A`$ with $`x_H\notin A`$. In another large branch $`Y`$, delete its centroid and put two of its large branches avoiding $`x_Y`$ on $`A`$. Put the rest, including $`v`$ and the third large branch $`Z`$, on $`B`$ except for the deletions. The resulting size $`s_0`$ on $`A`$ satisfies

```math
\frac{s_0}n=\frac{t+2/3}{3}+o(1),\qquad
\left|\frac{s_0}n-\frac12\right|\lt0.034
```

for all large records. Pass to a subsequence on which the fraction converges. We still have budget $`i=h-2`$.

If the limit is below half, $`Z`$ must exclude $`S-s_0`$ and its translate by $`d`$ at budget $`i`$ with $`x_Z\notin A`$. A realization would extend to the forbidden split. If the limit is above half, change just one of the two separated branches put on $`A`$ inside $`Y`$, of order $`(1/9+o(1))n`$. In it the sizes on $`B`$ that must be excluded are

```math
s_0-i-S,\qquad s_0-i-S-d.
```

Indeed $`i`$ vertices there are deleted as well. Exchange colors in that branch and order the two reflected copies by their starts. In either case all residual sizes are strictly interior and at most $`0.034n`$ for large records.

Use the projection of Lemma 8 for downward tests in this residual tree, rooting it arbitrarily in the unrestricted case. In the two-copy proof the tests agree even between corresponding projected choices in the two copies. Through each such choice there is an interval of width at least $`1+q/2`$ obtained by varying its entries in designated pairs. A separating test would require $`d\ge1+L_{h-4}(w')`$ for such a width $`w'`$, by Lemma 8. This is at least a positive constant times $`n`$, contradicting $`d=o(n)`$. Fix the exceptional long entries in a nonempty group. Its downward decisions therefore agree across the entire group and its translate.

For one member of that group take the deepest qualifying subtree as in the rooted part of Lemma 6, with threshold the member plus $`i`$. A pivotal child has order below that member, at most $`0.034n`$. The same predecessor works for the group and its translate, giving unconditional expressions of score at least $`G-O(1)`$ with the original distance at budget $`h-3`$. By (1) the child has order at least $`(1/27-o(1))n`$, a contradiction.

If the limit equals half, trimming realizes the full interval $`[s_0-i,s_0]`$. The interval of width $`q+1`$ obtained from the original designated pairs must lie wholly to one side. As above, this gives an excluded interval of that width in $`Z`$ or in a separated branch of $`Y`$, starting at a positive $`o(n)`$ and lying strictly inside its domain. The lower bound $`1+L_{h-3}(q+1)`$ for its start in Lemma 6 is a positive fraction of $`n`$. This last contradiction proves the restriction.

## 5. Moving the deletion

We finish Proposition 7. Write $`H,X,Y`$ for the three large branches of $`v`$ and $`N`$ for the total order of the others. Thus $`n=1+H+X+Y+N`$ and $`N=o(n)`$. We will produce a condition in $`H`$ at budget $`h-1`$. All moves use exactly the same exterior choices for both copies, so we describe them just for $`S`$.

Write $`g`$ for the score gained by appending a factor, or zero if none is appended, and $`\beta'`$ for the new bonus. The new value of $`\tau`$ is $`\tau+g+\beta'-2-\beta`$. Put $`W_H=(H-6)/3^{h-1}`$. It suffices to have

```math
g+\beta'\ge 2+\beta+\max\{0,W_H-W\}. \qquad (2)
```

Then the increase in $`\Phi`$ covers any increase in normalized order, contradicting the strict record. In every use of a factor it suffices to exclude the full ordinary sum, since the prefix rule only restricts it.

### The basic move

Put $`X`$ on $`A`$ and $`Y`$ on $`B`$. The following choices force M in $`H`$ at $`x_H`$, with base $`S-X-N`$ and new parameter $`R'=N`$.

* Delete $`v`$. Putting the smaller branches all on $`A`$ or all on $`B`$ gives the unconditional shifts $`0,N`$.
* Put $`v`$ and the smaller branches on $`A`$. Delete $`x_Y`$ and leave the rest of $`Y`$ on $`B`$. This gives shift $`-1`$ if $`x_H\notin B`$.
* Put $`v`$ and the smaller branches on $`B`$. Delete $`x_X`$ and leave the rest of $`X`$ on $`A`$. This gives shift $`N+1`$ if $`x_H\notin A`$.

For example, in the second move the exterior contributes $`X+N+1`$ to $`A`$. A split of the indicated child size would therefore realize the old forbidden size. Section 4 supplies the budget-one restriction at the new mark. All these moves also work for any old shift available in the corresponding exterior assignments.

In U choose a smallest $`H`$. Then $`3H\le n`$ and (2) holds with $`g=0,\beta'=2`$. With an old mark, applying the basic move just to $`S`$ in each large branch $`X`$ gives

```math
W_X>W-4\beta/3. \qquad (3)
```

Indeed the target decreases by at most $`4\beta/3`$, and the child defect is strictly smaller. We use (3) only when the mark prevents us from choosing a smallest branch.

### The old mark is the centroid

Take a smallest $`H`$. When $`v`$ is deleted, all shifts in $`L\cup J`$ are available. For M append $`L\cup J`$ to $`S-X-N`$ and use M with $`R'=N`$. Its span is at least two. For a shift $`s\in L`$ the lower conditional move works directly. The only remaining shift $`s=R+1`$ needs $`s-1=R`$, already available with $`v`$ deleted. For the upper move $`J`$ works directly and $`s=-1`$ needs $`s+1=0`$, also available by deletion. Thus (2) holds.

For E the same union has span $`R+2\ell`$. At span at least five, use just the deletion of $`v`$ with the smaller branches on $`A`$ and take U with that factor. Otherwise $`R=0,\ell=2`$. Append $`[-2,2]`$ and take M with $`R'=N`$. Deleting $`v`$ gives the full interval at shifts zero and $`N`$. The only further demands are $`-3`$ and $`N+3`$ relative to $`S-X-N`$. Keeping $`v`$ on $`A`$ with old shift $`-2`$, or on $`B`$ with old shift $`2`$, supplies them under the required conditions. The gain four and bonus two suffice.

### The old mark is in a smaller branch

Again take a smallest $`H`$. Now $`N\ge1`$. Deleting $`v`$ gives the factor $`(L-N)\cup J`$ relative to $`S-X`$ by putting all smaller branches on one side or the other. It contains a consecutive pair. In E its span $`N+R+2\ell`$ is at least five. In M its span $`N+R+2`$ is at least four unless $`N=1,R=0`$. In all these sufficient-span cases use U.

In the exception the factor is $`[-2,1]`$. Use M with $`R'=0`$. For the extra lower shift $`-3`$, put $`v,z`$ on $`A`$, delete $`x_Y`$ and use old shift $`-1`$. For the extra upper shift $`2`$, put $`v,z`$ on $`B`$, delete $`x_X`$ and use old shift $`1`$. These moves require exactly the respective conditions at $`x_H`$. Here $`g+\beta'=3+2`$ suffices.

### The old mark is in a large branch

Name that branch $`X`$ and choose $`H\le Y`$. Then

```math
W_H-W=\frac{3H-n-12}{3^h},\qquad
2W_H\le3W-W_X.
```

Thus $`W_H\le W`$ if $`X\ge Y-6`$, and in all cases (3) gives $`W_H-W\le2\beta/3`$.

We can append the factor

```math
(L-X)\cup(J-Y) \qquad (4)
```

to $`S-N`$ and use M with $`R'=N`$. For the first set use the basic move with $`X`$ on $`A`$, and for the second with $`X`$ on $`B`$. If a move deletes $`x_X=z`$, the old mark still satisfies the appropriate condition. In particular (4) contains a consecutive pair and includes $`-X,-Y`$. When $`X\lt Y-6`$ it gains six, and $`6+2\ge2+\beta+2\beta/3`$ even for $`\beta=3`$.

Otherwise a span of at least $`\beta`$ suffices. In M each part of (4) has span $`R+1`$, so failure requires $`R=0`$ and coincidence of the two consecutive pairs. In E each has span $`R+\ell`$, so failure requires $`R=0,\ell=2`$ and coincidence of two consecutive triples. In both cases, writing $`e=1`$ in M and $`e=2`$ in E, we have

```math
X=Y-e,\qquad L=[-e,0],\qquad J=[0,e].
```

The factor in (4) now gives the base $`S-Y-N+[0,e]`$. Its gain $`e`$ is one short with M. We will obtain E instead.

### The coincident intervals

Write $`x=x_X`$. We need a single deletion in $`X`$ leaving $`r`$ vertices of $`X`$ in the color of $`v`$ and the others in the opposite color, compatibly with $`vx`$, where

```math
r\le(1/9+o(1))X,\qquad r\ge1\ \text{unless }z\text{ is deleted}.
```

If $`z=x`$, delete $`x`$ and take $`r=0`$. If $`x`$ is a leaf of $`X`$ and differs from $`z`$, delete its neighbor in $`X`$ and use $`x`$ alone. Otherwise we seek a nonempty small component of $`X-x`$.

No union of components of $`X-x`$ can have a limiting fraction of $`X`$ in $`[2/9,7/9]`$ along a subsequence. Indeed one of that union and its complement in $`X-x`$ avoids $`z`$, and its limiting fraction, passing to a subsequence, is still in this interval. Delete $`x`$ in the whole tree and put the chosen union and the entire exterior of $`X`$ on $`A`$. The limiting fraction on $`A`$ belongs to $`[20/27,25/27]`$, strictly inside $`[0.735,0.93]`$. This violates the old mark's budget-one restriction.

By the successive thirds in §4, $`x`$ cannot be the centroid of $`X`$. Let $`U`$ be the branch at that centroid containing $`x`$. If $`U`$ has order $`o(X)`$, any component of $`X-x`$ away from the centroid suffices. Such a component exists since $`x`$ is not a leaf. Otherwise $`U=(1/3+o(1))X`$. If $`x`$ is its centroid, any component away from the centroid of $`X`$ has order at most $`(1/9+o(1))X`$. If $`x`$ differs from the centroid of $`U`$, the component of $`U-x`$ containing that centroid has order at least $`(2/9-o(1))X`$, as it contains at least two large branches there. It must join the centroid of $`X`$ in $`X-x`$ or it would itself have a subsequential limiting fraction in the forbidden range. The parts away from the centroid of $`X`$ now total at most $`(1/9+o(1))X`$. Deleting $`x`$ and using one such part proves the required assertion.

Put $`v`$, all smaller branches and $`Y`$ on $`A`$, and use this deletion in $`X`$. The exterior contributes $`Y+N+1+r`$ to $`A`$. If $`z`$ is on $`B`$, use the old interval $`[0,e]`$ to obtain the entire new base shifted down by $`\ell'=1+r`$. If $`z`$ is on $`A`$ or deleted, use $`[-e,0]`$ to get $`\ell'=1+r+e`$. Reverse the exterior colors, using the opposite old interval, in particular $`[0,e]`$ if $`z`$ was deleted. The exterior now contributes $`X-1-r=Y-e-1-r`$ to $`A`$. The resulting upward shift is $`N+\ell'`$ in either case. These are the required conditional shifts for E, with $`2\le\ell'\le0.15H`$ for all large records. Together with (4) they give $`g+\beta'=e+3=2+\beta`$.

In these transfers the ordinary child sizes are $`n/6+o(n)`$ by §4. Shifts inherited from an old E can move them by at most $`0.15n\lt n/6`$. In the coincident cases the new extra shifts move the ordinary sizes by at most $`0.15H`$ beyond the two base translates. Since $`h=o(n)`$ all listed sizes are strictly interior. The choices of colors, the value of $`r`$ and the parameters of the new mark are independent of the demand within either copy. Thus every case contradicts the record by (2). This completes the one-copy proof and then the two-copy proof of Proposition 7. ∎

Apply U with $`w-1`$ unit factors and the two starts in Theorem 1. Now $`G=w`$ and $`\tau=B_0`$. Proposition 7 gives the first inequality of that theorem and, at $`d=0`$, the lower bound on $`N_h(w)`$.

## 6. Rigidity near the least order

We prove Theorem 2. In a current tree of order $`m`$ at budget $`i`$, write

```math
\lambda=m/3^i,\qquad B_i^*=2i+w,\qquad \delta=\lambda-B_i^*.
```

Choose $`\kappa`$ with $`2\rho/(1-\rho)\lt\kappa\lt4/9`$. Suppose for the moment that $`|\delta|\le\kappa i`$ and $`i`$ is large. Four pivotal pieces would give $`\lambda\ge4(B_i^*-2-C)/3`$ by Theorem 1. This is impossible since $`B_i^*\ge2i`$. Thus Lemma 5 gives a majority. Write $`a\le b\le c`$ for its three large branch orders and $`N`$ for the remaining branch total. Each large branch inherits a width-$`w`$ gap.

Use $`a/3^{i-1}\ge B_i^*-2-C`$ and $`b\le c`$ to obtain

```math
\frac b{3^{i-1}}\le \frac{3\lambda-a/3^{i-1}}2
             \le B_i^*-2+\frac32\delta+O(1).
```

In the branch of order $`b`$, take as predecessors the branch of order $`a`$ alone and the branch of order $`c`$ with all the smaller branches. The two inherited starts differ by $`c-a+N`$. At budget $`i-1`$ the second term in the minimum of Theorem 1 is $`(B_i^*-2)/3`$. This exceeds $`3\delta/2+O(1)`$ for large $`i`$ since $`3\kappa/2\lt2/3`$. Consequently

```math
c-a+N\le \tfrac32\delta+O(1).
```

All three orders are $`m/3+O(1+|\delta|)`$, and passing to any of them changes $`\lambda`$ by $`O((1+|\delta|)/3^{i-1})`$.

Under the temporary bound these changes sum to $`O(h3^{-(1-\rho)h})=o(1)`$ along any path up to depth $`\lfloor\rho h\rfloor`$. Thus at depth $`j`$ we have $`i=h-j`$ and $`\delta=2j+O_K(1)`$. This estimate holds up to and including a first putative failure of the temporary bound, since it only uses previous steps. It rules out such a failure by the choice of $`\kappa`$. Substitution yields the errors $`O_{K,\rho}(j+1)`$ in the original vertex counts. This proves Theorem 2. ∎

## 7. Exact gaps in ternary trees with equal-order grafts

Here we prove both directions of Theorem 3. First we show that small grafts force every prescribed size to occur. Then we use a signed count to exclude central sizes for larger grafts.

### Necessity of large grafts

Use $`k`$ complete levels and graft order $`L`$ as in Theorem 3, now allowing a budget $`h\ge k`$. Suppose $`[a,b]`$ of width $`w`$ is missing. Use $`j=0`$ ordinarily and allow $`j=1`$ if, in addition, $`a-1`$ is impossible with the root outside $`B`$ and $`b+1`$ is impossible with the root outside $`A`$. For $`k\ge1`$ we claim

```math
L\ge 3^{h-k}(w+2k-1+2j). \qquad (5)
```

For $`k=0`$ use instead $`L\ge3^h(w+1)`$ by Lemma 6.

Let $`M`$ be the common order of the three branches at the root. Deleting the root excludes $`[a-j,b+j]`$, which is strictly interior since both endpoints of the domain are attainable with the root deleted. By trimming, the interval $`[a-j,b+j+h-1]`$ contains none of $`0,M,2M,3M`$. It lies strictly between successive multiples, say $`rM`$ and $`(r+1)M`$. Assigning $`r`$ whole branches to $`A`$ and taking one variable branch therefore gives in the latter a strictly interior gap of width $`w+2j`$ at budget $`h-1`$. The zero-level bound settles $`k=1`$.

For $`k\ge2`$ and $`r=1`$ the new gap is $`[a-j-M,b+j-M]`$. It satisfies the two extra conditions at the new root. For the upper extra size keep the old root on $`B`$ and delete the attachment in the whole $`A`$-branch, leaving its other $`M-1`$ vertices on $`A`$. An extension with the new root outside $`A`$ would give $`b+j`$ in the old tree with its root on $`B`$. For the lower extra size keep the old root on $`A`$ and delete the attachment in the whole $`B`$-branch. This time the size would be $`a-j`$. Both are prohibited. Induction at $`k-1,h-1`$ with width $`w+2j`$ and the extra conditions gives (5).

Otherwise reflect if necessary so $`b+j+h-1\lt M`$. Keep the root on $`B`$, delete the root of one child branch, and put the other two whole branches on $`B`$. In the three exposed subtrees of order $`M'=(M-1)/3`$ the joint budget is $`h-1`$ and $`[a,b+j]`$ is excluded. Its upper end is at most $`M-h`$, the attainable maximum there, so the inequality is strict. The same multiples argument with $`M'`$ gives a width-$`w+j`$ gap on $`k-2`$ levels at budget $`h-1`$. For $`k=2`$ use $`3(w+j+1)\ge w+3+2j`$. For $`k\ge3`$ the induction hypothesis suffices because

```math
3(w+j+2k-5)-(w+2k-1+2j)=2w+j+4k-14\ge0.
```

This proves (5). Setting $`k=h`$ and $`j=0`$ gives the asserted necessary condition.

### Ternary digits and signs

We use the carrying argument of Bollobás, Chung and Graham [2, pp. 85–89] in the following form. An integer plus at most $`k`$ terms $`\pm r/3^j`$ with $`j\ge1`$ and $`r\in\{1,2,3\}`$ is at distance at least $`1/(2\cdot3^k)`$ from every half-integer $`z+1/2`$ with $`z`$ integral.

First carry any digit of magnitude three up one place. Combine two terms at the same position by writing their digit sum in $`[-4,4]`$ as $`u+3v`$ with $`|u|\le2,|v|\le1`$. Keep $`u`$ there and carry $`v`$ up one position, discarding zero terms and absorbing integral terms. The number of terms does not increase and the sum of their positive depths decreases. In the resulting distinct positions all magnitudes are at most two. If $`k=0`$ the assertion is immediate. For $`k\ge1`$, if position one is empty the remaining fractional sum has absolute value at most $`\sum_{j\ge2}2/3^j=1/3`$. Otherwise multiply by three and absorb the first digit. Three times a half-integer is a half-integer, so induction on $`k`$ proves the bound.

Give $`A,B`$ signs $`+1,-1`$ and extend signs to deleted vertices from their parents, starting with either sign for a deleted root. A sign change along a downward edge requires a deleted parent. Write $`\sigma_v`$ for the extended sign, $`C_v`$ for the children of opposite sign, and $`m_u`$ for the order of the descendant subtree rooted at $`u`$. The imbalance before extension is

```math
\Delta=|A|-|B|=\sigma_{\mathrm{root}}n
 -\sum_{v\in D}\sigma_v\left(1+2\sum_{u\in C_v}m_u\right). \qquad (6)
```

Indeed telescope the sign of each vertex along its path from the root. Every change contributes on the entire subtree below it. Subtracting the signs at deleted vertices gives the units in (6). This works also for nested deletions.

### A central gap

Return to $`h`$ levels and exactly $`h`$ deletions. Assume $`L\ge2h`$ and reverse signs if necessary so the root has extended sign $`+1`$. Let $`t`$ deletions be at depth at least $`h`$. The other $`h-t`$ deletions are called upper deletions. For each of these put $`j=1+\mathop{\mathrm{depth}}(v)`$ and $`r=|C_v|`$. Each switching child has order $`(L+1/2)3^{h-j}-1/2`$. Thus the root term and the upper deletions in (6) give

```math
(L+\tfrac12)Q-\tfrac12+\sum_{\mathrm{upper}}\sigma_v(r-1),
\qquad Q=3^h-2\sum_{\mathrm{upper}}\sigma_v r3^{h-j}.
```

The integer $`Q`$ is odd and $`|Q|\ge3^t`$ by applying the digit bound to $`(3^h-Q)/(2\cdot3^h)`$ with at most $`h-t`$ terms. Each lower deletion contributes at most $`2L-1`$ in absolute value, since the switching subtrees are disjoint within a single graft and omit their parent. We claim in every case that

```math
|\Delta|\ge L-2h+2. \qquad (7)
```

For $`t\ge1`$, bounding each upper error by two gives

```math
|\Delta|\ge(3^t-2t)L+(3^t-1)/2-2h+3t\ge L-2h+4.
```

For $`t=0`$ and $`|Q|\ge3`$ the bound is at least $`3L+1-2h`$. If $`Q=1`$, at least one upper deletion has $`\sigma_v=+1`$ and $`r\ge1`$, so the error sum is at least $`-2(h-1)`$. The leading expression before this sum equals $`L`$. If $`Q=-1`$, reduction modulo three shows that some term at $`j=h`$ has $`r=1`$ or $`2`$. The error sum is then at most $`2h-1`$, and the leading expression equals $`-L-1`$. These prove (7).

Since $`n-h\equiv L\pmod2`$, the central sizes with $`|2s-(n-h)|\le L-2h`$ form an interval of exactly $`L-2h+1`$ integers. They are all excluded by (7). Together with (5) this proves the gap criterion. Choosing $`L=2h+w-1`$ gives the upper bound in Theorem 1.

For a complete ternary tree of depth $`b\ge1`$ and budget $`1\le k\le b`$, the graft order is $`(3^{b-k+1}-1)/2`$. All sizes occur precisely when this is at most $`2k-1`$. Budget zero fails by connectivity and budget $`b`$ works. This proves the peak formula in Theorem 3. The single vertex has peak zero. ∎

Bonato, Mandic, Marbach and Ritchie [4] study the peak for complete trees and give bounds of order $`b-\log_3 b+O(1)`$ in the ternary case. The formula above gives peak three at depth four. The lower endpoint printed in their Theorem 5 in version 1 would give $`5-\log_3 8>3`$. The weaker lower estimate in their detailed Theorem 15 is compatible with the formula here.

## 8. Bounds at each order

Here we refine the recursively balanced construction of Bollobás, Chung and Graham [2, p. 89]. Given an order $`n`$, divide the $`n-1`$ nonroot vertices as evenly as possible among three child subtrees and repeat, omitting empty subtrees. Give a subtree of order $`m`$ mass $`m+1/2`$. Include virtual empty parts of mass $`1/2`$ when comparing the three masses. Their sum is the parent mass, and each differs from one third of it by at most $`2/3`$.

Put $`M=n+1/2`$. At depth $`j`$ the mass differs from $`M/3^j`$ by less than one, by summing the geometric series of rounding errors. For two children in one split, the sum of their mass errors has absolute value less than $`4/3`$. It is two thirds of the parent error plus the negative of the third child's rounding error. For three children the sum is the parent error.

Use (6) with $`k`$ deletions and extended root sign positive. For a deletion at depth $`j-1`$ with $`r`$ switching children, its contribution is

```math
-2\sigma_v r M/3^j+\sigma_v(r-1)
                  -2\sigma_v\sum_{u\in C_v}\epsilon_u,
```

where $`\epsilon_u`$ is the child's mass error. The last two terms together have absolute value at most four in all four cases $`r=0,1,2,3`$, by the bounds just proved. Applying the digit bound to the sum of the leading terms with the root contribution gives

```math
|\Delta|\ge M/3^k-1/2-4k.
```

If $`M>(4k+3/2)3^k`$, even the most balanced size is missing. Thus $`p(n)\ge K+1`$ for the integer in Theorem 4. Maximality gives $`M\le(4K+11/2)3^{K+1}`$. For large $`K`$ this is less than $`(2(K+2)+1-C)3^{K+2}`$. By Theorem 1 no tree of this order has a gap at budget $`K+2`$. The same comparison at $`K+1`$ works under the additional hypothesis $`n\le(2-\varepsilon)(K+1)3^{K+1}`$. This gives the two alternatives and the stated one-value range.

The inequalities defining $`K`$ give $`n\asymp K3^K`$ as $`n\to\infty`$. Taking logarithms first gives $`K\sim\log_3 n`$ and then $`K=\log_3 n-\log_3\log_3 n+O(1)`$. In particular,

```math
f(n)=n-\log_3 n+\log_3\log_3 n+O(1).
```

Take $`h=p(n)-1`$. Some tree has a gap at this budget, so $`n\ge(2h+1-C)3^h`$. Since $`h\sim\log_3 n`$, taking logarithms gives the upper limit $`1-\log_3 2`$ for the centered expression of Theorem 4. Conversely the orders $`n=(2h+1/2)3^h-1/2`$ from Theorem 3 satisfy $`p(n)\ge h+1`$ and give the matching lower limit along this sequence.

The peak need not increase with the order. On seven vertices take three paths of length two from a common center. Deleting the center gives only even sizes. Deleting an interior vertex of a path leaves component orders one and five, and deleting a leaf leaves a connected tree. Hence size three is missing.

On eight vertices every tree attains sizes one, two and three at cost one, which suffices by reflection. A leaf gives size one by deleting its neighbor. Root the tree and take a deepest nonleaf $`v`$. If it has two or more children, delete $`v`$ to isolate two leaves. If it has just one child, delete the parent of $`v`$ to isolate the two-vertex subtree at $`v`$. For size three take a centroid, obtained by moving toward a branch larger than half as long as one exists. Each move leaves less than half behind, so the process ends. If the largest branch has order four or three, use it or its complement among the seven vertices. Otherwise the parts are ones and twos with odd sum seven, and some subfamily sums to three. Thus $`p(7)\ge2`$ whereas $`p(8)=1`$.

## 9. An exact exponential recurrence

We finish Theorem 4 with a procedure that decides whether any tree of order $`n`$ misses a given positive split $`(a,b)`$. Here unused vertices may be discarded without specifying their number in advance. A diagram records the attainable pairs $`(|A|,|B|)`$ of disjoint sets with no edge between them. It is downward closed in the coordinatewise order. Use $`+`$ for the sum of sets of pairs, $`C^*`$ for the transpose of $`C`$, and $`\{(0,0)\}`$ for an empty sum.

### A reduction for witnesses

Suppose a tree misses $`(a,b)`$. If a leaf $`u`$ has a neighbor $`v`$ of degree at least three, choose any other neighbor $`w`$ of $`v`$. Keep $`vu`$ and replace $`vw`$ by $`uw`$, moving the entire branch at $`w`$. The result is a tree. Any successful assignment in it works in the old tree unless $`v,w`$ have opposite colors. In this event $`u`$, adjacent to both, is unused. Give $`u`$ the former color of $`v`$ and leave $`v`$ unused. This preserves both counts and works on every old edge, since $`u`$ was a leaf. So failure persists. The leaf count drops by one because $`u`$ now has degree two and $`v`$ still has degree at least two.

Iteration for $`n\ge3`$ leaves every neighbor of a leaf of degree two. After deleting any pivot and rooting each component at its neighbor of the pivot, a leaf child is an original leaf. Its parent has one edge toward the pivot and thus no other child. This is the restriction used in the recursion.

### Rooted trees and forests

For $`n=2,3`$ return $`1,2`$ respectively. For $`4\le n\lt9`$ set $`t=1`$, and for $`n\ge9`$ take $`t=\lceil27n/125\rceil`$. Then $`3t\le n`$. Compute collections through index $`n-1-t`$.

Let $`\mathcal C_j`$ be the collection of diagrams of rooted trees of order $`j`$ in which no leaf child has a sibling, with the root barred from $`A`$. Start with the single diagram $`\{(0,0),(0,1)\}`$ at $`j=1`$. For each $`j\ge2`$ take the integer partitions of $`j-1`$ into parts at least two, allowing the partition $`(1)`$ at $`j=2`$. For each part $`i`$ select a diagram $`C`$ from $`\mathcal C_i`$, with repetition allowed. Over the selected diagrams form

```math
P=\sum C,\qquad Q=\sum(C\cup C^*).
```

Insert the diagram $`Q\cup((0,1)+P)`$ into $`\mathcal C_j`$, keeping distinct outputs. Here $`(0,1)+P`$ translates each point. Indeed $`C\cup C^*`$ removes the root restriction by interchanging sides. An unused new root allows all the children to be unrestricted, giving $`Q`$. A new root on $`B`$ bars each child root from $`A`$, giving $`(0,1)+P`$. This also proves by induction that all generated diagrams have realizations.

For forests of order $`j`$ use partitions of $`j`$ with all parts allowed, including singleton components. Include the empty partition at $`j=0`$. Use the same sums to form the collection $`\mathcal R_j`$ of pairs $`(P,Q)`$, recording also the number of parts $`r`$. Here $`P`$ bars every component root from $`A`$, and $`Q=Q^*`$ is unrestricted. The choices on different components are independent.

Root a reduced witness arbitrarily and take a deepest vertex with descendant subtree of order greater than $`t`$. The child subtrees have orders at most $`t`$ and total at least $`t`$. Add whole child subtrees until the order $`m`$ first reaches $`t`$. Then $`t\le m\le2t-1`$. Taking this vertex as pivot gives two rooted forests of orders $`m,n-1-m`$, both at most $`n-1-t`$. This explains the range of indices and shows that every failure has a representation by the two forest collections.

### The query

For each $`t\le m\le2t-1`$, tabulate whether some small forest pair $`(P,Q)`$ in $`\mathcal R_m`$ satisfies $`P\subseteq U`$ and $`Q\subseteq V`$, for downward closed constraints $`U,V`$ in $`[0,m]^2`$ with $`V=V^*`$. The compressed form of this table is described below.

Given $`a,b\ge1`$ with $`a+b\le n`$, try every such $`m`$ and every large forest pair $`(P',Q')`$ in $`\mathcal R_{n-1-m}`$. Write $`s_+=\max(s,0)`$. Include $`(x,y)`$ in $`U`$ exactly when $`P'`$ contains neither of the pairs

```math
\big((a-x)_+,(b-1-y)_+\big),\qquad
\big((b-x)_+,(a-1-y)_+\big).
```

Let $`V_0`$ consist of the points with $`((a-x)_+,(b-y)_+)\notin Q'`$, and set $`V=V_0\cap V_0^*`$. All constraints are downward closed by monotonicity of the remaining demands.

The two tests against $`P'`$ concern the pivot on $`B`$ and, after exchanging colors, on $`A`$. The test against $`Q'`$ concerns the unused pivot. The positive parts permit trimming any excess independently. Since $`Q`$ is symmetric, containment in $`V_0`$ is equivalent to containment in $`V`$. Thus a true table answer says that all three ways of using the pivot fail. Conversely, joining realizing representatives of the two forest pairs through a pivot gives an actual tree missing $`(a,b)`$. The reduction proved that some query must be true whenever any tree misses the pair.

Return the least failed total $`a+b`$ minus one. There is a failure at total $`n`$ by connectivity. Every failure extends to larger totals by increasing a part, since any success could be trimmed. This proves exactness.

### Counting the forests

Count unordered rooted shapes of order at least two satisfying the leaf restriction by an ordinary generating function $`F`$. At a root there is either one leaf child or a nonempty multiset of nontrivial children. Hence

```math
F(x)=x^2+x\left(\exp\left(\sum_{i\ge1} F(x^i)/i\right)-1\right).
```

Indeed each allowed child type of order $`s`$ contributes a geometric factor $`(1-x^s)^{-1}`$ to the multiset series. Taking logarithms gives the sum in the exponent. The forest series is $`\exp(\sum_{i\ge1} F(x^i)/i)/(1-x)`$ because singleton parts are allowed there.

Both series are finite at $`x=9/20`$. To justify the substitution, truncate by height, starting with no nontrivial trees. On $`0\le y\le x^2`$ the inductive bound $`F(y)\le1.5y^2`$ on the previous height bounds the next value by

```math
y^2+y\big((1-y^2)^{-3/2}-1\big)\le y^2+2y^3\le1.5y^2.
```

The first inequality follows from the derivative of $`(1-u)^{-3/2}`$ on $`[0,x^4]`$, bounded by two. At $`x`$ the exponent tail for $`i\ge2`$ is at most $`0.75x^4/(1-x^2)\lt0.04`$. A bound of $`0.76`$ at the previous height therefore gives at most $`x^2+x(\exp(0.8)-1)\lt0.76`$ at the next, using $`\exp(0.8)\lt2.23`$. Monotone convergence proves finiteness.

The number of forests at order $`j`$ is thus $`O((20/9)^j)`$. Fixing a rooted representative of each diagram injects the unordered input selections into these forests. Enumerate partitions and take diagrams of equal order in nondecreasing order, so multiplicities cause no extra factorial factor. Each partition has choices, since paths rooted at one end suffice, and each selection prefix extends to a full selection. Pair sums, membership tests and deduplication by tries on incidence vectors take polynomial overhead. Forest and tree generation through the required index therefore costs $`n^{O(1)}(20/9)^{n-1-t}`$.

### Compressing the small table

Fix $`m`$ and the number $`r`$ of roots. For $`P`$ let $`d=m-r`$, and for $`Q`$ let $`d=m`$. Both diagrams contain the axes through $`(d,0),(0,m)`$, lie in $`[0,d]\times[0,m]`$ and satisfy $`x+y\le m`$. They have two more closure rules,

```math
(x,y)\ \Longrightarrow\ (x+1,\max(0,y-2)) \quad (x\lt d),
```

```math
(x,y)\ \Longrightarrow\ (\max(0,x-2),y+1) \quad (y\lt m).
```

For the first rule in $`P`$, if $`B`$ contains a nonroot, some component induced by $`B`$ has a nonroot of degree at most one there. Indeed each component has at most one forest root, and a nontrivial tree has two leaves. Move that nonroot to $`A`$ and discard its possible neighbor in $`B`$. If $`B`$ consists only of roots, $`x\lt d`$ leaves an unused nonroot, adjacent to at most one root. Use it and discard that neighbor if necessary. For the second rule move a leaf or isolated vertex of the forest induced by $`A`$ into $`B`$ and discard its possible neighbor in $`A`$, or take any unused vertex if $`A`$ is empty. Trim surplus vertices as needed. The unrestricted diagram $`Q`$ admits both moves without root constraints.

Enumerate all pairs of diagrams satisfying these conditions and downward closure, imposing symmetry on the second. For a diagram encode its column heights by a path from $`(0,m)`$ to $`(d,0)`$. Before stepping right to column $`x`$, drop to its maximum height. After the last step drop to zero. All downward runs other than the final drop have length at most two by the first rule. All horizontal runs have length at most two. In fact three successive right steps reach three columns of equal height $`y\lt m`$ and the second rule applied in the last forces height at least $`y+1`$ in the first. The case $`d=0`$ is included by allowing the final drop alone.

Put $`\varphi=(1+\sqrt5)/2`$. Compositions into ones and twos have count $`O(\varphi^s)`$ at length $`s`$ by the two-term recurrence. Allowing the final drop separately gives at most $`m^{O(1)}\varphi^{2m}`$ paths for the first diagram. For the second, the last column has height zero by the triangle condition. Reflection reverses the path and interchanges the step types, so the first $`m`$ steps determine it. There are at most $`m^{O(1)}\varphi^m`$ choices. These bounds also suffice for enumeration by generating run lengths and filtering.

For each pair of query constraints project to the greatest admissible subpair for this $`r`$, if one exists. Truncate to the permitted domains and triangles. Repeatedly remove a point if a consequence of downward closure, either displayed rule or the required symmetry is absent. Reject if a mandatory axis point is lost. No admissible subpair can lose a point by these removals, and the surviving pair satisfies all requirements. Thus projection preserves the inclusion query.

Seed the table with the realized pairs from $`\mathcal R_m`$ having $`r`$ parts. From each admissible pair make downward edges by removing any one point in either diagram and projecting, when possible. Every smaller admissible pair is reachable, since removing a point outside it preserves it through projection and strictly decreases total area. Propagate true entries in reverse along the edges, in increasing area. The entry at a projected query now says exactly whether it contains a realized pair. Take the disjunction over $`r`$. Projection, generating the edges for each entry and looking up a query by its projected incidence vector cost only polynomial time per entry or query.

The tables thus cost $`n^{O(1)}\varphi^{6t}`$. Iterating over totals, positive pairs and forest orders adds polynomial factors to the table and forest costs. With the stated choice of $`t`$ the two exponential bases are

```math
(20/9)^{98/125}\lt1.88,\qquad
\varphi^{162/125}\lt1.88.
```

This proves the running-time bound of Theorem 4. The method can require exponential storage. ∎

## References

[1] P. Erdős, R. J. Faudree, C. C. Rousseau and R. H. Schelp, *An extremal problem for complete bipartite graphs*, Studia Scientiarum Mathematicarum Hungarica 23 (1988), 319–326. The definition is on p. 319, <https://users.renyi.hu/~p_erdos/1988-03.pdf#page=1>. Problem 2 is on p. 325, <https://users.renyi.hu/~p_erdos/1988-03.pdf#page=7>.

[2] B. Bollobás, F. R. K. Chung and R. L. Graham, *On complete bipartite subgraphs contained in spanning tree complements*, Studies in Pure Mathematics (1983), 83–90, <https://doi.org/10.1007/978-3-0348-5438-2_8>. See the leading asymptotic on p. 84, <https://fanchung.ucsd.edu/mypaps/fanpap/27bipartite.pdf#page=2>, the signed sums and carries on pp. 85–88, <https://fanchung.ucsd.edu/mypaps/fanpap/27bipartite.pdf#page=3>, and the balanced construction on p. 89, <https://fanchung.ucsd.edu/mypaps/fanpap/27bipartite.pdf#page=7>.

[3] U. Brandes and D. Fleischer, *Vertex Bisection is Hard, too*, Journal of Graph Algorithms and Applications 13 (2009), 119–131. See Theorem 4 on p. 125, <https://jgaa.info/index.php/jgaa/article/download/paper179/2778/2585#page=7>, and Algorithm 1 on p. 126, <https://jgaa.info/index.php/jgaa/article/download/paper179/2778/2585#page=8>.

[4] A. Bonato, L. Mandic, T. G. Marbach and M. Ritchie, *The isoperimetric peak of complete trees*, arXiv:2406.12989v1 (2024). See Theorem 5, <https://arxiv.org/pdf/2406.12989v1#page=2>, Theorem 15, <https://arxiv.org/pdf/2406.12989v1#page=13>, and Theorem 19, <https://arxiv.org/pdf/2406.12989v1#page=16>.
