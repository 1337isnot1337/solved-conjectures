# A matching for simultaneous shortenings

Here is the word construction for the [improved asymptotic bound](rate.md). The marks come from triangle cycles of a minimum assignment. We use two schedules. In one, a matched pair supplies a place to visit a source. In the other, several letters move during a single visit to supply witnesses for a source.

## Setup

Use the [maximizing orientation](pairs.md#choosing-an-orientation) with source set $`A`$, remaining set $`B`$, order $`\preceq`$ and costs $`c`$. The number of sources is the minimum assignment cost $`q`$. Fix a minimum assignment $`\pi`$ with the fewest cycles. Its arcs have cost one into $`A`$ and zero into $`B`$. A swap of successors in different cycles costs strictly more.

Suppose one cycle $`H`$ has cost greater than half its length. All other cycles are light, of cost strictly less than half their length. This follows from [the pairwise density inequality](blocks.md#costs-per-vertex). Assume there are no three consecutive sources on $`H`$. The [counting argument](rate.md) explains this choice.

Write $`S`$ for the sources on $`H`$ with successor in $`A`$, and $`F=\pi(S)`$. They are disjoint. Write $`U`$ for the other sources on $`H`$. For $`a\in F`$ let $`t_a=\pi(a)\in B`$, and put

```math
 F_0=\{a\in F:\pi(t_a)\in S\}.
```

Call a light cycle of length three a triangle. Its cyclic order is $`p_i,y_i,v_i`$ with $`p_i\in A`$ and $`y_i,v_i\in B`$. The three vertices form a clique with $`p_i\prec y_i\prec v_i`$. Indeed the cycle has cost one, so every pair has opposite costs summing to one by shortcutting. Let $`p'`$ be the number of sources in all other light cycles.

We will use the following facts.

1. For $`s\in S`$ and every triangle, $`s\not\prec y_i`$ and $`c(v_i,\pi(s))=2`$. Swap successors of $`s,p_i`$ or of $`s,v_i`$ respectively. Thus every $`a\in F`$ lies strictly below every $`v_i`$ and is nonadjacent to it.
2. For $`a\in F_0`$, $`t_a`$ is incomparable with all $`y_i,v_i`$. Swapping successors of $`a,y_i`$ rules out $`y_i\prec t_a`$ by fact 1. Swapping successors of $`t_a,y_i`$ rules out $`t_a\prec v_i`$, since $`\pi(t_a)\in S`$ and $`c(y_i,\pi(t_a))=1`$. Also, if $`a\prec y_i`$, swapping successors of $`a,p_i`$ shows $`c(p_i,t_a)=1`$.
3. For distinct triangles, $`v_i\not\prec y_j`$, by swapping successors of $`v_i,p_j`$. On the triangle indices put an arrow $`i\to j`$ for distinct indices with $`p_i\prec y_j`$. These arrows are acyclic. A directed cycle would allow us to reassign the successors of the corresponding $`p_i`$ to the next $`y_j`$ in cyclic order, combining their cycles at no cost.

## Matching lemma

Suppose a set $`W`$ of triangle indices satisfies, for distinct $`i,j\in W`$,

```math
 c(y_i,v_j)=1,\qquad c(v_i,p_j)=2.
 \tag{1}
```

In particular all vertices of $`\{y_i,v_i\}`$ and $`\{y_j,v_j\}`$ are incomparable across the two pairs by fact 3. Make a bipartite graph on $`F_0,W`$ with edges $`ai`$ when $`a\prec y_i`$. Take any maximal matching of size $`j`$. Then

```math
 \begin{aligned}
 R(G)&\le |B|+3-j+|U|+p',
 \\ R(G)&\le |B|+3-\min\{|W|-j,|F_0|\}+|U|+p'+j+|F\setminus F_0|.
 \end{aligned}
 \tag{2}
```

### Schedules

Use the [adjustment of costs](neighborhood.md#choosing-the-costs-at-the-antichain) separately on a set $`X`$ of sources specified below. That is, for $`a\in X`$ make $`D(a,u)=0`$ and $`D(u,a)=2`$ for each $`u\in B`$ not at or below any neighbor of $`a`$. Elsewhere take $`D=c`$. The proof of the adjustment works for any subset of the sources. It changes no edge costs. Use the vectors

```math
 P_z=D(z,\cdot),\qquad M_z=2\mathbf1-D(\cdot,z).
```

All interpolations require just the edge inequalities from [the tour lemma](tour.md). These vectors satisfy them, as do their translates and coordinatewise maxima. The same holds for vectors formed with $`c`$ instead of $`D`$. Visiting $`P_z`$ and $`M_z`$ at the same level means visiting those vectors in order with the level added to each coordinate. We call this a full visit. Its interior consists of two copies of $`z`$ enclosing just its neighbors once each.

In both schedules select a set $`I\subseteq W`$. We call $`y_i`$ for $`i\in I`$ the marks. A triangle block has one level and handles $`y_i,v_i`$ together. Each such block has an associated distinct letter $`t_a`$ with $`a\in F_0`$, called its separator. Each separator has a full visit on a level of its own.

- **Matched schedule.** Take the matched indices as $`I`$ with their matched separators. Take $`X=S`$. For each selected index visit its separator first, and on the next level visit $`P_{p_i}`$ followed by the triangle block.
- **Unmatched schedule.** Take $`\min\{|W|-j,|F_0|\}`$ unmatched indices as $`I`$, assigning arbitrary distinct separators. Take $`X`$ to be $`S`$ together with the unmatched members of $`F_0`$. For each selected index use its triangle block followed on the next level by its separator.

In either case **no member of $`X`$ precedes any mark** in the original order, by fact 1 and maximality of the matching. This last property concerns $`c`$, before the adjustment.

Start this part at zero. Take the indicated pairs of levels in any order with levels starting at zero and increasing by one. Both constructions start the triangle block at $`P_{y_i}`$. In the matched schedule the preceding $`P_{p_i}`$ fits at that same level since $`p_i\prec y_i`$, and the step from the previous $`M_{t_a}`$ needs just one by fact 2. All transitions between a separator and an endpoint $`P_{y_i}`$ or $`M_{v_i}`$ on the other level work by incomparability and the formula $`2-D(b,a)`$ for the shift from $`M_a`$ to $`P_b`$. We check the modified endpoint in the unmatched schedule below.

Use up to two more parts, each starting at equal counts. Within each part levels start at zero relative to those counts and increase by one. In both parts the letter with a full visit is the only member of $`B`$ charged for the level.

- For the triangles outside $`I`$, in a topological order of the arrows in fact 3, take $`P_{p_i},P_{y_i},M_{y_i}`$ at one level per triangle. From an earlier position $`y_i`$ in this list to the next source $`p_k`$ the shift needed from $`M_{y_i}`$ to $`P_{p_k}`$ is one since $`p_k\not\prec y_i`$.
- Give all remaining vertices of $`B`$ a full visit each in a linear extension of their order. This includes $`v_i`$ for every triangle outside $`I`$.

Each nonempty part with $`h`$ levels can finish at equal counts $`h+1`$ above where it began, since no coordinate exceeds two above its level. Omit empty parts. The first part and the two just described have $`|B|-|I|`$ levels in total.

A source outside $`X`$ is called paid if it belongs to $`U`$ or to a light cycle other than a triangle. In the unmatched schedule also count every source of $`F\setminus X`$ as paid. Add a part visiting the $`P`$ vectors of the paid sources, costing one per such source. This works because each such vector has entries zero and one, and the part starts and ends at equal counts. These costs give (2). If $`I`$ is empty the bound already follows from [the one-copy saving](half.md#the-one-copy-improvement), so suppose henceforth that the first part is nonempty.

## The triangle blocks

Subtract the common level throughout a block, and write $`u=y_i,v=v_i`$.

### Matched schedule

Here we aim to put $`u`$ ahead of any incomparable source of $`F`$. This can postpone the second move of that source until after the first move of $`v`$. We must recover a witness for its missing edge to $`v`$ elsewhere.

Let $`J`$ consist of the sources $`a`$ with $`D(v,a)=2`$, **except** members of $`F`$ incomparable with $`u`$. Put

```math
 Q=\max\big(\{P_u\}\cup
       \{2\mathbf1-D(\cdot,a):a\in J\}\big).
```

Use the route

```math
 P_u,\quad Q,\quad \max(Q,M_u),\quad M_v .
```

Indeed $`Q\le P_v`$ by the triangle inequality, and $`M_u\le M_v`$. At $`Q`$ the count of $`v`$ is zero and the members of $`J`$ have count two. At $`\max(Q,M_u)`$ the count of $`u`$ is two, while every excluded member of $`F`$ still has count one by incomparability and mutual costs one on $`A`$.

### Unmatched schedule

Here we need a place for every other mark incomparable with $`p_i`$ to get ahead of $`p_i`$. Put

```math
 Q=\max\big(\{P_v\}\cup
 \{2\mathbf1-c(\cdot,y_k): k\in I,\ y_k\text{ incomparable with }p_i\}\big).
```

The added terms deliberately use the **original** costs. Use the route

```math
 P_u,\quad P_v,\quad Q,\quad \max(Q,M_u),\quad \max(Q,M_v).
```

This is increasing. Every added term has value at most one at all members of $`X`$ since none precedes any mark. Thus $`Q`$ agrees there with $`P_v`$. At $`Q`$ every indicated mark has count two and $`p_i`$ has count one. The final vector fits below $`P_{t_a}+\mathbf1`$ for the next separator. This holds for $`M_v`$ by fact 2, hence also for $`P_v`$. For an added term we use

```math
 c(t_a,z)+c(z,y_k)\ge c(t_a,y_k)=1 .
```

For $`z\in A`$ the adjustment can only increase $`c(t_a,z)`$ and it leaves the other coordinates of the row unchanged.

## Verifying all the nonedges

Every edge alternates by the count inequalities. Each nonedge involving a vertex with a full visit is witnessed by the two extremes at its two vectors. We detail the rest, including the order requirements inside those full visits.

**Pairs in $`B`$.** In the unmatched schedule every vertex of $`B`$ has its $`P`$ vector, which suffices by the opposite-cost sums. In the matched schedule the only pairs left to check are between triangles of $`I`$. The marks have their $`P`$ vectors, and the $`v_i`$ have their $`M`$ vectors, handling pairs of the same kind. For $`i\ne k`$, the count of $`v_k`$ exceeds that of $`y_i`$ by one at $`P_{y_i}`$, while $`P_{y_k}`$ gives the opposite difference, by (1). Within each selected pair there is an edge.

**Pairs within $`A`$.** Start the first part with one copy of each source. This fits below the first vector in either schedule since its row index is in $`B`$. Use reverse order of their last copies. All sources occur at least twice, and the order of this prefix does not affect the count vector where it ends. Thus no two sources alternate.

**Sources with a $`P`$ vector.** These include the paid sources, the sources of the triangles outside $`I`$ and, in the matched schedule, the $`p_i`$ for $`i\in I`$. Nonedges with the marks are covered by the two $`P`$ vectors. The same applies to the $`v_i`$ in the unmatched schedule. For $`a`$ one of these sources and $`av_i`$ missing in the matched schedule, $`P_a`$ gives one extreme. For the other, use $`Q`$ when $`D(v_i,a)=2`$ and $`P_{y_i}`$ otherwise. In the latter case $`a`$ is incomparable with $`v_i`$, hence also with $`y_i`$, and its count is one when $`v_i`$ has count zero.

**The $`p_i`$ of the unmatched schedule.** If $`p_i y_k`$ is missing, the difference at $`P_{y_k}`$ either already differs from initial equality by two or puts $`p_i`$ one ahead. In the latter case they are incomparable and $`Q`$ in block $`i`$ puts $`y_k`$ one ahead. For $`k\ne i`$, (1) puts $`p_i`$ two ahead of $`v_k`$ at $`P_{v_k}`$.

**Members of $`F`$ in the matched schedule.** Each missing pair with a mark is handled by $`P_u`$ and either initial equality or $`\max(Q,M_u)`$ as shown above. For $`a\in F`$, fact 1 gives $`a\prec v`$ with a missing edge. We have equality initially and count difference two at $`Q`$ unless $`a`$ was excluded from $`J`$. In that case take any interior vertex $`z`$ of a directed path from $`a`$ to $`v`$. It is not $`u`$ since $`a`$ is incomparable with $`u`$. It cannot lie in any other selected pair by (1), so it has a full visit. If $`az`$ is missing, $`P_z`$ gives counts two and zero at $`a,v`$. If $`zv`$ is missing, $`M_z`$ does so. If both edges are present, require $`a`$ before $`v`$ within the visit to $`z`$. As $`a`$ enters the visit one ahead of $`v`$, this gives the needed two.

**Members of $`X`$ in either schedule.** For $`a\in X`$ and $`av`$ missing, use initial equality and the count difference two at $`Q`$ if $`D(v,a)=2`$. Otherwise $`a`$ has count one and $`v`$ zero at $`P_u`$, while at the end of the block $`a`$ has count one and $`v`$ two. In the unmatched schedule the maximum with $`Q`$ does not change these final counts, since $`Q(a)=P_v(a)`$ and $`M_v(v)=2`$.

For $`au`$ missing, if $`D(u,a)=2`$ use $`P_u`$ and initial equality. Otherwise $`P_u`$ puts $`a`$ one ahead, and some neighbor $`z`$ of $`a`$ lies strictly above $`u`$ by the adjustment. If $`z=v`$ then $`\max(Q,M_u)`$ puts $`u`$ one ahead, since $`a`$ is adjacent to $`v`$ and in either schedule $`Q(a)=1`$. Otherwise $`z`$ is outside the selected pairs by (1). If $`uz`$ is missing use $`P_z`$, at which $`u`$ has count two and $`a`$ count one. If $`uz`$ is present require $`u`$ before $`a`$ within the full visit to $`z`$.

### Simultaneous orders

At a full visit the neighbors each move once between the two moves of the central letter. An inequality tight at the start may prescribe one neighbor before another. Any path of such requirements implies a tight direct inequality by the triangle inequality, and this can occur only on edges, as in [the earlier proof](neighborhood.md#which-pairs-are-witnessed).

The extra requirements go from $`F`$ to selected upper letters $`v_i`$ in the matched schedule, or from marks $`y_i`$ to $`X`$ in either schedule. No tight path can go from such a $`v_i`$ to $`F`$, or from $`X`$ to a mark, by the nonadjacencies. A cycle using both kinds would need a tight path from $`X=S`$ to $`F`$, also impossible since these are distinct sources. Thus all the requirements can be met at once. This completes the word proof.

## Word checks

Run [check_triangles.py](check_triangles.py) with Python 3 and assertions enabled. It uses graphs with a high cycle, two unselected triangles, and one to five selected triangles, with ten fixed seeds for each schedule at each size. The test checks semi-transitivity, the source set, the assignment cost meeting the source lower bound, condition (1), every word multiplicity and every two-letter projection. The 100 words for these schedules have orders 18 through 42. The same program also checks 150 words for the [paired-triangle extension](paired-triangles.md). These tests exercise the schedules under their local hypotheses. They do not check minimum cycle count or the general bound by enumeration.

Research toward [issue 1451](https://github.com/1337isnot1337/solved-conjectures/issues/1451), 12 December 2026. Written argument without independent review or Lean verification.
