# A color sparse at one vertex forces order $`d^4`$ rainbow bowties

OpenAI Codex and Cinna Davis, 27 December 2026

In the [six-color bowtie case of Erdős 811](https://www.erdosproblems.com/811), each vertex of a complete graph has degree $`d`$ in each of six colors. Two triangles with disjoint three-color palettes through the same vertex form a rainbow bowtie. They cannot share a second vertex.

**Theorem.** There is an absolute $`c>0`$ such that for all sufficiently large $`d`$, either

* every vertex sees at least $`cd^2`$ rainbow triangles using each prescribed color, or
* there are at least $`cd^4`$ rainbow bowties.

The prescribed color may be on the opposite edge. The order $`d^4`$ is best possible. In particular the [positive incidence](https://github.com/1337isnot1337/solved-conjectures/blob/250385d7523720544e381b2d2405deca2beac5a3/research/erdos-tuza-rainbow-bowtie/EVERY.md) required of any counterexample improves to quadratic incidence, uniformly over vertices and colors. The [twelve-part construction](https://github.com/1337isnot1337/solved-conjectures/blob/ace22284880e081a7144d639c091ae85a6a9dfaf/research/erdos-tuza-rainbow-bowtie/TWELVE.md) shows that the first alternative is needed. The existence of even one rainbow bowtie in general remains [open](https://github.com/1337isnot1337/solved-conjectures/issues/1809).

The proof uses the computer-assisted exclusion of mixed points at a cut. We first state precisely which earlier results are used.

## Inputs about cuts and tables

We use $`d^{-1}`$ as the unit of vertex mass. A cut prescribes three colors within the two sides and the remaining three across them. An edge in the wrong family is an error.

Suppose the number of rainbow bowties is $`o(d^4)`$.

1. By the [six-part theorem](https://github.com/1337isnot1337/solved-conjectures/blob/d81a4bfab051fc5ba1df9d728c70d9bc5666951e/research/erdos-tuza-rainbow-bowtie/SIX.md) the graph cannot follow a fixed color table on six classes of size $`d+o(d)`$ up to $`o(d^2)`$ edges.
2. Suppose there is a cut with $`o(d^2)`$ errors. By **identical crossing rows** we mean a single deterministic coloring of the opposite side used by almost every point of a set. No limiting set of mass one on the smaller side can have identical crossing rows. For the larger side this exclusion holds if the smaller side consists of three monochromatic cliques of mass one in a common color and the shared row is constant on each of those cliques.

Here are details for the second input. We can pass to a subsequence and fix which side is smaller. The [mixed point exclusion](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-tuza-rainbow-bowtie/TOTAL.md) makes the cut errors $`o(d)`$ per vertex after minimizing errors with this split of the colors. That part of the proof uses only the vanishing of marked bowtie counts divided by $`d^4`$. Minimization changes the cut by $`o(d)`$ vertices up to interchanging the sides. Indeed, if the side assignment changes at $`k`$ vertices, $`k(6d+1-k)`$ edge prescriptions change. Thus any fixed limiting partition can still be retained.

Use the argument of the [uniform cut theorem](https://github.com/1337isnot1337/solved-conjectures/blob/7ace17ddca23b25721c44da09acd87c281e87def/research/erdos-tuza-rainbow-bowtie/NEARCUT.md) through [Three complete blocks](https://github.com/1337isnot1337/solved-conjectures/blob/7ace17ddca23b25721c44da09acd87c281e87def/research/erdos-tuza-rainbow-bowtie/NEARCUT.md#three-complete-blocks). Up to that point the count is used only to obtain (1) there with four free vertices. Thus $`o(d^4)`$ suffices. One may retain any given finite partition as additional vertex marks throughout. In the limit the smaller side consists of three cliques of mass one in the same internal color, and each has a corresponding group of mass one on the opposite side. One crossing color occurs exactly on the three corresponding rectangles. Each point of the larger side sees half of **each** noncorresponding clique in each of the other two crossing colors.

Points of the smaller side with identical crossing rows belong to the same clique by the first crossing color. A set of mass one would fill that clique, contradicting the half proportions seen from the larger side. In the larger-side application the given cliques coincide with these same three cliques. Indeed cliques of positive overlap have the same color, and the degree one in this color forces equality for cliques of mass one. The half proportions again contradict the stated constancy. We will only use this argument for identical rows specified by a finite partition.

## Mark a vertex seeing few triangles of color zero

If the theorem fails, take a sequence with $`d\to\infty`$, with $`o(d^4)`$ rainbow bowties and a vertex $`x`$ seeing $`o(d^2)`$ rainbow triangles using color zero. Remove $`x`$ and retain its zero neighborhood $`C`$ and the other neighborhoods $`A_1,\ldots,A_5`$ as six vertex marks. Pass to a balanced graphon limit as in [Marking one error at a time](https://github.com/1337isnot1337/solved-conjectures/blob/7ace17ddca23b25721c44da09acd87c281e87def/research/erdos-tuza-rainbow-bowtie/NEARCUT.md#marking-one-error-at-a-time). Thus each cell has mass one, each color has degree one, and the colors on different unordered pairs are sampled independently given the points. All statements on points and possible colors hold up to null sets.

We still use $`x`$ as a fixed point with its prescribed colors. No positive-density bowtie can occur either on five ordinary points or on $`x`$ and four ordinary points. A positive density would give order $`d^5`$ or $`d^4`$ copies respectively. Limits on fixed cells transfer to the finite graphs by marked convergence. In particular a deterministic prescription in this limiting partition has only $`o(d^2)`$ exceptional edges in the sequence.

By the zero-density condition at $`x`$,

* between distinct $`A_i,A_j`$ there is no color zero,
* from $`C`$ to $`A_i`$ there are only colors zero and $`i`$.

Let $`r_i`$ be the mass of zero edges between $`C`$ and $`A_i`$, and $`r=\sum r_i\le1`$. For distinct $`i,j`$ call an edge between $`A_i,A_j`$ counted if its color is $`i`$ or $`j`$. Count its mass once, integrating over $`A_i\times A_j`$ for $`i\lt j`$. Let $`D_{ij}=D_{ji}`$ be that mass, and $`D=\sum_{i\lt j}D_{ij}`$. There is mass $`1-r_i`$ of color $`i`$ from $`A_i`$ to $`C`$, leaving at most $`r_i`$ of color $`i`$ from $`A_i`$ to all other $`A_j`$. Thus $`D\le r`$.

## Comparing two points

Fix a typical $`u\in C`$. Divide each $`A_i`$ into $`P_i,B_i`$ according as the edge to $`u`$ has color zero or $`i`$. For a fractional row, give each point an additional independent coordinate to sample its color to $`u`$, leaving the other edge distributions unchanged. Put $`a_i=|P_i|`$ in mass units and $`s(u)=\sum_i a_i\le1`$. We have $`\int_C s(u)\,du=r`$.

Fix $`v\in P_i`$. On the four nonzero labels other than $`i`$ put an edge $`jk`$ in a graph $`J_v`$ if $`v`$ sends color $`k`$ to positive mass of $`B_j`$, or the same with $`j,k`$ interchanged. This supplies through $`v`$ the palettes
```math
 \{i,j,k\}\quad\text{using }x,\qquad
 \{0,j,k\}\quad\text{using }u .
```
Two disjoint edges of $`J_v`$ would give complementary palettes at $`v`$. Thus $`J_v`$ is intersecting. This and the next exclusions follow by sampling the two witnesses independently given $`u,v`$. A violation on a positive set would give positive bowtie density. In particular the second palette occurs through $`u`$ with positive density for almost every such choice of $`v`$, by integration over $`v`$.

If $`J_v`$ contains no triangle, all its edges have a common label $`h`$, taking any label for the empty graph. Every uncounted edge from $`v`$ to $`\bigcup_{j\ne i} B_j`$ must go to $`B_h`$ or have color $`h`$. Their mass is at most two. Select all counted edges to that union, of mass at least $`2-s(u)+a_i`$. Call this the star case.

Otherwise the triangle of $`J_v`$ consists of the three labels other than $`0,i,m`$ for some $`m`$. Say that $`v`$ chooses $`m`$. For each triangle label $`k`$, the other two supply at $`u,v`$ a palette with zero complementary to $`\{i,m,k\}`$. Consequently

1. all edges from $`v`$ to $`A_m`$ are counted, and we select all of them,
2. $`v`$ has no edge of color $`m`$ to $`A_k`$ for any of the three labels $`k`$,
3. every edge between $`B_i`$ and $`B_m`$ is counted.

The first two exclusions use the triangle through $`x,v`$, the third one uses a triangle through $`u`$.

Write $`b_i`$ for the mass in the star case in $`P_i`$, and $`\mathcal L`$ for the unordered class pairs $`im`$ on which a positive mass makes a choice in either direction. A selected edge can be counted twice only between $`P_i,P_m`$ for such a pair. The edges between $`B_i,B_m`$ are counted and never selected. Even after paying for mass at most $`a_i a_m`$ of repetitions, they add at least $`(1-a_i)(1-a_m)-a_i a_m=1-a_i-a_m`$. Hence
```math
 r\ge D\ge s(u)+\sum_i b_i(1-s(u)+a_i)
                     +\sum_{im\in\mathcal L}(1-a_i-a_m).
```
All terms after $`s(u)`$ are nonnegative. Averaging forces $`D=s(u)=r`$ almost everywhere, and all $`b_i`$ vanish. Every pair in $`\mathcal L`$ has $`a_i+a_m=1`$. If $`r>0`$ there must be such a pair, so $`r=1`$.

## When $`r=0`$

Each $`A_i`$ is internally color zero, since its points have degree one in color zero and no other cell available for that color. Likewise $`C`$ is a zero clique. All edges from $`C`$ to $`A_i`$ have color $`i`$, and between $`A_i,A_j`$ only the three nonzero colors outside $`i,j`$ are possible.

We show that every such rectangle is constant. Denote its three options by $`p,q,t`$. If a point of $`A_i`$ sees both $`p,q`$ on positive mass of $`A_j`$, it sees the palette $`\{0,p,q\}`$ via the clique $`A_j`$. It cannot see $`t`$ there as this would give $`\{i,j,t\}`$ via $`x`$. Moreover, if $`t`$ occurs on positive mass of the rectangle, comparing the point with other points of $`A_i`$ via the clique $`A_i`$ gives $`\{0,p,t\}`$ or $`\{0,q,t\}`$, contrary to the occurrence of the remaining color via $`x`$. Indeed the point uses only $`p,q`$ across the rectangle, so the positive mass of $`t`$ edges at other points has positive overlap with at least one of those choices. Thus either a positive mass of mixed rows rules out a third color, or almost all rows are constant, in which case three colors would be seen from almost every point of $`A_j`$, also impossible.

Suppose exactly $`p,q`$ occur. Almost every point in both cells sees $`\{0,p,q\}`$. For a row using both this uses the opposite clique. A constant row can use its own clique and a different row seeing the other color. Thus neither endpoint cell can see $`\{i,j,t\}`$ via $`x`$. It follows that $`A_i`$ to $`A_t`$ and $`A_j`$ to $`A_t`$ also use only $`p,q`$. Every point of $`A_i,A_j,A_t`$ exhausts both colors on the other two of these cells. This leaves no source of color $`p`$ at $`A_q`$, since it is also absent on $`A_q`$ itself and towards $`C,A_p`$. This contradiction proves constancy. We now have a six-part table, excluded by the first input.

## When $`r=1`$

We first show $`D_{im}=1`$ for some pair. If two $`a_i,a_m`$ are positive for a typical $`u`$, only that pair can be in $`\mathcal L`$. Almost all of $`P_i,P_m`$ choose each other's class, and all edges between $`B_i,B_m`$ are counted. This fills the entire rectangle.

Otherwise almost every $`u`$ has one $`a_i=1`$. All of $`D`$ is on pairs containing this $`i`$, since the choices from $`P_i`$ alone account for mass one of different edges. If two different indices occur on positive mass of $`C`$, all of $`D`$ lies on their single common pair.

If just one index $`i`$ occurs, $`r_i=1`$. Fix a typical $`u`$ and consider the set $`Z_m`$ in $`P_i`$ choosing $`m`$. By exclusion 2 its points do not send color $`m`$ to the three other cells $`A_k`$. They cannot send $`m`$ to $`C`$ or to $`A_m`$, the latter because $`A_m`$ uses its entire $`m`$ degree towards $`C`$. Hence $`Z_m`$ sends color $`m`$ to all of $`A_i`$. Two different $`Z_m`$ cannot have positive mass, by looking between them. A single one fills $`A_i`$, proving the assertion.

Now $`r_i+r_m=1`$ by the upper count. Put
```math
 U=C\cup A_i\cup A_m,\qquad V=\bigcup_{k\notin\{i,m\}} A_k .
```
From $`C`$ to each $`A_k`$ in $`V`$ all edges have color $`k`$. From $`A_i`$ to $`V`$ color $`i`$ is impossible since $`D_{im}=D`$, and likewise for $`A_m`$ in its own color. For almost every $`u`$ all positive-mass choices are on $`im`$, since any other choice would also contribute to $`D`$. Exclusion 2 thus removes color $`m`$ from $`P_i`$ to $`V`$. It is also excluded from $`B_i`$ to $`B_k=A_k`$ for each cell of $`V`$, since this would give the prohibited palette $`\{i,m,k\}`$ at $`u`$. Likewise color $`i`$ is excluded from $`A_m`$ to $`V`$.

Thus $`U,V`$ form a cut with internal colors $`0,i,m`$. Indeed each row exhausts the three other colors across it. Each $`A_k`$ in $`V`$ is a zero clique, since color zero from there cannot leave that cell. The crossing rows on $`C`$ are identical, constant on each of these cliques. This is exactly the situation excluded by the second input, whichever side is smaller. This proves the theorem.

## Sharpness

Let $`d`$ be a multiple of four. Take six classes of size $`d`$ with color zero inside them and a proper five-coloring of the class pairs, using a one-factorization of $`K_6`$. Add one point $`x`$ and join it by zero to the first class. On each pair among the other five classes take a matching of $`d/4`$ edges, using every vertex of those classes exactly once in total. This is possible by partitioning each class into four equal sets. Recolor these matching edges zero and join their ends to $`x`$ in their former colors.

Every old point now has all degrees $`d`$. Each nonzero color had two class pairs among the last five, so also occurs $`d`$ times at $`x`$. Before the changes no rainbow triangle used zero. Every old vertex now lies on only $`O(d)`$ rainbow triangles using zero, by counting the new point, its own possible matching edge and all other matching edges. There are only $`O(d^2)`$ such triangles in total, each with $`O(d^2)`$ possible completions. This proves the matching upper bound.

## Review

Three independent internal AI readers checked the deduction on 27 December 2026 at SHA-256 `c2df9bda027c611f0a97910cb77f43f524f73043b282d4948a29907a2740eab1`, assuming the stated earlier results and the mixed point computation. Their readings included the two equality cases, the cut structure used at the quartic scale, and the construction. None found a gap. This note, two wording clarifications and math formatting followed review. No external refereeing or Lean verification is claimed.
