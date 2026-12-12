# Cutting chains and shortening visits

**Theorem.** Let $`G`$ be a word-representable graph of order $`n\ge4`$. Fix a semi-transitive orientation and let $`q`$ be its minimum [assignment cost](assignment.md), with diagonal cost one. Then

```math
 R(G)\le \max\{2,n-q\}.
```

In particular the [half-order conjecture](README.md) holds whenever $`q\ge\lceil n/2\rceil`$. The saving over the earlier $`n-q+1`$ estimate comes from overlapping two visits, even when their vertices are adjacent.

There is a second bound when a minimum assignment with as few cycles as possible has one cycle costing more than half its length. We give the width parameter $`w`$ below and prove $`R(G)\le q+w`$. Under a local order condition the shortening argument also gives $`R(G)\le n-q+1-w`$, so in that case the two bounds leave at most one copy at odd orders and give the desired bound at even orders.

## Normalization

We use the [tour](tour.md), [assignment](assignment.md), [cycle joining](blocks.md) and [neighborhood](neighborhood.md) lemmas. Choose a minimum-cost assignment with as few cycles as possible, write $`q`$ for its cost, and normalize using the set $`A`$ of size $`q`$ from the assignment lemma. Write $`B=V\setminus A`$. In the shifted costs $`d`$ each member of $`A`$ is a source for the order given by $`d(i,j)=0`$. Different sources in $`A`$ have mutual costs one. For $`a\in A`$ and $`u\in B`$,

```math
 d(a,u)\le 1,\qquad d(u,a)\ge 1.
```

On each cycle the shift telescopes. There are no loops by (2) of the cycle argument. Every arc of the assignment therefore has cost one if its head belongs to $`A`$ and zero otherwise. Indeed the arcs entering $`A`$ alone cost at least $`q`$. In particular each cycle contains at least one member of $`A`$ by positivity.

In these costs a visit to $`P_u`$, with $`P_u(z)=d(u,z)`$, records a maximum of the count of $`z`$ minus that of $`u`$ for each $`z`$. The second vector $`M_u(z)=2-d(z,u)`$ records the opposite extreme for each nonneighbor. The pair $`P_u,M_u`$ takes no shift internally. A step from $`P_u`$ to $`P_v`$ costs $`d(u,v)`$ and a step from $`M_u`$ to $`P_v`$ costs $`2-d(v,u)`$. These formulas follow from the triangle inequality, with equality in the maximum drop at $`v`$ and $`u`$ respectively. As usual, a common integer shift may be added to a visited vector. We interpolate coordinatewise ordered admissible vectors by legal single-letter increments.

## Shortening visits

Suppose we select disjoint pairs $`(u_i,v_i)`$ in $`B`$, each a successive pair on a different assignment cycle. In particular $`u_i\prec v_i`$ in the zero-cost order. Assume that their first vertices form an antichain $`W`$, of size $`w`$. For multiple pairs impose the following additional condition.

For each $`z\in B\setminus W`$ take the strict order $`\prec`$ restricted to the predecessors of $`z`$ adjacent to $`z`$. Add the requirements

```math
 y\ \text{before}\ a\quad
 (y\in W,\ a\in A,\ y,a\text{ in this restriction},\ ya\notin E(G)).
```

Require the resulting directed graph to be acyclic for each $`z`$. A single mark always works, since a new cycle would need a path from some $`a`$ back to that same $`y`$. Both are adjacent to $`z`$. Hence $`d(y,a)\le d(y,z)+d(z,a)=1`$, and $`d(a,y)=0`$ would give opposite costs summing to one, contradicting the nonedge.

For $`w\ge1`$ under these conditions we claim

```math
 R(G)\le n-q+1-w .
 \tag{1}
```

### Placing the marks

On the selected indices put an arrow $`i\to j`$ for $`i\ne j`$ if $`d(u_i,v_j)=0`$. There is no directed cycle. Indeed reassigning the successors of the corresponding $`u_i`$ cyclically to the next $`v_j`$ would splice all the affected cycles into one without changing the cost. This contradicts our choice of assignment.

For each $`i`$ choose $`b_i`$ covering $`u_i`$ in the order on $`B`$, with $`b_i\preceq v_i`$. The intervals $`[u_i,v_i]`$ are disjoint, since an intersection would give arrows both ways. We can take a linear extension of $`B`$ with each $`u_i,b_i`$ consecutive in that order. To see this, contract each such pair into a block and retain every strict precedence between different blocks, treating all other vertices as singletons. A cycle using just one nonsingleton block would put a vertex strictly between the ends of a cover. In a cycle using at least two such blocks each portion from one to the next implies $`u_i\prec b_j\preceq v_j`$, contradicting acyclicity of the arrows. Thus we can order the blocks and then expand them.

### Constructing the word

Modify only costs involving $`A`$ by the [neighborhood rule](neighborhood.md#choosing-the-costs-at-the-antichain). Explicitly, for $`a\in A`$, $`y\in B`$, leave the costs unchanged if $`y`$ lies at or below some neighbor of $`a`$. Otherwise set $`D(a,y)=0`$ and $`D(y,a)=2`$. The rule applies directly to the shifted costs above. Its proof uses the triangle inequalities, the source bounds and mutual costs one on $`A`$. In particular all costs within $`B`$, and all edge costs, are unchanged. Use $`D`$ in the visit formulas.

Start at zero. In the linear extension just constructed use one level per block, starting at level zero, translating every vector in that block by its level. A singleton $`z`$ gets $`P_z,M_z`$. A double block gets

```math
 P_{u_i},\quad P_{b_i},\quad M_{b_i}.
```

This is possible since $`D(u_i,b_i)=0`$. A transition to the next block needs at most one unit of shift by the linear extension. The last level is $`|B|-w-1`$, so we can finish at the constant vector with value $`|B|-w+1`$.

Every vertex of $`B`$ has its first vector. Thus each nonedge inside $`B`$ has both extremes. Every vertex in $`B\setminus W`$ also has its second vector, covering all its incident nonedges. For a missing pair $`a\in A`$, $`y\in W`$, if $`D(y,a)=2`$ the initial zero and $`P_y`$ suffice. Otherwise $`P_y`$ puts $`a`$ one ahead of $`y`$. There is some neighbor $`z`$ of $`a`$ strictly above $`y`$. **This neighbor cannot be another mark**, since $`W`$ is an antichain. At $`P_z`$ the count of $`a`$ is one, ignoring the common shift. If $`y,z`$ are nonadjacent, the count of $`y`$ is two. If adjacent, put # Cutting chains and shortening visits

**Theorem.** Let $`G`$ be a word-representable graph of order $`n\ge4`$. Fix a semi-transitive orientation and let $`q`$ be its minimum [assignment cost](assignment.md), with diagonal cost one. Then

```math
 R(G)\le \max\{2,n-q\}.
```

In particular the [half-order conjecture](README.md) holds whenever $`q\ge\lceil n/2\rceil`$. The saving over the earlier $`n-q+1`$ estimate comes from overlapping two visits, even when their vertices are adjacent.

There is a second bound when a minimum assignment with as few cycles as possible has one cycle costing more than half its length. We give the width parameter $`w`$ below and prove $`R(G)\le q+w`$. Under a local order condition the shortening argument also gives $`R(G)\le n-q+1-w`$, so in that case the two bounds leave at most one copy at odd orders and give the desired bound at even orders.

## Normalization

We use the [tour](tour.md), [assignment](assignment.md), [cycle joining](blocks.md) and [neighborhood](neighborhood.md) lemmas. Choose a minimum-cost assignment with as few cycles as possible, write $`q`$ for its cost, and normalize using the set $`A`$ of size $`q`$ from the assignment lemma. Write $`B=V\setminus A`$. In the shifted costs $`d`$ each member of $`A`$ is a source for the order given by $`d(i,j)=0`$. Different sources in $`A`$ have mutual costs one. For $`a\in A`$ and $`u\in B`$,

```math
 d(a,u)\le 1,\qquad d(u,a)\ge 1.
```

On each cycle the shift telescopes. There are no loops by (2) of the cycle argument. Every arc of the assignment therefore has cost one if its head belongs to $`A`$ and zero otherwise. Indeed the arcs entering $`A`$ alone cost at least $`q`$. In particular each cycle contains at least one member of $`A`$ by positivity.

In these costs a visit to $`P_u`$, with $`P_u(z)=d(u,z)`$, records a maximum of the count of $`z`$ minus that of $`u`$ for each $`z`$. The second vector $`M_u(z)=2-d(z,u)`$ records the opposite extreme for each nonneighbor. The pair $`P_u,M_u`$ takes no shift internally. A step from $`P_u`$ to $`P_v`$ costs $`d(u,v)`$ and a step from $`M_u`$ to $`P_v`$ costs $`2-d(v,u)`$. These formulas follow from the triangle inequality, with equality in the maximum drop at $`v`$ and $`u`$ respectively. As usual, a common integer shift may be added to a visited vector. We interpolate coordinatewise ordered admissible vectors by legal single-letter increments.

## Shortening visits

Suppose we select disjoint pairs $`(u_i,v_i)`$ in $`B`$, each a successive pair on a different assignment cycle. In particular $`u_i\prec v_i`$ in the zero-cost order. Assume that their first vertices form an antichain $`W`$, of size $`w`$. For multiple pairs impose the following additional condition.

For each $`z\in B\setminus W`$ take the strict order $`\prec`$ restricted to the predecessors of $`z`$ adjacent to $`z`$. Add the requirements

```math
 y\ \text{before}\ a\quad
 (y\in W,\ a\in A,\ y,a\text{ in this restriction},\ ya\notin E(G)).
```

Require the resulting directed graph to be acyclic for each $`z`$. A single mark always works, since a new cycle would need a path from some $`a`$ back to that same $`y`$. Both are adjacent to $`z`$. Hence $`d(y,a)\le d(y,z)+d(z,a)=1`$, and $`d(a,y)=0`$ would give opposite costs summing to one, contradicting the nonedge.

For $`w\ge1`$ under these conditions we claim

```math
 R(G)\le n-q+1-w .
 \tag{1}
```

### Placing the marks

On the selected indices put an arrow $`i\to j`$ for $`i\ne j`$ if $`d(u_i,v_j)=0`$. There is no directed cycle. Indeed reassigning the successors of the corresponding $`u_i`$ cyclically to the next $`v_j`$ would splice all the affected cycles into one without changing the cost. This contradicts our choice of assignment.

For each $`i`$ choose $`b_i`$ covering $`u_i`$ in the order on $`B`$, with $`b_i\preceq v_i`$. The intervals $`[u_i,v_i]`$ are disjoint, since an intersection would give arrows both ways. We can take a linear extension of $`B`$ with each $`u_i,b_i`$ consecutive in that order. To see this, contract each such pair into a block and retain every strict precedence between different blocks, treating all other vertices as singletons. A cycle using just one nonsingleton block would put a vertex strictly between the ends of a cover. In a cycle using at least two such blocks each portion from one to the next implies $`u_i\prec b_j\preceq v_j`$, contradicting acyclicity of the arrows. Thus we can order the blocks and then expand them.

### Constructing the word

Modify only costs involving $`A`$ by the [neighborhood rule](neighborhood.md#choosing-the-costs-at-the-antichain). Explicitly, for $`a\in A`$, $`y\in B`$, leave the costs unchanged if $`y`$ lies at or below some neighbor of $`a`$. Otherwise set $`D(a,y)=0`$ and $`D(y,a)=2`$. The rule applies directly to the shifted costs above. Its proof uses the triangle inequalities, the source bounds and mutual costs one on $`A`$. In particular all costs within $`B`$, and all edge costs, are unchanged. Use $`D`$ in the visit formulas.

Start at zero. In the linear extension just constructed use one level per block, starting at level zero, translating every vector in that block by its level. A singleton $`z`$ gets $`P_z,M_z`$. A double block gets

```math
 P_{u_i},\quad P_{b_i},\quad M_{b_i}.
```

This is possible since $`D(u_i,b_i)=0`$. A transition to the next block needs at most one unit of shift by the linear extension. The last level is $`|B|-w-1`$, so we can finish at the constant vector with value $`|B|-w+1`$.

Every vertex of $`B`$ has its first vector. Thus each nonedge inside $`B`$ has both extremes. Every vertex in $`B\setminus W`$ also has its second vector, covering all its incident nonedges. For a missing pair $`a\in A`$, $`y\in W`$, if $`D(y,a)=2`$ the initial zero and $`P_y`$ suffice. Otherwise $`P_y`$ puts $`a`$ one ahead of $`y`$. There is some neighbor $`z`$ of $`a`$ strictly above $`y`$. **This neighbor cannot be another mark**, since $`W`$ is an antichain. At $`P_z`$ the count of $`a`$ is one, ignoring the common shift. If $`y,z`$ are nonadjacent, the count of $`y`$ is two. If adjacent, y`$ before $`a`$ among the neighbors moving between $`P_z`$ and $`M_z`$. This puts $`y`$ one ahead as required. To realize these orders, consider the full visit to $`z`$. Its two copies enclose exactly one copy of each neighbor and no other letters. The tight constraints among the neighbors at $`P_z`$ form an acyclic order, which on the adjacent predecessors is precisely the zero-cost order because all such counts are one. Any path of tight constraints is itself tight between its endpoints, by the triangle inequality. Thus a cycle after adding our requirements would induce one already on those predecessors, contrary to the condition. The cost adjustment left that restriction unchanged, since every source there is adjacent to $`z`$ and every other vertex there lies below $`z`$. A topological order gives the prescribed moves.

The condition matters. If two marked predecessors and two source predecessors at the same visit have just the two matched cross edges between the two sets, the edge orders and the two requested opposite orders form a directed four-cycle. Applying a single-pair ordering argument to each nonedge separately would not justify the simultaneous ordering.

Finally the first move from zero to the first $`P`$ includes a full permutation of $`A`$. Use the [prescribed projection](assignment.md#prescribing-part-of-a-route) to make this permutation the reverse of the last permutation of $`A`$. The counts on $`A`$ stay within one, so that its projection is indeed a sequence of permutations. There are at least two, since a full visit increments its own letter twice. This gives both orders for each pair in $`A`$, proving (1).

## The one-copy improvement

If $`B`$ contains any comparable pair, the same construction with a single mark applies without requiring an assignment arc. Choose any cover $`u\prec b`$ in $`B`$ and list its endpoints consecutively in a linear extension. The placement proof for one cover and the entire word argument still apply. This gives $`R(G)\le n-q`$.

If $`B`$ has no comparable pair then $`G`$ is bipartite, since each of $`A,B`$ is independent. Here is a direct construction with $`\max\{2,|B|\}`$ copies. Put aside isolated members of $`A`$. At the end we can append the required copies of each isolated letter together as a block. Pad $`B`$ to at least two by temporary isolates if necessary, then delete their occurrences at the end.

Write $`m=|B|`$ after padding and list $`B`$ as $`b_1,\ldots,b_m`$. Use cyclic subscripts. For round $`i`$ write

```math
 b_i \quad N(b_i) \quad b_i \quad
 (A\setminus N(b_i))\quad (B\setminus\{b_i,b_{i+1}\}).
```

Each displayed set denotes an ordering of its members. Each member of $`A`$ occurs once per round. Each $`b_i`$ occurs twice in its own round, zero times in the preceding round, and once at the end of each other round. Thus it alternates with each neighbor, as is seen by reading cyclically from its first occurrence in its own round. The same two copies exclude alternation with every nonneighbor. Cutting a cyclic word of equal multiplicities does not affect alternation, since an alternating two-letter projection of equal multiplicities begins and ends on different letters.

To order the two parts of $`A`$ in each round, use increasing degree within each part, breaking ties by one fixed order in the first round and its reverse in all later rounds. Incomparable neighborhoods give both orders by the two parts. For nonempty neighborhoods in strict inclusion, a round witnessing the difference puts the larger one first and a round in their intersection puts the smaller one first. Equal neighborhoods get both orders by the tie rule. This proves the stated bound.

## Joining cycles

Suppose a cycle costs more than half its length. Let $`H`$ be the unique cycle costing more than half its length. Every other cycle costs strictly less than half its length by (2) there. Thus $`H`$ has an arc between members of $`A`$, and every other cycle has consecutive letters

```math
 a_i,\ u_i,\ v_i,\qquad a_i\in A,\qquad u_i,v_i\in B.
```

Choose one such triple on each other cycle. Let $`w`$ be the width of the order on the $`u_i`$, taking $`w=0`$ for no triples. We claim

```math
 R(G)\le q+w .
 \tag{2}
```

Partition the $`u_i`$ into $`w`$ increasing chains by Dilworth's theorem. For each chain cut the arc $`u_i\to v_i`$ on every cycle except the last. On the last cycle cut $`a_i\to u_i`$. Each cut costs zero. Read each opened cycle from the head of its cut through the tail. Joining successive blocks along the chain costs zero because $`u_i\prec u_j\prec v_j`$ for successive indices. Each resulting list ends with a member of $`A`$.

Cut the arc between members of $`A`$ on $`H`$, saving one. This gives $`w+1`$ lists, each ending with a member of $`A`$. Join them in any cyclic order. Each join costs at most one, giving a tour of cost at most $`q-1+(w+1)`$ and proving (2).

When $`w>0`$ and a largest antichain passes the local order condition with its matching $`v_i`$, (1) and (2) sum to $`n+1`$. When $`w=0`$ the assignment is itself a tour and the one-copy improvement applies. In general the chain bound (2) requires no local order condition.

## A uniform consequence

For every word-representable graph of order $`n\ge4`$ these estimates imply

```math
 R(G)\le\left\lfloor\frac{5n+2}{9}\right\rfloor.
```

By the [component reduction](blocks.md#reduction-to-connected-graphs) we may assume connectedness, using two copies for components of order at most three. For order three this also follows from the earlier bound. Put $`v=2R(G)-n-2`$. If $`v\lt0`$, the ceiling of half the order suffices and implies the display for $`n\ge4`$. For $`v\ge0`$ a high-cost cycle must exist by the [costs per vertex argument](blocks.md#costs-per-vertex).

As in [the earlier calculation](blocks.md#when-one-cycle-costs-more-than-half-its-length), write $`M,r`$ for the length and cost of that cycle. Let the $`L`$ other cycles have total length $`T`$ and cost $`p`$. Put $`d=2r-M`$ and $`b=T-2p`$. Then $`b\ge L`$ and $`T\ge3L`$. Since $`R(G)\ge3`$, the new bound by $`n-q`$ applies. Combining it with the earlier bound by $`q+\lfloor(L+1)/2\rfloor`$ gives

```math
 v\le b-d-2,\qquad v\le L-1+d-b,
 \qquad L\ge2v+3,\qquad d\ge v+1+b-L .
```

We check $`n\ge9v+14`$.

- If all other cycles cost less than a third of their lengths, $`T\ge4L`$ and $`b\ge2L`$. Thus $`n\ge d+T\ge v+1+5L\ge11v+16`$.
- Otherwise the pairwise density inequality (2) of [the cycle argument](blocks.md) gives $`r/M\le2/3`$, so $`M\ge3d`$. If $`b\gt L`$, this gives $`M\ge3v+6`$, enough since $`T\ge6v+9`$.
- If $`b=L`$, each other cycle has length twice its cost plus one. A cost of at least two on any such cycle gives density at least $`2/5`$ and hence $`M\ge5d\ge5v+5`$. Otherwise all these cycles have length three. One has an edge to the high-cost cycle by connectedness, so $`r/M+1/3+1/(3M)\le1`$ and $`M\ge3d+2\ge3v+5`$. In either case add $`T\ge6v+9`$.

Substitution of $`v`$ gives the claimed bound.

## Direct word checks

Run [check_half.py](check_half.py) with Python 3 and assertions enabled. It takes all sources for $`A`$, tries all antichains of tails of adjacent comparable pairs in the numerical linear extension, and constructs the words passing the local test. It also constructs the bipartite words when $`B`$ has no comparable pair. It checks every pair projection and every multiplicity. The inputs are all forward arc subsets through order five starting at four, then the [fixed samples](check_schedule.py) through ten, always filtering for semi-transitivity.

```text
 n   bipartite   one mark   multiple marks   excluded by local test
 4          26         38                0                        0
 5         158        801               13                        0
 6         360        708               32                        1
 7         225        598               40                        0
 8         137        534               66                        0
 9         111        450               61                        1
10          84        456              103                        1
```

An additional seven-vertex test checks a simultaneous ordering conflict and the two separate one-mark constructions. These finite checks exercise the word argument only. They do not test optimality or the full half-order conjecture.

## Status

Research toward [issue 1451](https://github.com/1337isnot1337/solved-conjectures/issues/1451), 12 December 2026, building on the earlier constructions linked above. The general case with $`q\lt\lceil n/2\rceil`$ remains open here. Written proof only, without independent review or Lean verification.
