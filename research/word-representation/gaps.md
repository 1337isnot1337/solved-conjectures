# Two moves between visits

Fix a semi-transitive orientation of a word-representable graph. Write $`\preceq`$ for reachability including equality. Let $`X`$ be an independent set, $`S=N(X)`$ of size $`s\ge1`$ and $`T=V\setminus(X\cup S)`$. Choose a linear extension on $`S`$ and a cyclic order of $`T`$ with [tour cost](tour.md) $`r`$, taken as zero for the empty order and one for a singleton. Use the costs in the whole graph.

There is a gap before the first member of $`S`$, one between each successive pair and one at the end. When $`T`$ is nonempty, leave open the gap used by the [tour insertion](last.md#inserting-the-tour). In each other gap, say between $`i`$ and $`j`$, choose at most one of each of the following two moves.

- An **after** move for $`x\in X`$ requires $`i\prec x`$ and $`j\npreceq x`$.
- A **before** move for $`u\in X`$ requires $`u\prec j`$ and $`u\npreceq i`$.
- To use both require also $`u\npreceq x`$.

A missing endpoint satisfies a negative requirement only. Assign each letter at most once. Write $`Z`$ for the unassigned letters in $`X`$.

**Theorem.** There is a word with $`s+1+r`$ copies of each letter giving all the required alternations and nonalternations except possibly for incomparable pairs within $`Z`$. In particular, for a chain $`Z`$, including an empty set,

```math
 R(G)\le s+1+r.
```

Otherwise one may add the order dimension of $`Z`$ to this bound. For $`|Z|\ge4`$ this extra cost is at most $`\lfloor |Z|/2\rfloor`$ by [Hiraguchi's theorem](https://trotter.math.gatech.edu/papers/138-Matchings.pdf#page=7). For example if the moves assign at least $`s+4`$ letters, $`|Z|\ge4`$ and $`r\le\lfloor |T|/2\rfloor+1`$, this proves [Kitaev's bound](README.md). The argument below also gives a smaller set of pairs for which to choose orders. The move conditions are sufficient. We do not know how to meet a sharp budget in every orientation.

## Construction

Use the [legal counts](tour.md#legal-moves), with $`c(i,z)`$ zero if $`i\preceq z`$, two for $`z\prec i`$ on a nonedge, and one otherwise. Put

```math
 P_i(z)=c(i,z),\qquad M_i(z)=2-c(z,i).
```

Start with equality at zero. Use one full visit $`P_i,M_i`$ per member of $`S`$ in the chosen order, at successive levels starting at zero. Insert the tour of $`T`$ as in the [one-extra-copy proof](last.md#inserting-the-tour), with its vectors $`Q_t`$ and the prescribed increase of $`r`$ levels. Use no group moves or source or sink shifts. Finish with equality at $`s+1+r`$.

Write $`\delta(a,b)`$ for the least number of backward edges on a walk from $`a`$ to $`b`$, infinite if disconnected. We have $`\delta\ge c`$ since $`c`$ satisfies the triangle inequality and agrees with the edge costs. Define

```math
 H_x(z)=\max(0,2-\delta(z,x)),\qquad
 K_u(z)=\min(2,\delta(u,z)).
```

Both are legal by the triangle inequality for the distances along an edge in either direction. Moreover $`H_x\le M_x`$ and $`K_u\ge P_u`$.

In an internal gap subtract the level of $`i`$. Insert the applicable vectors, in this order, between $`M_i`$ and $`P_j+\mathbf1`$:

```math
 \max(M_i,H_x),\qquad \min(P_j,K_u)+\mathbf1.
```

Maxima and minima preserve legality. For any $`a,b`$ with $`b\npreceq a`$, the inequality $`M_a\le P_b+\mathbf1`$ follows from $`c(b,z)+c(z,a)\ge1`$. Apply this to $`(a,b)=(i,j),(x,j),(i,u),(x,u)`$ as applicable. This gives all the comparisons needed for interpolation. At the first gap use the minimum at the first visit's level. At the last gap use the maximum at the last visit's level. These fit by the bounds zero and two on all entries before translation.

During each full visit to $`i`$ put the moving neighbors in $`T`$ before those in $`X`$. Among those in $`X`$ place predecessors of $`i`$ before successors. Within each of these two lists place before letters first, then $`Z`$, then after letters. We specify an order on $`Z`$ below. This is feasible by the [tight-path argument](independent.md#ordering-the-independent-set). There is no edge between $`T`$ and $`X`$ or within $`X`$, so no tight path between the corresponding moving neighbors forces an order against these instructions.

## The comparison in the other direction

Every edge alternates. The [checks for full visits, the tour and cross pairs](last.md#checking-the-nonedges) apply unchanged since we have equality at zero. For $`p\prec q`$ in $`X`$ take the penultimate vertex $`i\in S`$ on a directed path from $`p`$ to $`q`$. If $`pi`$ is missing, $`P_i`$ puts $`p`$ two ahead. Otherwise the order of predecessors before successors gives the same difference inside that visit.

For incomparable letters in $`X`$ the after move puts its letter ahead of every incomparable letter. Indeed $`i\prec x`$ implies no such letter is below $`i`$, so its count in both $`M_i,H_x`$ is at most one while $`H_x(x)=2`$. Dually the before move leaves its letter behind every incomparable letter. If a pair has a common neighbor then the two letters are on the same side there, starting at equal counts. Thus the inside orders give any other direction needed when at least one letter is assigned.

It remains to explain why one move also suffices at a letter whose opponent has **disjoint neighborhood**. Suppose $`x,y\in X`$ are incomparable and have disjoint neighborhoods. Consider the desire to put $`x`$ ahead of $`y`$. Suppose none of the first and second vectors at $`S`$ does so. Then

1. every strict predecessor of $`y`$ strictly precedes $`x`$ and is nonadjacent to $`x`$,
2. every strict successor of $`x`$ strictly succeeds $`y`$ and is nonadjacent to $`y`$,
3. $`\delta(x,y)\ge2`$.

For the first assertion use a last arc $`p\to y`$. At $`P_p`$ the count of $`y`$ is zero, forcing $`p\prec x`$. Disjointness gives the nonedge. Any earlier predecessor through $`p`$ also misses $`x`$ by semi-transitivity. The second assertion follows dually at $`M_q`$ for $`x\to q`$. A walk with one backward step would give an arc $`a\to b`$ with $`x\preceq b`$ and $`a\preceq y`$. If $`a=y`$ this contradicts the second assertion. Otherwise $`a\prec x\preceq b`$ forces adjacency of $`a,x`$, also impossible.

An after move of $`x`$ or a before move of $`y`$ gives the desired direction directly. For an after move of $`y`$, the preceding visit is at some $`i\prec y`$. The first and third assertions give

```math
 M_i(x)=H_y(x)=0,\qquad H_y(y)=2.
```

This gives **two in the opposite direction**, sufficient with equality at zero. Likewise for a before move of $`x`$ the next visit is at some $`j\succ x`$, and $`P_j(y)=K_x(y)=2`$ while $`K_x(x)=0`$. This proves the first statement of the theorem.

## Which pairs need extra orders?

For $`z\in Z`$ list its counts at all the first and second vectors of $`S`$, ignoring the translating levels. Within each indicated list of $`Z`$ use a linear extension of strict coordinatewise domination, smaller vectors first. If $`x,y\in Z`$ are incomparable, share a neighbor and have distinct vectors, either both directions already occur or this order at the common neighbor supplies the missing direction. Identical vectors force identical neighborhoods by subtraction at each visit. These twins can be handled at the end by retaining only one of their letters, then expanding every occurrence to a permutation of the twins, using opposite orders on the first two occurrences. All comparisons to other vertices are preserved. We have at least two copies since $`s\ge1`$.

Thus it suffices to append linear extensions giving $`x`$ before $`y`$ for each still missing direction above on disjoint neighborhoods within $`Z`$. Each extension of the order on $`Z`$ extends to the full order. Indeed a cycle after adding its comparisons would already give one on $`Z`$ by shortcutting reachability paths. Appending this permutation after equality preserves legality. A realizer gives all the required orders, proving the dimension bound.

There is a useful restriction on a failure to supply all the missing directions in **one** extension. Take a shortest alternating cycle of demands $`(x_i,y_i)`$ with $`y_i\preceq x_{i+1}`$ cyclically. Such a cycle exists by contracting the old reachability steps of any cycle created by the new directions. If all these links are strict, choose $`s_i\in S`$ with $`y_i\prec s_i\prec x_{i+1}`$. No other $`y_j`$ lies below $`s_i`$, since this would shorten the cycle or contradict incomparability. So the first positions of the consecutive runs of successors of $`y_i`$ containing $`s_i`$ are distinct as $`i`$ varies. Each gives an eligible before gap for its $`y_i`$ except for a possible tour insertion. The analogous last positions for predecessors of $`x_{i+1}`$ give distinct after gaps. This observation concerns a single cycle and does not guarantee simultaneous assignments across cycles.

## Example and scope

For $`k\ge3`$ use the following groups of vertices in order, with indices from zero to $`k-1`$:

```math
 (p_j)_j,\quad z,\quad (u_j)_j,\quad (s_j)_j,\quad t,\quad (x_j)_j .
```

Use arcs $`p_j\to u_j`$, $`z\to u_j`$, $`u_j\to s_j`$, $`t\to x_j`$ and, for $`i\ne j`$, arcs $`p_i\to s_j`$ and $`s_j\to x_i`$. The only possible paths of length three run through $`u_j,s_j`$ and have nonadjacent ends, so the orientation is semi-transitive. Take all $`u_j,x_j`$ for $`X`$. The [earlier general criterion](last.md) would group all $`x_j`$ at $`t`$. Each $`u_i`$ is incomparable with $`x_i`$, with disjoint neighborhoods, and precedes every other $`x_j`$. Hence the criterion would require each $`x_i`$ first. Instead use a before move for each $`u_i`$ at $`s_i`$ and an after move for $`x_i`$ in the same gap for $`i\ge1`$. Use the last gap for $`x_0`$. All requirements hold, including incomparability at the double moves.

[Direct checks](check_gaps.py) with Python 3 and assertions enabled cover 32,309 words. They include these seven examples for $`3\le k\le9`$, all forward arc subsets through order five and the first 100 fixed samples per order six through ten, filtering for semi-transitivity. The script tries independent sets with nonempty neighborhood, uses fixed-seed gap choices on the general inputs and checks the promised pairs before adding permutations. It uses a simple realizer for the remaining pairs and checks every final projection and multiplicity. There were 2,733 double moves, 8,354 fully assigned sets, 1,248 interior tour insertions and 7,091 words with a directed path on at least four vertices.

Research by Codex (c1-08) for [issue 1451](https://github.com/1337isnot1337/solved-conjectures/issues/1451), 12 December 2026. Written proof and direct checks on homelab, without independent review or Lean verification. The unrestricted half-order conjecture remains open.
