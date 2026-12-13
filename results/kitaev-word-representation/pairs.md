# Two shortened visits without a common ordering assumption

**Theorem.** For every word-representable graph of order $`n\ge10`$,

```math
 R(G)\le\left\lfloor\frac{5n-1}{9}\right\rfloor.
```

The point of this step is how to resolve conflicting orders at a common neighbor. The [previous construction](half.md) allowed many shortened visits subject to a local order test. Here we can always shorten **two** visits in a specified configuration, even if that test fails. In particular the proof gives several further cases of the [half-order question](README.md). The [subsequent argument](sharp.md) proves the bound at every order from four on.

## Choosing an orientation

Choose a semi-transitive orientation maximizing the number of sources, and let $`A`$ be its sources and $`B`$ the other vertices. Use the [unshifted costs](tour.md) $`c`$ of this orientation. Thus $`c(i,j)=0`$ means that $`i\preceq j`$ in the reachability order. The cost in the opposite direction for a strict comparison is one on an edge and two on a nonedge. Incomparable vertices have mutual costs one. In particular a cover in $`B`$ is a graph edge, since a source cannot occur inside a directed path. Every predecessor of a minimal vertex of $`B`$ is an adjacent source.

Then $`q=|A|`$ is the minimum [assignment cost](assignment.md), with diagonal cost one. Indeed an antichain gives a lower bound. In the other direction the assignment normalization gives costs $`d`$ with $`q`$ sources in the zero order, taking $`q`$ here to be the minimum cost. Orient each graph edge along its zero cost. This is acyclic by positivity on cycles. It is semi-transitive, since on a directed path whose endpoints are joined, every forward cost along the path is zero and each reverse cost is at most one by going around the path and the closing edge. Thus any two vertices of the path are adjacent by the opposite-cost sums. Maximality proves the equality.

The next lemma only needs an orientation with its actual sources, regardless of maximality.

## Two marks

Take a list of blocks on $`B`$ in which each vertex occurs once. A block is an increasing chain, possibly a singleton. Require that the first vertex of each block after the first does not precede the last vertex of the previous block. Mark every vertex except the last in each block. Suppose there are exactly two marks $`x,y`$, named in either order. Require $`y\not\prec x`$.

We use either of the following schedules.

1. The list starts with a singleton $`t`$ minimal in $`B`$. The vertex $`x`$ is minimal in $`B`$ and is **not** the first vertex of the second block.
2. Some block before the one containing $`x`$ ends at a strict predecessor of $`x`$ and the next block begins at a vertex not at or below $`x`$.

In both cases we claim

```math
 R(G)\le |B|-1 .
 \tag{1}
```

For incomparable marks either one may be designated $`x`$. If they are comparable, take the lower mark for $`x`$ and use the two within their one block when constructing (2).

### Vectors

Adjust the costs only to help $`y`$. For a source $`a`$ with no neighbor at or above $`y`$ set $`D(a,z)=0`$ and $`D(z,a)=2`$ for all $`z\succeq y`$. Keep all other costs. This changes no edge. The [neighborhood argument](neighborhood.md#choosing-the-costs-at-the-antichain) applies with the smaller upward closed set $`\{z:y\preceq z\}`$ in each changed row. Explicitly, on $`B`$ the costs into this source are nondecreasing along the order and the costs out of it nonincreasing. These monotonicities suffice for triangles with the source as endpoint since each column of possible values has range at most one. A triangle through the source could fail only if $`c(u,v)=2`$ but $`D(u,a)=1`$ and $`D(a,v)=0`$. Then $`v\prec u`$ and neither is in the changed set, a contradiction. Triangles involving two sources follow from their mutual costs one, with costs out to $`B`$ in $`\{0,1\}`$ and back in $`\{1,2\}`$. This adjustment does not affect costs at $`x`$ or at the minimal singleton in schedule 1.

Use the [visits](half.md) $`P_z(i)=D(z,i)`$ and $`M_z(i)=2-D(i,z)`$. At the level of each block visit the $`P`$ vectors of all its elements in order, then the $`M`$ vector of its last element. Successive levels start at zero and increase by one. Start and finish at constant vectors of values zero and $`|B|-1`$. This is possible because there are $`|B|-2`$ blocks, the joins need at most one by the order condition, and the last level needs at most two more. Interpolate by legal letter increments as in [the count construction](width.md).

Every edge alternates. Visits to the first vectors cover all nonedges within $`B`$. Both vectors of each unmarked vertex cover all its incident nonedges.

### Pairs with the second designated mark

For a nonedge $`ay`$ with $`a\in A`$, if $`D(y,a)=2`$ use the initial equality and $`P_y`$. Otherwise $`P_y`$ puts $`a`$ one ahead. Some neighbor $`z`$ of $`a`$ lies strictly above $`y`$ and is unmarked by $`y\not\prec x`$. At $`P_z`$ the source has count one after subtracting the level. The count of $`y`$ is two if $`yz`$ is missing. If adjacent, prescribe $`y`$ before $`a`$ during the full visit to $`z`$. As in [the one-mark argument](half.md#shortening-visits), these orders are simultaneous. Any conflicting tight path between those two predecessor neighbors would give $`a\prec y`$ and hence the edge $`ay`$. Thus $`y`$ gets one ahead as required.

### Pairs with the first designated mark

For a nonedge $`ax`$ with $`a\in A`$, a cost of two from $`x`$ to $`a`$ again suffices with initial equality. Otherwise $`a`$ and $`x`$ are incomparable and $`P_x`$ puts $`a`$ one ahead. We want $`x`$ one ahead of all such sources at suitable times.

In schedule 2, let $`u`$ be the last vertex of the indicated block and $`v`$ the first of the next. Ignoring the level of the next block, we move from $`M_u-\mathbf1`$ to $`P_v`$. All the indicated sources start at zero, since none can precede $`u\prec x`$. The target at $`x`$ is at least one. We may pass through

```math
 \max\{M_u-\mathbf1,\ \mathbf1-D(\cdot,x)\}
```

coordinatewise. It lies below $`P_v`$ by the triangle inequality and is admissible by closure under maxima. This puts $`x`$ ahead simultaneously, leaving the first permutation of $`A`$ free.

In schedule 1, let $`X`$ be the sources incomparable with $`x`$ that are adjacent to $`t`$. For the remaining incomparable sources use the same displayed intermediate vector in the gap after $`t`$. They start at zero relative to the next level, and the next first vertex is not at or below $`x`$ by minimality.

For $`X`$ we need the initial move. Put $`U=\{a\in A:a\prec x\}`$. The sets $`U,X`$ are disjoint. Within the full visit to $`t`$ arrange that each member of $`X`$ moves before each neighbor of $`t`$ in $`U`$. There is no other requirement there, since $`t`$ is minimal. All predecessor neighbors are sources and can be permuted freely there, by the tight-path argument in [the earlier note](half.md#constructing-the-word). Each member of $`U`$ not neighboring $`t`$ still has count one at $`M_t`$. Thus **the second copies of all of $`X`$ precede those of all of $`U`$**.

Now start with one copy of each member of $`A`$ and one of $`x`$, putting $`x`$ after $`U`$ and before $`X`$. This prefix is admissible at every step. No vertex of $`B`$ is below $`x`$, and only the sources in $`U`$ need to come before it. The prefix ends below $`P_t`$ since $`x,t`$ are distinct minimal vertices of $`B`$. It gives the required lead over $`X`$.

In both schedules the projection on $`A`$ consists of permutations because counts there stay within one. In schedule 1 choose the first permutation to reverse the second. This respects $`U`$ before $`X`$ by construction. There is no circular choice, since the vector at the end of the prefix is independent of the chosen order. In schedule 2 simply begin with one full permutation of the sources, which fits below the first $`P`$, and again reverse the second. There are at least two permutations since a full visit moves its own letter twice. This covers all pairs within $`A`$ and proves (1).

## Finding the two marks

Return to a maximizing orientation and an assignment of minimum cost with the fewest cycles. Every assignment arc entering $`A`$ costs one and every arc entering $`B`$ costs zero, as in [the preceding note](half.md#normalization). Swapping successors in two distinct cycles must increase the cost strictly.

**Spare minimal vertex.** Suppose two arcs $`u_i\to v_i`$ within $`B`$ on distinct cycles have incomparable tails, and there is a minimal vertex of $`B`$ other than those tails. Then (1) holds. Indeed by [the placement lemma](half.md#placing-the-marks) we can place each $`u_i`$ immediately before a cover below or equal to $`v_i`$ in a linear extension. Use those two pairs as blocks and all others as singletons. Call the later mark $`x`$ and the earlier one $`y`$.

If $`x`$ is minimal, put the spare minimal vertex first and apply schedule 1. If $`x`$ is not minimal, put a minimal predecessor of $`x`$ first. This too is a singleton since $`x,y`$ are incomparable. In both cases moving this singleton to the front preserves the extension. In the latter case take the first block starting at a vertex not at or below $`x`$. This occurs at latest at the block of $`y`$. The preceding block is a singleton strictly below $`x`$, giving schedule 2.

Now suppose the assignment has a cycle $`H`$ of cost more than half its length. There is just one by [the density inequality](blocks.md#costs-per-vertex). Call all other cycles light. Write $`M,r`$ for the length and cost of $`H`$, and $`L,T,p`$ for the number, total length and total cost of the light cycles. Put

```math
 d=2r-M,\qquad b=T-2p.
```

Every light cycle has positive excess of $`B`$ over $`A`$, so $`b\ge L`$. There is an arc $`s\to a`$ on $`H`$ between sources. Hence there is no such arc on a light cycle, since otherwise swapping the two successors would preserve cost. In particular the runs of $`B`$ following successive sources in each light cycle are all nonempty.

Select one run of length at least two per light cycle, preferring length two if available. Call the first vertices of the selected runs starts. Each start is preceded by a source and followed by a member of $`B`$. Write $`w`$ for the width of the order on the starts. We have the [chain estimate](half.md#joining-cycles) $`R(G)\le q+w`$.

- If $`w\ge3`$, use two starts of a three-element antichain. A minimal vertex of $`B`$ below or equal to the third is spare. Thus (1) holds.
- If two incomparable starts have selected runs both of length two, (1) holds as well. Choose $`s\to a`$ above at the end of a run of sources, so that the successor $`t`$ of $`a`$ is in $`B`$. Such a run exists when there is a light cycle, by the density inequality. For every last vertex $`v`$ of a run on a light cycle, swapping the successors of $`s,v`$ shows $`c(v,a)=2`$, so $`a\prec v`$. If $`u\to v`$ is a selected run of length two, swapping the successors of $`a,u`$ shows $`u\not\preceq t`$. A minimal vertex below or equal to $`t`$ is therefore spare for the two indicated starts.

We claim more generally that

```math
 L\ge3,\quad w\ge2,\quad b\le L+1
 \quad\Longrightarrow\quad R(G)\le |B|-1.
 \tag{2}
```

Each light cycle contributes the sum, over its runs, of the run length minus one to $`b`$. Thus except possibly for one cycle all selected runs have length two. The only remaining case has one run of length three, say $`i,j,k`$, and all selected runs on other cycles have length two.

By the two bullets we may assume the other starts are totally ordered. Take one, $`u`$ with run $`u,t`$, incomparable with $`i`$. If any minimal vertex of $`B`$ differs from both $`i,u`$, we are done by the spare vertex argument. This also treats the case when one of $`i,u`$ is not minimal by taking a minimal predecessor of it. We are left with $`i,u`$ the only two minimal vertices of $`B`$. All other starts must lie strictly above both of them, since an incomparable pair involving a nonminimal start again has a spare vertex.

Choose a third start $`z`$. The vertex $`j`$ is comparable with $`u`$ and with $`z`$, since otherwise using the arc $`j\to k`$ and the other start would give incomparable tails with $`i`$ spare. Hence $`u\prec j`$. In fact $`j\prec z`$. Otherwise $`i\prec z\prec j`$, and we can move $`z`$ to the gap $`i\to j`$, shortcutting over it in its original cycle. This preserves cost and cycle count. The shortened cycle now has equal numbers of vertices in $`A,B`$, which contradicts the density inequality with $`H`$.

Swapping the successors of $`i,u`$ now shows $`i\not\prec t`$, since $`u\prec j`$. Also $`t\not\prec z`$ by swapping the successors of $`t`$ and the source just before $`z`$. Thus $`t`$ is incomparable with both $`i`$ and $`z`$.

Use the block $`i,j,z`$, with all other vertices singletons. First list all strict predecessors in $`B`$ of $`z`$ or $`t`$ outside the block, in a linear extension beginning with $`u`$. Next place $`t`$ and then the block. Finish with a linear extension of the rest. The step from $`t`$ to $`i`$ is allowed by incomparability. After the block no vertex below $`z`$ remains. This uses schedule 1 with $`x=i,y=j`$, since at least $`u,t`$ precede the block. This proves (2).

## Arithmetic for the general bound

As in [the component argument](blocks.md#reduction-to-connected-graphs), we can work on connected graphs. We prove $`R(G)\le\max\{\lceil n/2\rceil,\lfloor(5n-1)/9\rfloor\}`$ for connected graphs with $`n\ge3`$. The right side is nondecreasing, absorbs smaller components using two copies, and equals the bound in the theorem for $`n\ge10`$.

Put $`v=2R(G)-n-2`$. If $`v\lt0`$ the ceiling suffices. Otherwise the [cycle argument](blocks.md#costs-per-vertex) gives a high cycle $`H`$. The one-copy saving and earlier cycle joining give, as in [the preceding calculation](half.md#a-uniform-consequence),

```math
 v\le b-d-2,\qquad v\le L-1+d-b,\qquad
 L\ge2v+3,\qquad d\ge v+1+b-L.
```

The chain bound gives $`v\le 2w+d-b-2`$, so $`w\ge v+2`$. If $`v\ge1`$ or $`b\le L+1`$ we therefore have (1), by the first bullet or (2). This strengthens the first inequality to $`v\le b-d-4`$ and hence $`L\ge2v+5`$.

It remains to show $`n\ge9v+20`$.

- If $`L\ge2v+5`$ and all light cycles cost less than a third of their lengths, $`b\ge2L`$ and $`T\ge4L`$. Hence $`n\ge d+T\ge v+1+5L\ge11v+26`$.
- If $`L\ge2v+5`$ and some light cycle has density at least a third, then $`M\ge3d`$ by the density inequality. When $`b\gt L`$, add $`M\ge3v+6`$ and $`T\ge3L\ge6v+15`$. When $`b=L`$ each light cycle has length twice its cost plus one. If any costs at least two, $`M\ge5d\ge5v+5`$. If they are all triangles, connectedness supplies an edge from one to $`H`$. This gives $`r/M+1/3+1/(3M)\le1`$ and hence $`M\ge3d+2\ge3v+5`$. In either case again add $`T\ge6v+15`$.
- The remaining possibility has $`v=0`$ and $`b\ge L+2`$. Thus $`d\ge3`$ and $`T=b+2p\ge3L+2\ge11`$. If a light cycle has density at least a third, $`M\ge3d\ge9`$ suffices. Otherwise $`T\ge4L`$, $`d\ge L+1`$ and $`M\ge d+2`$ since $`r\lt M`$. This gives $`n\ge5L+3\ge18`$. Equality at 18 would require three light cycles of length four and $`M=6,r=5`$, impossible since $`5/6+1/4\gt1`$. Also $`n`$ is even when $`v=0`$.

Substitute $`v=2R(G)-n-2`$ to obtain the result.

## Checks and scope

Run [check_pairs.py](check_pairs.py) under Python 3 with assertions enabled. For the numerical linear extension of $`B`$ it tries the eligible ordered mark choices and indicated gaps, constructs the words, and uses the [pair checker](check_half.py) to verify every multiplicity and two-letter projection. Inputs are all forward arc sets on five and six vertices and the [fixed samples](check_schedule.py) through ten vertices, filtered for semi-transitivity.

```text
order   schedule 1   schedule 2
    5            0            0
    6          270          301
    7           14           15
    8           25           27
    9           33           35
   10           57           39
```

An extra eight-vertex test retains a common-neighbor ordering conflict and adds a spare minimal vertex. These are direct checks of (1) on particular schedules. The general bound is a written argument. There is no independent review or Lean verification.

Research toward [issue 1451](https://github.com/1337isnot1337/solved-conjectures/issues/1451), 12 December 2026.
