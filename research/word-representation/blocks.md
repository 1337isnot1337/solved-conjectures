# Joining many cycles in two orders

**Theorem.** If $`G`$ is word-representable and has $`n\ge3`$ vertices, its representation number satisfies

```math
 R(G)\le \left\lfloor\frac{5n+5}{9}\right\rfloor.
```

The two main steps are to cut one arc per cycle before joining any of them, and to separate the case when a single cycle costs more than half its length. The argument uses the [tour construction](tour.md) and the [assignment and count bound](assignment.md). It does not prove the [full half-order conjecture](README.md).

## Reduction to connected graphs

A uniform representation can be padded by one copy by prefixing the order of first occurrences. Existing alternating pairs still alternate, and each repeated letter in a nonalternating two-letter projection remains repeated. To represent a disjoint union with $`k\ge2`$ copies, pad the component words to $`k`$ and concatenate. Components of order one or two use at most two copies.

Representability passes to induced subgraphs by restriction. The bound in the theorem is nondecreasing and is at least two for $`n\ge3`$. Thus it suffices to prove it for connected graphs with $`n\ge3`$.

## A bound for joining blocks

Fix the directed costs $`c`$ of [the first note](tour.md). For a family of $`h\ge1`$ disjoint cycles of lengths at least two and total cost $`Q`$, there is a tour on their union costing at most

```math
 Q+\lceil h/2\rceil .
 \tag{1}
```

To see this, for arcs $`x\to X`$ and $`y\to Y`$ in distinct cycles write

```math
 \Delta(x,X;y,Y)=c(x,Y)+c(y,X)-c(x,X)-c(y,Y).
```

Always $`\Delta\le2`$. In fact $`c(y,X)\le c(y,x)+c(x,X)`$, and for the pointwise bound one can also use $`c(x,Y)\le c(x,y)+c(y,Y)`$. More importantly, **for each fixed first arc** there is a choice of the second with $`\Delta\le1`$. For a second cycle of length $`m`$ and cost $`r`$ the sum over its arcs satisfies

```math
 \sum_{y\to Y}\Delta(x,X;y,Y)
 \le\sum_y(c(x,y)+c(y,x))-r\le 2m-r\lt 2m .
```

Use positivity of a cycle and integrality. Order the cycles arbitrarily. Choose a cut arc in the first, then choose each subsequent cut to have $`\Delta\le1`$ with the previous cut. Removing the cuts gives directed blocks, each starting at the head and ending at the tail of its removed arc.

Concatenate the blocks cyclically in the chosen order and also in the reverse **block** order, keeping the order inside each block fixed. For $`h\ge2`$, the two tour costs sum to $`2Q`$ plus the sum of the $`h`$ values of $`\Delta`$ on consecutive cuts, counting the closing pair. Indeed across a pair the two concatenations use the two cross arcs, while each deleted arc is subtracted twice in total. This works even for two blocks. Only the closing pair can charge two, so the sum is at most $`2Q+h+1`$. The cheaper tour proves (1), which is immediate also for a single block.

## Costs per vertex

Choose a minimum assignment of cost $`q`$ as in [the assignment bound](assignment.md), with as few cycles as possible among the minimizers. For two of its cycles of lengths $`m_i,m_j`$, costs $`r_i,r_j`$, and with $`e_{ij}`$ edges of $`G`$ between them, put $`\rho_i=r_i/m_i`$ and similarly for $`j`$. Then

```math
 \rho_i+\rho_j+\frac{e_{ij}}{m_i m_j}\le1 .
 \tag{2}
```

Indeed swapping two successors would join the cycles, so every cost change is at least one. The average change is $`2-\rho_i-\rho_j-e_{ij}/(m_i m_j)`$ by the opposite-pair sums. This works for loops too with their assignment cost one, so there are no loops. There is at most one cycle with $`\rho_i\gt1/2`$.

First suppose there is no such cycle. A cycle costing strictly less than half its length has $`m_i-2r_i\ge1`$. Apply (1) to all of these cycles together if any exist. Writing $`B`$ for their total length, this costs at most $`\lceil B/2\rceil`$. If none exist, start with any one cycle. Now add the cycles of cost exactly half their length one at a time. A join increases the sum of the costs by at most one by the same averaging argument. When the current tour costs at least half its length we can join a remaining cycle with no extra cost. Indeed choose one with an edge to the current set, which exists by connectedness, so the mean increase is strictly below one. When the cost is strictly below half the length, integrality gives room for the extra one within the ceiling of half the new length. Inductively this gives $`R(G)\le\lceil n/2\rceil`$, which implies the theorem.

## When one cycle costs more than half its length

Write $`M,r`$ for the length and cost of that cycle, and $`L,B,p`$ for the number, total length and total cost of the other cycles. In this case we can improve (1) to

```math
 R(G)\le q+\lfloor(L+1)/2\rfloor .
 \tag{3}
```

If $`L=0`$, the assignment itself is a tour. Otherwise choose cuts on the other cycles along a path as above. For each fixed cut on another cycle, at least $`r`$ cuts on the distinguished cycle give $`\Delta=1`$. Indeed the sum over its $`M`$ cuts is at most $`2M-r`$, and every term is one or two by minimality of the number of cycles. As $`r\gt M/2`$, the first and last cuts on the path have a common such choice on the distinguished cycle. This closes the path with all $`L+1`$ values of $`\Delta`$ equal to one, also when $`L=1`$. The two block orders now prove (3).

Put

```math
 d=2r-M,\qquad b=B-2p,\qquad v=2R(G)-n-2 .
```

If $`v\lt0`$ then $`R(G)\le\lceil n/2\rceil`$, so assume $`v\ge0`$. By (2), every other cycle costs strictly less than half its length, so $`b\ge L`$ and $`B\ge3L`$. We have $`q=r+p\le n-1`$ since a single edge and loops elsewhere already cost $`n-1`$. Thus $`R(G)\le n-q+1`$ by [the assignment bound](assignment.md). This and (3) respectively give

```math
 v\le b-d,\qquad v\le L-1+d-b .
```

In particular

```math
 L\ge 2v+1,\qquad d\ge v+1+b-L\ge v+1,\qquad B\ge 6v+3.
 \tag{4}
```

We show $`n\ge9v+8`$.

- If every other cycle costs less than one third of its length, each satisfies $`m_i\ge3r_i+1`$. So $`b\ge2L`$, $`d\ge v+1+L`$ and $`B\ge4L`$. Also $`r\lt M`$ by (2) since $`L\ge1`$, hence $`M\ge d+2`$. This gives $`n\ge v+3+5L\ge11v+8`$.
- Otherwise (2) gives $`r/M\le2/3`$, or $`M\ge3d`$. If $`b\gt L`$, (4) gives $`M\ge3v+6`$ and $`B=b+2p\ge3L+1\ge6v+4`$.
- Still in the latter density case, suppose $`b=L`$. Each other cycle then has length $`2r_i+1`$. If some $`r_i\ge2`$, then $`\rho_i\ge2/5`$. Consequently $`M\ge5d\ge5v+5`$ by (2), while $`B\ge3L+2\ge6v+5`$.
- The remaining possibility has all other cycles of length three and cost one. By connectedness at least one has an edge to the distinguished cycle. For that pair (2) gives $`r/M+1/3+1/(3M)\le1`$, so $`M\ge3d+2\ge3v+5`$. Now use $`B\ge6v+3`$.

In each case $`n=M+B\ge9v+8`$. Substituting $`v=2R(G)-n-2`$ yields $`9R(G)\le5n+5`$, as claimed.
