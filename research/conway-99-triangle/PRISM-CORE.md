# Nine internal prism partners require at least 49 triangles

[Conway's 99-graph problem, issue #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Triangle research](README.md)

**Theorem.** Let $`\Gamma`$ be a strongly regular graph with parameters $`(99,14,1,2)`$. Join two of its triangles when they are disjoint and there are three edges between them. Every nonempty set of triangles with minimum degree at least nine in this induced prism graph has at least **49** members.

Equivalently, on any selection of at most 48 triangles the prism graph is 8-degenerate. Apply the theorem to every nonempty subset of the selection. The statement leaves existence of the graph, existence of a 9-core and attainability of 49 open.

**Scope and credit.** This is a written partial result for review, developed with AI assistance. We use Yongxian Zhang's [common prism neighbor bounds, 20 December 2026](https://github.com/mxym/math/blob/e72ea292f6095f7a2e281353f481250bfa3d2e66/research/conway-99/progress/2026-12-20-common-prism-mates.md). We give the needed version below. The selection argument uses no global upper bound on the number of prisms, computational enumeration or symmetry hypothesis.

## Common partners

Call the vertices of the original graph points and its triangles lines. Each point has 14 neighbors. Adjacent points have one common neighbor, nonadjacent ones have two. Every edge lies in exactly one line. An outside point sees at most one point of a line, so the edges between two disjoint lines form a matching. Three edges make the lines *partners*. A line has at most twelve partners, as follows.

The outside neighbors of a line $`W`$ form three fibers of size twelve, indexed by the point of $`W`$ they see. A point in a fiber has one neighbor in that fiber by the unique triangle on its edge to $`W`$. It has one neighbor in each other fiber since it has two common neighbors with the corresponding point of $`W`$, one on $`W`$ itself. Each partner of $`W`$ therefore forms a triangle component of the cross-fiber edges. The partners are mutually disjoint and each uses a point of every fiber. In particular, intersecting lines have no common partner.

Every edge between two partners of $`W`$ joins points in the same fiber. Its unique third point, called its *cap*, belongs to $`W`$. If these partners are themselves partners of one another, their respective matches to any given point of $`W`$ are adjacent.

**Zhang's bounds.** Two disjoint lines with an edge between them have at most one common partner. Two disjoint lines with no edge between them have at most three. The bound of one includes partner pairs with three cross edges.

For completeness let $`A`$ be the point adjacency matrix, $`J`$ the all-ones matrix and $`G=3I-A+J/9`$. Then $`A^2=12I-A+2J`$ and $`AJ=14J`$ give $`G^2=7G`$ and $`G\mathbf{1}=0`$. A line indicator has quadratic value four under $`G`$. Two disjoint line indicators have mixed value $`1-q`$ for $`q`$ cross edges.

If two contacting disjoint lines had two common partners, all four lines would be disjoint. Their indicator sum $`u`$ satisfies

```math
u^\top G u \le 16+2(-8+0+1)=2.
```

The entries of $`Gu`$ sum to zero and are congruent to $`1/3`$ modulo one. Its squared norm is at least 22, since for the integer vector $`b=Gu-\mathbf{1}/3`$ we have $`\sum b_i=-33`$ and $`\sum b_i^2\ge 33`$. Yet $`G^2=7G`$ gives at most 14.

For two anticomplete lines with four common partners let $`u`$ be the sum of the six indicators with weight two on each of the original lines and one on each partner. Now

```math
u^\top G u \le 48+2(4+6-32)=4.
```

The vector $`b=Gu+\mathbf{1}/3`$ is integral with sum 33, giving $`\sum_i b_i(b_i-1)=7u^\top G u-22\le 6`$. Exactly 18 points see both original lines, two for each of the nine cross pairs. The four partners cover twelve of these points. At each of the other six, $`b_i\le -1`$ since the two neighbors on the original lines carry total weight four. These six terms alone contribute at least twelve, a contradiction.

## Counting two-step walks

Suppose a nonempty selection of $`m\le48`$ lines has minimum prism degree nine or more. From here on count only selected lines. For a fixed selected line $`T`$ write

- $`N_T`$ for its partners and $`L_T`$ for the other lines intersecting it,
- $`H_T`$ for the lines in $`L_T`$ together with all disjoint nonpartners having an edge to $`T`$,
- $`t=t_T=|N_T|`$, $`\ell=|L_T|`$, $`h=|H_T|`$ and $`d=m-1-t-h`$.

The prism edges inside $`N_T`$ form a matching by the common partner bound. Let $`g_T`$ be their number and call their endpoints *paired at* $`T`$. Put $`a_T=\sum_{Y\in N_T}(t_Y-9)`$. For a disjoint nonpartner $`Y`$ subtract $`r(T,Y)=|N_T\cap N_Y|`$ from one if it contacts $`T`$ and from three otherwise. Let $`F_T`$ be the sum of these nonnegative shortfalls.

There are $`9t+a_T`$ walks of length two from $`T`$. Exactly $`t`$ return, $`2g_T`$ end at a partner and none end at a line meeting $`T`$. The others number $`h-\ell+3d-F_T`$. Hence

```math
3(m-1)=11t-2g_T+2h+\ell+a_T+F_T.\qquad (1)
```

The term $`11t-2g_T`$ is at least 91 since $`2g_T\le t`$ is even and $`t\ge9`$.

For $`U\in L_T`$ every member of $`N_U`$ meets or contacts $`T`$ through the intersection point and none can partner $`T`$. Thus $`N_U\subseteq H_T`$. Distinct $`U,V\in L_T`$ have disjoint partner sets outside $`L_T`$. Indeed, if they meet they have no common partner. Otherwise the edge between their intersections with $`T`$ has its cap on $`T`$, and any common partner must contain that cap. At most two members of $`N_U`$ can meet $`T`$ since they are disjoint and avoid the point of $`U\cap T`$. Thus $`h\ge\ell+7\ell`$. By (1), $`141\ge91+17\ell`$, so $`\ell\le2`$.

**Paired endpoints.** If $`U`$ meets $`T`$ at $`x`$, a line $`Y`$ paired at $`U`$ and disjoint from $`T`$ contributes one to $`F_T`$. Let $`Y'`$ be its mate. Their matches $`y,y'`$ to $`x`$ are adjacent. Any common partner of $`T,Y`$ would contain the cap $`y'`$ of $`xy`$ and would therefore equal $`Y'`$, since distinct partners of $`Y`$ are disjoint. That would give a common partner of $`T,U`$.

## Why some line meets two others

Suppose all selected lines are disjoint. For a fixed $`T`$ let $`c,b`$ count selected lines with respectively one and two edges to $`T`$. Of its 36 outside neighbors, $`3t+c+2b`$ lie on other selected lines and at most $`99-3m`$ lie elsewhere. Thus

```math
3m-63-3t\le c+2b\le 2(c+b)\le 3(m-1)-10t,
```

where the last inequality uses (1) and $`2g_T\le t`$. This would give $`7t\le60`$, impossible.

If all intersections form a nonempty matching, then $`3m-m/2\le99`$, hence $`m\le39`$. For a meeting pair $`T,U`$ we have $`h\ge1+t_U\ge10`$ and $`F_T\ge2g_U`$ by the paired endpoint observation. Equation (1) gives $`3(m-1)\ge120+2(g_U-g_T)`$. Exchanging the lines and adding gives $`m\ge41`$, a contradiction.

Some $`T`$ therefore meets two lines $`U,V`$. Their partner sets are disjoint outside $`L_T`$, and each set can include at most the other line inside $`L_T`$. Thus $`h\ge t_U+t_V\ge18`$, and (1) gives $`3(m-1)\ge91+36+2=129`$. Hence $`m\ge44`$.

## Consecutive intersections force a square

Consider the intersection graph of the selection. Its maximum degree is two. Suppose $`L_T=\{U,V\}`$ and $`U,V`$ are not partners. Then $`N_U,N_V`$ are disjoint and avoid $`L_T`$.

Consider a line $`Y\in N_U`$ with a common partner $`Z`$ with $`T`$. The lines $`Z,U`$ are disjoint as partners of $`Y`$ and have an edge via the point of $`T\cap U`$. Since they have a common partner, the paired endpoint observation with $`T,U`$ exchanged shows that $`Z`$ is unpaired at $`T`$. Each such $`Z`$ can serve at most one $`Y`$ by the common partner bound for $`Z,U`$. Thus at most $`t-2g_T`$ lines in $`N_U`$ have a common partner with $`T`$. Repeating for $`V`$ gives

```math
F_T\ge t_U+t_V-2(t-2g_T),\qquad h\ge2+t_U+t_V.
```

Substitution into (1) yields

```math
141\ge3(m-1)\ge9t+6+3(t_U+t_V)+2g_T\ge141.
```

Equality forces $`m=48`$, $`t=t_U=t_V=9`$, $`g_T=0`$, $`h=20`$ and $`F_T=0`$. Every member of $`N_T`$ must serve in the count for $`U`$ and hence is disjoint from $`U`$. The same holds for $`V`$.

Suppose $`U`$ also has intersection degree two. Its other intersection neighbor meets $`U`$, whereas every partner of $`T`$ is disjoint from $`U`$. Thus the same equality case at $`U`$ gives $`F_U=0`$. If $`U,V`$ are disjoint, their contact edge on $`T`$ requires a common partner, whose cap would give a third member of $`L_T`$. If they intersect, all three lines pass through one point $`x`$ by uniqueness of the triangle on an edge. The nine members of $`N_T`$ would require nine distinct neighbors of $`x`$ outside those three lines. Only $`14-6=8`$ are available. Both cases are impossible.

Now let $`T,U`$ be adjacent degree-two vertices with other neighbors $`R,V`$ respectively. We just proved that $`R,U`$ are partners and so are $`T,V`$. In particular $`R\ne V`$. Write $`x=T\cap U`$, $`y=R\cap T`$ and $`z=U\cap V`$ for the intersection points. The points $`y,z`$ are nonadjacent since their edges to $`x`$ lie on different lines. Besides $`x`$ their unique other common neighbor is both the point of $`R`$ matched to $`z`$ and the point of $`V`$ matched to $`y`$. Thus $`R,V`$ meet, completing a square component. Its opposite pairs are partners.

Let $`n_2`$ count the vertices of intersection degree two and $`s`$ count square components. A point on $`k\ge1`$ selected lines accounts for $`k-1`$ repeated incidences and at least that many intersecting pairs. So the number of intersection edges lies between $`3m-99`$ and $`(m+n_2)/2`$. Every degree-two vertex outside squares uses two distinct degree-one neighbors. We obtain

```math
n_2\ge5m-198,\qquad 2(n_2-4s)\le m-n_2.
```

In particular $`8s\ge14m-594`$. There is a square for $`m\ge44`$, at least eight for $`m=47`$ and at least ten for $`m=48`$.

## Counting around a square

Fix a square $`Q`$ and a member $`T`$ with intersection neighbors $`U,V`$. The opposite pair $`U,V`$ has no common partner in the selection, since such a partner must contain the cap on $`T`$ and give a third intersection. Thus $`h\ge t_U+t_V\ge18`$. All paired endpoints at $`U,V`$ are distinct and outside $`L_T`$, since a pairing involving the opposite line would give the pair a common partner. Hence $`F_T\ge2g_U+2g_V`$. Equation (1) gives

```math
3(m-1)\ge137+11(t-9)+2(h-18)+2(g_U+g_V-g_T)+a_T.\qquad (2)
```

Summing around $`Q`$ leaves the term $`2\sum_{T\in Q}g_T`$ with positive sign. Thus $`m\ge47`$. The total excess over four copies of 137 is at most 16. A member of degree at least ten costs eleven directly and at least four more from the two neighboring bounds on $`h`$. This leaves $`2\sum_{T\in Q}g_T\le1`$, yet (2) at that member requires $`2g_T\ge7`$. Every square member therefore has prism degree nine.

Let $`W_Q`$ be the lines outside $`Q`$ partnering a member of $`Q`$. No two members share a partner. Hence $`|W_Q|=4\cdot8=32`$. Let $`D_Q`$ be the remaining $`m-36`$ lines outside $`Q`$.

For each $`T\in Q`$ the 18 compulsory members of $`H_T`$ are $`U,V`$ and their sixteen external partners. For $`Y\in D_Q`$ the line $`Y`$ is disjoint from $`T`$. If they contact, $`Y`$ contributes two to $`2(h-18)`$ and $`1-r(T,Y)`$ to $`F_T`$. Otherwise it contributes $`3-r(T,Y)`$ to $`F_T`$. Both charges are separate from the paired endpoints already used in (2), all of which belong to $`W_Q`$. Each partner of $`Y`$ can partner at most one member of $`Q`$, so $`\sum_{T\in Q}r(T,Y)\le t_Y`$. In the sum of the $`a_T`$ terms each outside partner occurs once and the internal ones have degree nine. Retaining these contributions in the sum of (2) and dropping the nonnegative term $`2\sum_{T\in Q}g_T`$ yields

```math
4\bigl(3(m-1)-137\bigr)\ge
\sum_{Y\in W_Q}(t_Y-9)+\sum_{Y\in D_Q}(12-t_Y).\qquad (3)
```

## The last two sizes

**Size 47.** Inequality (2) forces $`g_T\ge g_U+g_V`$ at each square member, by integrality. Summing forces all these counts to vanish. Now $`a_T\le1`$ for every square member. Hence no line of prism degree twelve can partner a square member.

By (3), the eleven lines in $`D_Q`$ have total deficit from twelve at most four. At least seven have degree twelve. Any two of these have their partner sets among at most $`47-4\cdot8=15`$ lines outside all squares. They share at least $`24-15=9`$ partners, contradicting the universal upper bound of three.

**Size 48.** Now (3) gives $`\sum_{Y\in D_Q}(t_Y-9)\ge36-16=20`$. Since each summand is at most three and vanishes on squares, at least seven lines of $`D_Q`$ lie outside all squares. There are at most eight such lines in the selection, and their number is a multiple of four. Thus there are exactly eight and $`s=10`$.

For every square $`Q`$ at most one of the eight occurs in $`W_Q`$. Yet each of the eight has at most seven partners outside all squares, so must partner members of at least two distinct squares. Counting memberships in the ten sets $`W_Q`$ gives at least sixteen and at most ten. This contradiction proves the theorem.
