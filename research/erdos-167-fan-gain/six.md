# Jandhyala’s fan gain with six colors per list

OpenAI Codex and Cinna Davis, 26 December 2026

This proof uses the [five-list argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/five.md) for the definitions, the reduction to a cover and the analysis of assignments at one vertex. See Vamshi Jandhyala’s [gain bound](https://hexagonmath.org/pdf/2612.03499v1#page=6) and [question about choosing a packing](https://hexagonmath.org/pdf/2612.03499v1#page=16).

For every graph with an independent set meeting every triangle, the numerical inequality already follows from [Puleo’s reduction](https://arxiv.org/pdf/1308.2211v3#page=10). The [short induction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/SOURCES.md#the-numerical-inequality-follows-from-earlier-work) places no bound on the lists. Here we ask which packings can achieve the prescribed gain.

## Statement

Let $`S`$ be an independent set meeting every triangle of a finite simple graph $G$, and put $H=G-S$. At each vertex $x$ of $H$ let $L_x=N_G(x)\cap S$. Let $H_2$ consist of the edges of $`H`$ whose endpoint lists share at least two colors.

**Theorem.** Suppose that at every vertex $`x`$ of $H$ either $|L_x|\le6$ or $d_{H_2}(x)\le4$. Fix the set $P$ of base edges of any maximum triangle packing. There is a proper list coloring of $P$ and an allowed set $T$ with gain at least $|D|$. In particular $`\tau(G)\le2\nu(G)`$.

The proof has three steps. A weighted independent-set estimate bounds the best gain for one coloring. We then average over colorings of the same edge set. To compare the gains and losses at the two ends of an edge we exchange an alternating path between two colorings. The local estimates at one vertex reduce to assigning distinct colors to at most five edges. The cases with exactly one missing color take most of the argument.

At each vertex use the notation U, R, d, a, b, m and c of the five-list proof. In particular a is the number of active edges, d counts the incident edges sharing a missing color, b is the conflict degree, c counts marked edges inactive here and active at the other end, and m = b + c. Set m = c = 0 when a = 0. Write t = |U|, fixed by P. At an active center the a active and m marked edges are distinct incident edges in H₂, and their assigned colors are all different. Consequently

```math
 a+m\le5,\qquad a+m\le4\quad\text{if }t\ge2.
```

The proof uses only these two bounds for all colorings of P. All averages below are uniform over proper list colorings of P, with no maximization of |D|.

## A weighted bound for the triangle-free conflict graph

Define

```math
 f(d,b)=
 \begin{cases}
 30(d-b)&d\ge b,
 \\ -3b&d\lt b .
 \end{cases}
```

We will prove the bound

```math
 30(2\max_T g(T)-2|D|)\ \ge\ \sum_x f(d_x,b_x).
```

Work on the conflict graph B and recall that d + b ≤ 5. Partition its vertices into X with d = 1 and b ≥ 2, Z with d = 2 and b = 3, and E with d ≥ b. Put Y = Z ∪ E. Starting T at Y gives

```math
 2g(Y)-2|D|=\sum_{E}(d-b)-|X|-|Z|+e(X,Y).
```

On X ∪ Z keep just the edges joining X to Z, including isolated vertices in this graph. For each component C let s be its number of vertices and u the sum of their B-degrees. In order to reach the claim, the increase required in twice the gain is the sum, over components, of

```math
 s-e(C)-e(C\cap X,E)-u/10 ,
```

where e(C) here counts only its kept edges. A positive term requires a tree C with no edge from its X vertices to E and with u < 10. Hence s ≤ 4. No further edge of B is internal to such C. Indeed, its ends would be on the same side of the tree and have distance two, giving a triangle.

Build a simple graph J on the components with positive term, joining two whenever an edge of B runs between them. To each vertex C give weight $`\ell_C=s-1`$. Simultaneously switching membership in T on the components of an independent set of J increases g by one per component. Adding the X vertices gives their unit weights, and each removed Z vertex contributes one minus its number of X neighbors. All adjacent X vertices of the removed vertices are switched, and the new X vertices have no Y neighbor left in T. There are no selected same-side adjacencies, so the increase is $`s-e(C)=1`$.

Each C has $`u\ge2\ell_C+d_J(C)`$. The following estimate will suffice.

```math
 10\alpha(J)\ \ge\ 5|V(J)|-|E(J)|-\sum_C\ell_C.
```

Two properties of J are inherited by each induced subgraph. A triangle has total weight at least two. Otherwise it consists of three singletons or two singletons and one pair, and the two singletons are on the same side. All edges of J come from adjacencies on the same side. Thus those singletons and a single vertex of the third component form a triangle in B. Also a four-clique has total weight at least four. If its weight were at most three, the triangle property forces one singleton and three pairs. Each pair connects to the singleton on its side. No two pairs can connect on this side, since that would form a triangle with the singleton. But then the other three vertices of the pairs form a triangle in B.

To prove the estimate for graphs with these properties, induct by components and order. Delete a vertex with degree plus weight at least five if available. This does not decrease the right side. Otherwise the maximum degree is at most four. One may take v into an independent set and delete its closed neighborhood whenever

```math
 5(1+\deg v)-\sum_{z\sim v}\deg z+e(N(v))-\sum_{z\in N[v]}\ell_z\ \le\ 10 .
```

Indeed the left side is the decrease in the right side of the estimate. A vertex of degree at most one works. At minimum degree two take a degree-two vertex next to a higher degree if there is one. Its two neighbors have degree sum at least five, and the triangle property more than pays for a possible edge between them. A cycle of length four or more satisfies the estimate directly. For a triangle use its total weight.

Suppose now the minimum degree is at least three. All weights are at most one, and a degree-four vertex has weight zero. In a four-clique the weight condition forces four degree-three vertices of weight one. They form a whole component and satisfy the estimate. In the absence of a four-clique, suppose there is a triangle. A vertex of degree three in it with just one edge among its neighbors satisfies the deletion inequality, by the two units of triangle weight. If a degree-four vertex lies in a triangle, take a degree-three vertex of that triangle instead. Its neighbors have degree sum at least ten, and there are at most two edges among them. This also suffices. If all vertices in triangles have degree three, take such a triangle. Either one has a single edge among its neighbors or some vertex has two such edges, giving two triangles sharing an edge. The two vertices on the common edge now have all their neighbors specified. At either outer vertex only the common edge joins two of its neighbors, since the four vertices do not form a clique. This returns us to the first deletion.

Finally, in a triangle-free graph of minimum degree three, a degree-three vertex next to a degree-four vertex works, as does any vertex of a four-regular graph. In the cubic case use Staton's bound as proved by Heckman and Thomas at https://thomas.math.gatech.edu/PAP/514.pdf#page=1 . It gives $`\alpha\ge5|V|/14\ge7|V|/20`$ as required. This proves the estimate for J. Summing $`1-u/10`$ over its vertices gives at most $`2\alpha(J)`$ and establishes the weighted gain bound.

## How to transfer a marked-edge credit

For t = 1 the unique missing color is called the hole. A color is frequent at a center if it is the hole in more than a third of all star assignments with the colors off the star fixed. Recall from the five-list proof that the colors and rows of the active system are invariant under these assignments. Fixing any inactive assignment has no effect on the frequency.

At a center receiving a credit for each of its c marks hit, give the following credit w per hit. In the same table p is a price used below. When there are at least two holes take $`(w,p)=(3,0)`$. For one hole use

| Active edges | Condition | w | p |
| --- | --- | --- | --- |
| 1 | always | 3 | 0 |
| 2 | d = 1 | 7 | 4 |
| 2 | d = 2 | 4 | 1 |
| 3 | d = 1 and hole infrequent | 17 | 24 |
| 4 | d ≤ 2 and hole infrequent | 16 | 22 |
| 3 or 4 | same d condition but hole frequent | 7 | 4 |
| 3 or 4 | all other cases | 3 | 0 |

Here infrequent means not frequent. For zero or five active edges set both entries to zero. There can be no hit in those cases.

We charge two costs. We will prove that their total expectation over the whole graph is at least the expected total credit. For the first cost fix an edge $`xy`$ of $D$. At x omit the insertion along xy from the closure defining R_x and call the resulting set J. If $t_x=1$ and $U_y\cap J\subseteq U_x$, charge p to x using the table for the star **with xy held fixed**. In this smaller star use the number h of assigned colors in J, degree $`d_x-1`$, and the frequency among assignments with the color of xy fixed. The same rule applies separately at y. For h = 0 the price is zero. The smaller star uses the original missing sets, keeping the color of xy occupied. It has the same conditioning and factorization properties as the original one by applying the star argument with that color removed from the center’s available list.

For the second cost, fix y, condition on the colors off its star and also fix the inactive assignments at y, exactly as in the five-list proof. Each active edge e incident with y has a fixed set A_e of possible choices in R_y, namely the colors in R_y and the opposite list unused at the opposite end off e. They admit all assignments of distinct representatives. For each representative i of e occurring in at least one assignment let N count these assignments with e = i and K those among them with e in D. We have K > 0. Indeed the fan reaches i by an insertion, and we can free the preceding color at y while keeping i assigned to e. The cost summed over these N assignments at y is

```math
 Q_e =
 \begin{cases}
  3(N-K)&|A_e|\ge3,
  \\ \max_{(w,p)}\{w(N-K)-pK\}&|A_e|=2 .
 \end{cases}
```

Here the maximum runs over the table. Writing $`z=(N-K)/K`$, the second line is $`KQ(z)`$ with

```math
Q(z)=\max(3z,7z-4,17z-24).
```

Indeed $`4z-1`$ is never larger than the maximum of the first two lines, and $`16z-22`$ never exceeds the maximum of the last two. For example we may spread this sum evenly over the N assignments. Each active edge has at least two choices. The contribution attached to an inactive edge is zero.

To prove the transfer, let e = yx and keep i fixed as above. All edges contributing to c_x are active at y and outside D. Throughout the N assignments, U_x is fixed, and so is J at x. This uses the triangle-free hypothesis, since none of the other neighbors of x can be a neighbor of y. Write C for the number of assignments contributing this edge to c_x. If C > 0, in each such assignment $`U_y\cap J`$ is empty, the edge is inactive at x, and $`a_x=h\ge1`$. If $`t_x\ge2`$, then the required $`3C`$ is covered by $`Q_e`$, using the term (3,0) when necessary. If $`t_x=1`$, then $`|A_e|=2`$ because the only choice other than i must be in U_x.

In this last case write U_x = {q}. The pair (w,p) of the smaller x star is fixed across these N assignments at y. Its data involve no other edge of that star at y, since all neighbors of x other than y are off the star at y. For every assignment counted by C, this pair gives the actual credit w at x. Indeed xy is inactive there, so fixing its representative is just part of fixing the inactive assignments. The active rows and their assignment distribution are unchanged. Let K′ count the K assignments in which $`U_y\cap J=\{q\}`$. There is an injection from pairs consisting of a C-assignment and a K-assignment to pairs consisting of a K′-assignment and an assignment outside D in this same class. In the first assignment q is used at y and in the second it is missing. Superpose their two matchings of active edges to representatives and exchange the alternating path starting at q. This path ends at a color originally missing in the first assignment, hence outside J. The path avoids the common pair e = i. Thus the first assignment now misses q and no other element of J. In the second q is used. Exchange the path at q again to recover both inputs. Consequently

```math
 CK\le K'(N-K),\qquad w C\le Q_e + p K'.
```

For the second inequality, the case N = K is immediate. Otherwise multiply $`w(N-K)\le Q_e+pK`$ by $`C/(N-K)`$. This accounts for the first cost exactly where it is allowed and uses the second cost at most once. Removing the conditioning and summing over oriented edges proves the assertion.

## The local inequality when there are at least two missing colors

Fix the active choices at a center by conditioning as above. We seek the nonnegativity, summed over all representative assignments, of f plus the credit minus the two costs here. We have no first cost when t ≥ 2. Always $`Q_e\le17(N-K)`$. For a = 2 we have $`Q_e\le3(N-K)`$ and for a = 3 we have $`Q_e\le9(N-K)`$. Indeed, in the two-choice case, fixing e = i leaves at most two other representatives. The other color q for e is missing at least half the time with at most one other representative, and at least a quarter with two. For the latter, if the remaining two choice sets excluding i and q have sizes u and v then there are at least $`uv-\min(u,v)`$ assignments avoiding q, and at most u + v using q. The avoiding count is positive. For u = v = 1 use that positivity, and in all other cases $`3(uv-\min(u,v))\ge u+v`$. The estimates follow by substitution in Q.

There is nothing to check at a = 0. For a = 1, each mark is hit with probability at least half and $`f(1,b)\ge-3b`$. For a = 2 we have m ≤ 2 and at most two single assignments, where d = 1, by the two-choice argument of the five-list proof. Each single costs at most three and other assignments have zero cost. If m = 0 the claim is immediate. When m = 1 any assignment with d = 2 gives at least 30, while singles lose at most three each. Such a double exists whenever there is a single, since moving its unique D edge to a missing choice makes its previous representative available to the second edge. When m = 2 any hit on a double or two hits on a single give at least 33 after the cost. A single without a hit loses at most nine. If no such large contribution occurs then the two marks are hit in separate singles, and no assignment makes a loss.

For a ≥ 3 we have mean d at least 3/2. To prove this, discard colors in none of the choice sets, so the union has a + r colors with r ≥ 1. In a single assignment all r remaining missing colors are choices on its unique D edge. The union of choices of the other edges is the set of all a used colors, because the second insertion must use the representative of the first edge. Moving that edge to each of the r colors produces r nonsingle assignments. Every output has at most d preimages, since the changed edge is in D and its former representative is forced by the union just described. For r ≥ 2 this proves the mean bound. In detail, twice the number of singles is at most the sum of d over the nonsingles, and $`4(d-3/2)\ge d`$ for d ≥ 2.

For r = 1 make a graph on assignments by moving one edge to the unique missing color. The degree is d and there are at least a + 1 vertices since every color can be missing. This graph is connected. For two assignments first exchange along the path between the holes in their symmetric difference, making the holes agree. Each remaining alternating cycle can be changed separately. Trace a shortest insertion chain from the current hole to a color on that cycle. Its last step frees the first cycle color encountered. Feed this color along the target cycle in order, restoring the last changed edge of the chain to its target cycle color, and undo the earlier chain steps. All edges before the last chain step lie off the cycle, so this changes precisely that cycle. The graph thus has mean degree at least $`2-2/(a+1)\ge3/2`$.

When a = 3 and m ≤ 1, the expected value of f alone is at least $`30(3/2-1)=15`$, while the cost is at most $`9(3-3/2)=13.5`$. When a = 4 we have m = 0, giving at least 45 against at most $`17(4-3/2)=42.5`$. There are no further cases with t ≥ 2.

## One hole. Counting assignments

Only a > 0 matters. Call the active edges rows, and the colors of the fan their choices, with row sets A_e as above. There are a + 1 colors. Every color can be the hole, so every nonempty family of rows has strictly more choices in its union than its size. For a prescribed hole q, d is the number of rows containing q. A mark has a fixed nonempty set of witness colors, namely the intersection that defines the mark in the five-list argument. Retain one witness per mark. Counting a hit only when that witness is the hole can only reduce f and the credit.

In this part N denotes the total number of assignments at the center. For each color q let $`n_q`$ count assignments with that hole. Write $`D_*=\sum_q n_q d(q)`$. By connectivity of the assignment graph proved above,

```math
 N\ge a+1,\qquad D_*\ge 2N-2 .
```

Call a row narrow if it has two choices and wide otherwise. Write l for the number of wide rows. The narrow rows form a forest on the colors by the strict union condition. There are l + 1 components, including isolated colors. Each component has exactly one color not representing a narrow row there. It is the hole or represents a wide row. Indeed a tree on s colors has s − 1 rows. Once this remaining color is specified the assignment within the tree is forced, by successively assigning the leaves other than the specified color. The wide rows therefore choose distinct components. A hole may be placed anywhere in the unused component.

Write $`n_i`$ for the common hole count of every color in component i, $`s_i`$ for its size, T for the sum of the narrow contributions to d over all assignments and V for the analogous wide sum. Here T is a number used only in the local calculation.

```math
 N=\sum s_i n_i,\quad T=2\sum(s_i-1)n_i,\quad
 D_*=T+V.
```

With one wide row meeting the two components in r and u colors, the respective hole counts are u and r, and $`V=2ru`$. With two wide rows having counts $`x_i,y_i`$ in three components, $`n_i=x_jy_k+x_ky_j`$ where j and k are the other indices, and $`V=\sum_i(x_i+y_i)n_i`$.

### Costs of a narrow row

Fix its representative i and let q be its other choice. All assignments with hole q have this representative. Write K for their number and z for the number of other assignments with the same representative divided by K. The smaller star with that representative fixed has h active rows, where h + 1 is the number of possible holes. The first cost in each of the K assignments is p for this smaller star, with degree d(q) − 1 and hole frequency $`1/(1+z)`$. The two costs together sum to

```math
 K\big(p+Q(z)\big).
```

If h = 0 both vanish. Otherwise $`z\ge1`$, since in every assignment with hole q we can move a fixed other row containing q to q. This change is injective since the resulting hole identifies the former representative. Moreover for $`1\le z<2`$ the price is at most four, so $`p+Q(z)\le7z`$. For $`z\ge2`$ the price is at most 24, so $`p+Q(z)\le17z`$. Thus the sum of both costs on all narrow rows is at most

```math
 17\big((a-l)N-T\big).                         \tag{3}
```

For later calculations, cutting a narrow edge separates its component into two parts. For the representative on the far side of a cut, the unassigned color of its tree is on the near side. With one wide row, if the near side has k vertices of which j occur in the wide row, and the opposite **component** of the forest has size t with u choices in that wide row, then

```math
 K=u,\qquad z=k-1+tj/u,\qquad h=k-1+t\,{\bf1}_{j>0}.
```

Indeed there are ku assignments with hole in the near side and tj with hole in the other component. The price uses d at the endpoint on the near side, less one.

### Costs of wide rows

Their second costs sum to $`3(lN-V)`$. For a positive first cost on a wide row e, at least one other assigned color must be outside the smaller fan. Otherwise every alternative choice besides the hole would be reached, precluding the charge. Thus h ≤ a − 2. When h = a − 2, only one other row is unreached. Its two choices must be the representative i of e and the unreached representative j, since no choice of the unreached row lies in the smaller fan. The wide row is exactly $`\{i,j,q\}`$, with q the hole. Furthermore the pair $`\{i,j\}`$ is an isolated component of the narrow forest. Any other narrow row meeting this pair would have at most one choice left outside the pair, whereas all the reached rows have at least two choices in the smaller fan.

One such isolated pair can serve at most one wide row this way. A second wide row containing the pair with only one further choice could not be among the reached rows. The number of assignments charged for the wide row in this manner is at most twice the hole count of the pair's component. To see this, change the wide representative to q, making its former representative the hole. This is reversible since the pair and q are fixed. In particular, if H counts all these incidences for h = a − 2 then $`H\le T`$, and one can omit from this bound all narrow rows outside the serving pairs.

## One hole. The small cases

The following calculations prove that f plus credit covers the two costs in each conditioned family. Frequencies are always computed before choosing witnesses. We give the details to permit a check without executing code.

### One or two rows

For a = 1 the previous argument applies, and the first cost vanishes. For a = 2 the first cost again vanishes, and the second cost is at most three times the number of singles. When m ≤ 2 the earlier proof works since the credits are at least three. Suppose m = 3. Two narrow rows give a path on three colors with one assignment per hole. Its two end holes have d = 1, and its middle hole has d = 2. Before counting hits the total f is −27. The first hit on an end increases f plus credit by 10 and the second by 13. A first hit on the middle gives 13 and its second gives 34. A third hit at any hole gives at least 34. Three hits therefore add at least 33, paying for the two singles. With one wide row the assignment counts for the d = 1 hole and the two d = 2 holes are 2, 1, 1. The initial total is −36 and the three smallest increases sum to at least $`13+13+20`$. With two wide rows there are no singles, each hole has multiplicity two and the first increases are 26, against an initial −54.

### Three rows

The first cost per assignment is at most $`8(d-1)`$, since it vanishes for singles and is at most four per D edge. The second is at most $`9(3-d)`$ in aggregate, as in the proof with several missing colors. When m ≤ 1, $`31D_*\ge49N`$ suffices, which holds for N ≥ 5. With N = 4 all four hole counts are one, and the two tree shapes have total costs at most 42 as calculated below. They have $`30(D_*-N)=60`$ available.

Take m = 2. Let $`L_i`$ count assignments with d = i. The value before hits is

```math
 B=30L_3-6L_1=30(D_*-2N)+24L_1.
```

The first hit at a color of multiplicity r and d = 1 adds $`23r`$ if infrequent and $`13r`$ if frequent. A frequent color has multiplicity at least two. At d ≥ 2 the increase is $`33r`$. A second hit on the same color adds at least $`33r`$. Thus two hits always add at least 46.

* No wide row. On the four-color path the outer cuts each cost 14 and the middle cut costs six. The initial value is −12. On the star each edge costs at most 14 and the initial value is 12.
* One wide row. The two trees have sizes three and one, or two and two. In the first case let u count wide choices in the three-vertex path. For u = 2 on both leaves, u = 2 on a leaf and the center, and u = 3, respectively, the pairs (B, total cost) are $`(-12,37),(12,45),(12,62)`$. For example the narrow costs by edge are $`(17,17),(14,28),(31,31)`$ by the cut formula. The wide costs are $`3,3,0`$. In the first case the only degree-one hole has multiplicity two and the increases sum to at least $`26+33`$. In the last case they sum to at least 66. For two trees of order two the wide counts are (1,2) or (2,2), up to interchange. For (1,2) the hole counts are (2,1), so $`B=-12`$ and the only degree-one hole has frequency exactly one third, giving minimum increases totaling at least 66. The narrow cost in the first component is 14, in the second 28, and the wide cost is six. For (2,2), all holes have degree two and multiplicity two. The initial value is zero, the increases at least 132 in total, and the narrow costs total 56.
* Two wide rows. There is one pair and two singletons. Write the two row counts in this order. Each row is one of $`(2,1,0),(2,0,1),(1,1,1),(2,1,1)`$. The cost is at most $`15N-5T-3V\le9N+6`$. If both rows meet both singletons, N ≤ 12 and all hole counts are at least two. Unless both rows meet the pair in the same single vertex, there are no degree-one holes, so the increases alone give at least 132. In that exception N = 8, $`L_1=L_3=2`$, and B = 48. Otherwise assume the first row is (2,1,0). The second is (2,0,1), (1,1,1) or (2,1,1). The triples $`(N,L_1,L_3)`$ are $`(6,4,2),(7,3,1),(8,4,2)`$. In the first case each degree-one hole has multiplicity two out of six and is infrequent, so its first increase is 46. In the other two cases every degree-one hole has multiplicity at least three and first increase at least 39. Thus in all three cases $`B\ge12`$ and the two increases total at least 66.
* Three wide rows. At least one color occurs in every row, since each row omits at most one. This color is the hole in at least two assignments. Indeed after deleting it each row has at least two choices, so an assignment of the three remaining colors admits an alternating cycle. Thus $`L_3\ge2`$. Also $`L_1\le L_3+2`$ by connectivity and $`L_2\le18`$ by counting the at most six assignments at each remaining color. The cost is $`3(2L_1+L_2)`$. Subtracting this from $`B+46`$ gives at least $`18L_3-24-3L_2+46>0`$.

### Four rows

Write

```math
 M=\min\left(30N,\min_q (30+w(q))n_q\right).
```

Since m ≤ 1, we have at least $`30(D_*-N)+M`$ available. Here $`M\ge33\min_q n_q`$. For every color of multiplicity one and d ≤ 2 its contribution to the inner minimum is 46. The two costs together are at most

```math
 (68-14l)N-17T+V.                                \tag{4}
```

This follows from (3), because the wide first prices are at most four. Hence it suffices that

```math
 (98-14l)N\le47T+29V+M.                          \tag{5}
```

For l ≥ 3 use $`47T+29V\ge58N-58+18T`$. When l = 3 we have $`T\ge2`$, and when l = 4 we need only $`N\ge5`$.

**No wide rows.** The choices form a tree on five colors. All hole counts are one. Each side of a cut of size 1, 2, 3 or 4 gives cost at most 0, 3, 14 or 51, respectively. The last number drops to 27 when the endpoint on that side has degree at least three. The path costs at most $`2(51+17)=136`$ and has $`90+46`$ available. The star costs at most 108 and the tree with arms of lengths 1, 1, 2 costs at most $`27+27+51+17=122`$. Both have at least 123 available.

**One wide row.** First suppose the two trees are a singleton and a tree on four colors. The wide row contains the singleton and u ≥ 2 colors in the tree. We have N = u + 4, $`D_*=2N-2`$, and the wide cost is $`3(4-u)`$ since there is no isolated pair. We have at least $`30u+93`$ available. Say that a color is marked here if it belongs to the wide row. For a leaf edge the cut formula gives

```math
 17u+10-14\,{\bf1}_{\text{leaf marked}} + p
```

as cost, with p at most 24 and zero if the attachment has degree at least three counting the wide row. This uses $`Q(u+2-j)=17(u+2-j)-24`$ on the nonleaf side, with j the leaf indicator. On the star all p vanish, and the total including the wide cost is at most $`34u+56`$. On the path let c be the number of marked internal vertices. The two leaf costs sum to at most $`20u+68-10c`$. Each side of the middle cut with j = 0, 1 or 2 marked colors costs at most 3, 14 or 28 respectively, giving a sum at most $`6+11u+3c`$. The total is at most $`28u+86-7c`$.

It remains to take trees on two and three colors. Write r and u for the respective wide counts. For r = 2 and u ≥ 2 we have $`N=2u+6`$, $`T=2u+8`$, $`V=4u`$, and $`M\ge66`$. These satisfy (5) for l = 1 and u ≥ 2. For r = 2 and u = 1 the two-vertex tree costs 102. If the unique marked vertex in the three-vertex tree is its center the latter tree costs 40. If it is a leaf the two edge costs are 20 and 68. The wide cost is at most $`12+8`$, since only the two assignments with that unique marked vertex missing can incur the positive first cost. We have $`180+46`$ available.

For r = 1 and u ≥ 2, the two-vertex tree costs 21, since the nonzero side has $`K=u`$, $`z=3/u<2`$ and $`p=4`$. The wide cost is nine. If both leaves alone, a leaf and the center alone, or all three vertices are marked in the second tree, the two edge costs there are respectively $`(65,65),(41,61),(75,75)`$. For example the last pair comes from $`14+Q(5)`$ on each edge. The available amount is at least 183 for u = 2 and 243 for u = 3.

**Two wide rows, component sizes 3, 1, 1.** Write x and y for the wide choice counts, with the size-three component first. Each row must meet at least one singleton by the strict union condition. The first cost on wide rows vanishes since there is no isolated pair. If both rows meet both singletons, let $`r=x_1+y_1\ge2`$. The hole counts are $`(2,r,r)`$, so $`N=6+2r,\ T=8,\ V=6r`$ and (5) follows directly.

Otherwise take the rows to be $`(u,1,0)`$ and $`(v,k,1)`$ with $`k\in\{0,1\}`$. Write $`R=(1+k)u+v\ge4`$. The hole counts are $`(1,u,ku+v)`$, giving $`N=3+R,\ T=4,\ V=2R`$. Thus the available amount is at least $`30R+63`$, and the wide costs total 18. The initial bound (3) for the two narrow edges is $`34R+34`$. We improve it on the leaf sides of the three-vertex path. For a leaf, let i and j indicate membership in the two rows. On its side of the cut, $`K=1`$ and $`z=(1+k)i+j`$, since either wide row can use the leaf and the other then takes a singleton. Here h ≤ 2, since the possible holes on this side are the leaf and the two singletons. For z = 0, 1, 2, 3 the cost is at most 0, 7, 14, 31, saving at least 6z compared with (3). The z values on the leaves sum to at least R − 3, as the center accounts for at most three. Our final upper bound is $`34R+52-6(R-3)\le30R+63`$.

**Two wide rows, component sizes 2, 2, 1.** Denote the hole counts by A, B, C in that order, so $`N=2(A+B)+C`$ and $`T=2(A+B)`$. Put $`J=D_*-2N+2`$. Now (5) reads

```math
 12C+58\le 12(A+B)+M+29J.
```

When both rows meet the singleton write them as $`(u,v,1),(s,t,1)`$. Then $`A=v+t`$, $`B=u+s`$, $`C=ut+vs\le A+B`$ and $`J=2(A-1)(B-1)`$. Thus A, B ≥ 2 suffice. If A = 1, then the second pair meets only one wide row, B ≥ 3 and C ≤ 2. For B = 4 the bound $`M\ge33`$ suffices. For B = 3 the only possibility up to interchanging the two rows is $`(2,0,1),(1,1,1)`$, since each wide row has at least three choices. Then C = 2, and using just 33 for M leaves a gap of one in (5). But the row $`(1,1,1)`$ contains no entire pair. It therefore incurs zero first cost, saving at least four from the allowance of four per D occurrence used in (4). It has at least one D occurrence since every color can be missing. The case B = 1 is symmetric.

Otherwise take the rows to be $`(u,v,1),(s,t,0)`$. We have $`A=t,\ B=s,\ C=ut+vs,\ J=2(s-1)(t-1)`$. If s = t = 2 then $`C\le8`$ and $`M\ge66`$, which suffice. Up to symmetry the remaining case is s = 1 and t = 2. We have $`N=6+C,\ T=6,\ V=4+2C`$. The narrow costs are at most $`102+34C`$. The wide second costs are 24. The first wide row could have positive first cost only if it contains an isolated pair and the singleton, with the singleton missing. But that hole has d = 1. On the second row a positive first cost requires the unique choice in the first pair to be missing. This gives at most two charges of four. If C ≥ 5 then u = 2, so that choice also lies in the first row and the two charges are at most one each. For $`C\le4`$ the total is therefore at most $`134+34C`$, and for $`5\le C\le6`$ it is at most $`128+34C`$. Both are at most $`153+30C`$, the required lower bound on the available amount.

### Five rows

There are no marks. We have $`30D_*`$ available. By (3) and the wide-row estimate it is sufficient that

```math
 (85-14l)N+16H\le47T+29V.                     \tag{6}
```

Indeed each wide first charge is at most four, except at h = 3 where it is at most 24. At h = 3 a charge exceeding four requires the hole to be incident to exactly two rows. Count only these larger charges in H, each contributing at most 20 above the allowance of four. In the reverse assignment obtained by switching the wide representative to the hole, that wide row has first cost zero. Its old representative is now the hole, and the narrow pair gives a second reached alternative in the wide row. This saves the four units that were allowed there. The reverse changes are injective for each wide row and disjoint from its own large charges, proving (6) with the coefficient 16.

For l ≥ 3 use $`H\le T`$ and $`31T+29V\ge58(N-1)\ge43N`$. For l = 2 there are three narrow rows. It suffices that $`N+18T-16H\ge58`$. If at most one isolated pair supports a large charge then $`T-H\ge4`$, which suffices. Otherwise two distinct pairs support such charges, so all components have order two. Each of the two wide rows contains its own serving pair and one extra color. This extra color lies in the third pair, since otherwise it would have degree at least three. Thus each color of the third pair can be the hole in four assignments. This gives $`T-H\ge8`$.

For l = 1 write the sizes as s and $`6-s`$ and the wide counts as r and u. Substituting $`N=su+(6-s)r,\ T=2N-2(r+u),\ V=2ru`$ into (6) gives

```math
 23N+58ru-94(r+u)\ge16H.
```

If both wide counts are at least two, H = 0, and this holds already at r = u = 2 and increases with either count. Otherwise take r = 1. The left side is $`8+(23s-36)(u-1)`$. For s ≥ 2 this suffices, since a nonzero H would require s = 4, u = 2, with $`H\le2`$. For s = 1 the wide row has zero first charge. Indeed the singleton has degree one, and when the hole is in the other component the smaller fan contains that entire tree with at least two wide choices. Now N = u + 5, T = 8, V = 2u. Using (3) plus the wide second cost leaves a margin $`21-5u`$. If u = 5 take a leaf edge of the five-vertex tree. Its leaf side costs three against the 17 allowed in (3), giving the required saving.

For l = 0 the narrow rows form a tree on six colors and the budget is 300. Splits of sizes 1 and 5, 2 and 4, or 3 and 3 cost at most 66, 54, or 28 respectively. In the first case the bound drops to 44 when the attachment has degree at least four. In the second it drops to 30 when the endpoint in the four-vertex side has degree at least three. The path costs at most $`2(66+54)+28`$. With three leaves the arms have lengths 1, 1, 3 or 1, 2, 2. The respective costs are at most $`3\cdot66+54+28`$ and $`3\cdot66+2\cdot30`$. With four leaves the internal edge either splits the tree in half, giving at most $`4\cdot66+28`$, or has a degree-four endpoint, giving at most $`3\cdot44+66+54`$. The star costs at most $`5\cdot44`$. All are within budget.

## Conclusion

Sum the local inequalities after removing the conditionings on the stars. Since the expected total credit does not exceed the expected total costs, the expected sum of f is nonnegative. Some coloring of the prescribed P has nonnegative sum, and the weighted gain bound gives a set of gain at least |D|. The cover argument of the five-list proof yields the desired triangle cover. No computation is needed for this case analysis.
