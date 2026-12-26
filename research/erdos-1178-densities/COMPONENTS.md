# A bound on projected component sizes in the Brown–Erdős–Sós problem

OpenAI Codex and Cinna Davis, 26 December 2026

Let $`H`$ be a simple $`r`$-uniform hypergraph with $`n`$ vertices and $`m`$ edges. Call it *free* if every $`k`$ distinct edges span at least $`(r-2)k+4`$ vertices. For $`r,k\ge4`$ we project at each edge of a suitable linear subhypergraph. Within each bowtie component, the projected components taken over all roots have average size at most $`2r+13`$, independent of $`k`$. An estimate for the degrees on the deleted edges then gives a density bound for the original hypergraph.

## 1. The finite bound

**Theorem.** Let $`r\ge 4`$ and $`k\ge 4`$ be integers. Put $`h=r-2`$, $`t=k-2`$ and

```math
 D=\begin{cases}
 t & t\le r,
 \\ \min\{2r+13,\ t-1+3/(t+1)\} & t\gt r,
 \end{cases}
 \qquad L=h+\frac1D.
```

Every free simple system satisfies

```math
 m\le \frac{n\bigl(n+(r^2-1)k\bigr)}{r^2L}+\frac{(k-1)n}{r}
 \le \frac{n^2}{r^2L}+\frac{3kn}{r}. \tag{1}
```

For triples with $`k\ge4`$ we obtain $`m\le 49n^2/495+kn`$ by keeping the finite errors in the earlier triple-system proof. Section 7 gives the details.

Write $`b(r,k)`$ for the limsup as $`n\to\infty`$ of the largest $`m/n^2`$ among free simple systems, with $`r,k`$ fixed. Since $`D\le 2r+13`$, for each $`r\ge 4`$ we have

```math
 \sup_{k\ge4} b(r,k)
 \le \frac{1}{r^2(r-2)}
 \left(1-\frac{1}{1+(r-2)(2r+13)}\right). \tag{2}
```

For example, $`b(4,k)\le 21/688`$ for every $`k\ge4`$. At $`r=3`$ we have $`49/495\lt19/180`$, the right side of (2). Thus for every $`r\ge3`$, $`k\ge4`$ and $`n\ge1`$, the right side of (2) times $`n^2`$, plus $`3kn/r`$, bounds $`m`$. In particular (2) bounds the limsup of $`m/n^2`$ along sequences with fixed $`r`$ and $`k=o(n)`$. When $`r`$ varies, the error $`3kn/r`$ divided by $`n^2/(r^2h)`$ is $`3krh/n`$. Thus $`kr^4=o(n)`$ suffices to make the relative error smaller in order than the saving in (2).

A system is *linear* if distinct edges intersect in at most one point. For linear systems with $`n\ge ht+1`$, Gishboliner and Solymosi's Theorem 1.1 gives the threshold $`n^2/(r^2s)+n/r`$, where $`s=h+1/t`$. In (1) the quadratic coefficient agrees with theirs for $`t\le r`$ and is strictly smaller for $`t\gt r`$. Their additive term is smaller. The conjecture in Erdős problem 1178 calls for $`b(r,k)=0`$. All the upper bounds here are positive.

## 2. Projections in a linear system

In a linear system a *bowtie* is an unordered pair of intersecting edges. A *loose triangle* consists of three edges whose three pairwise intersections are distinct points. The bowtie graph has the bowties as vertices. For each loose triangle, join its three bowties to one another. A component *supports* the original edges occurring in its bowties. We include isolated bowties.

Suppose for now that a free linear system $`R`$ has the following property.

> If $`2\le j\lt k`$ and the bowtie graph of a family of $`j`$ edges of $`R`$ has a component supporting the whole family, then its union has at least $`hj+3`$ points.

The graph in this condition is formed using just the chosen family. We will produce such an $`R`$ by deletion. Write $`m_0`$ for its edge count and $`u_v`$ for its degrees, retaining the original vertex set. We prove

```math
 L\sum_v u_v(u_v-1)\le (n-r)m_0. \tag{3}
```

Fix a bowtie component $`C`$ with $`T`$ supporting edges. Starting at any bowtie, repeatedly mark the three bowties of a loose triangle incident to a marked bowtie, initially marking the starting bowtie. This reaches all of $`C`$. Record the two initial edges in either order and each further edge at its first appearance. A step adds at most one edge, which must meet the preceding union at two distinct points. Each prefix of $`j\ge2`$ edges spans at most $`hj+3`$ points. The marked bowties at that stage are connected using loose triangles of the prefix and support every edge in it. Freeness rules out a prefix of length $`k`$. Consequently $`T\le k-1`$, and the displayed condition forces equality in the span bound for every prefix of length at least two.

Call a point of an edge *old* if an earlier edge in this order contains it, and *new* otherwise. The first edge has no old points, the second has one and every later edge has exactly two. Each point has a unique edge introducing it. These terms refer throughout to the chosen order in $`C`$.

At a root edge $`e`$ project each other edge $`f`$ meeting it to $`f\setminus e`$, a set of $`h+1`$ exterior points. We call this a rooted member, with contact $`e\cap f`$ identified with its unique point. Components of a projection are the connected components of the intersection graph on its members. Adjacent members from $`f,g`$ form a loose triangle with $`e`$, by linearity. Hence an entire projected component belongs to the same bowtie component as each of its bowties $`\{e,f\}`$.

The $`w`$ members of a projected component together with their root are supported by one component of their own bowtie graph, also when $`w=1`$. We have $`w\le T-1\le t`$. Growing the projection in connected order uses at most $`hw+1`$ exterior points. The condition on $`R`$ gives at least $`h(w+1)+3-r=hw+1`$. The bipartite incidence graph of the members and their exterior points is therefore a tree. It is connected with $`(h+1)w`$ incidences and $`(h+1)w+1`$ vertices.

For $`C`$ let $`P`$ count the nonempty projected components belonging to it, summed over roots, and let $`U`$ count their members with the root distinguished. Every supporting edge is a root at least once, so $`P\ge T`$. We will show $`U\le DP`$ for each $`C`$. The exterior point count with roots distinguished is then $`hU+P\ge LU`$. At a fixed root the exterior point sets of distinct components are disjoint. Summing over $`C`$ gives (3), since every ordered pair of intersecting edges occurs once and each root has at most $`n-r`$ exterior points.

## 3. Counting the contacts in a bowtie component

Let $`a`$ count bowties of $`C`$ whose intersection is new in one edge. The later edge and the old point in it specify the introducing edge uniquely. Thus $`a\le 2T-3`$. This uses only pairs whose bowtie belongs to $`C`$.

Call a rooted member *special* if its contact is new in the member's original edge. There are $`a`$ such members. Each root has at most two, since their contacts are old in the root and have unique introducing edges. The reverse orientations give exactly $`a`$ nonspecial members with contact new in the root.

We partition the nonspecial members at each root into groups. In the intersection graph delete the special members, and cut the adjacency of any two nonspecial members whose common exterior point is new in either edge. The groups are the resulting nonempty connected components.

**Number of cuts.** Consider a cut at root $`e`$ between members from $`f,g`$, meeting at $`x`$ new in $`f`$ and old in $`g`$. The pair $`\{f,g\}`$ belongs to $`C`$ by the loose triangle, and is one of the $`a`$ bowties. Both contacts with $`e`$ are old in the respective members. For $`g`$ there is at most one choice besides $`x`$, and for $`f`$ there are at most two choices. The contacts are distinct and determine $`e`$ by linearity. This bounds the total number of cuts by $`2a`$, including the choice of root.

**Number of groups.** Delete special members first. Deleting a member can split its component into at most $`r-1`$ pieces, since each piece must touch one of its exterior points and neighbors at the same point stay connected. Each subsequent cut adds at most one component. The number $`G`$ of groups therefore satisfies

```math
 G\le P+(r-2)a+2a=P+ra.
```

In each surviving member at most one old point is exterior, since an old point was used for the contact. Every surviving adjacency uses a point old in both members. It follows along paths that every nonsingleton group has one common old exterior point. Its members meet the root at distinct points by linearity. Thus each group has at most two contacts old in the root. Let $`F`$ count those with two. Including the special members and their reverse orientations gives

```math
 U\le G+F+2a.
```

**Groups with two old contacts.** Now make the same cuts between nonspecial members first, keeping all adjacencies involving special members. There are at most $`P+2a`$ intermediate components, at least $`a/2`$ of which contain a special member. Each intermediate component without one gives just one group.

In each remaining intermediate component any group counted by $`F`$ had a special neighbor $`f`$ before deletion. Write $`y`$ for the group's common old exterior point. Its two old contacts exhaust the old points of the root $`e`$. The contact of $`f`$ is one of them, so $`f`$ cannot contain $`y`$ without meeting a group member twice. Its adjacency to some member $`g`$ of the group uses an exterior point $`x\ne y`$. The two old points of $`g`$ are $`y`$ and its contact, so $`g`$ introduced $`x`$ and $`x`$ is old in $`f`$. Given the rooted special member and one of its at most two old points, the unique introducer specifies $`g`$ and hence its group. This accounts for at most $`2a`$ such groups.

The final partition is identical in both counts. We obtain $`F\le P+2a-a/2+2a`$ and

```math
 U\le 2P+\left(r+\frac{11}{2}\right)a
 \le (2r+13)P, \tag{4}
```

using $`a\le 2T-3`$ and $`T\le P`$.

### The dependence on the uniformity

For a local example take disjoint sets $`X,Y`$ of size $`r-1`$ and a point $`c`$ outside them. Use the edges $`X\cup\{c\}`$, $`Y\cup\{c\}`$ and, for each $`(x,y)\in X\times Y`$, the pair $`\{x,y\}`$ with $`h`$ private points. Put $`Q=(r-1)^2`$ and take $`k\gt Q+2`$. The system is linear and every $`j\ge2`$ edges span at least $`hj+3`$ points. With both initial edges present this is equality. With one present the pairs supply at least one more point outside it besides their private points. With neither present the pairs use at least three points of $`X\cup Y`$.

Each pair edge forms a loose triangle with the two initial edges. Two pair edges meeting in $`X`$ form a loose triangle with $`Y\cup\{c\}`$, and conversely. There is one bowtie component and one projected component per root. At each initial root the other initial edge connects all members. At a pair root the initial edges meet at $`c`$ and connect all other members. The two initial roots each have $`Q+1`$ members and the other roots each have $`2r-2`$. Thus

```math
 \frac UP=\frac{2rQ+2}{Q+2}=2r-\frac{4r-2}{Q+2}.
```

This shows why a local bound of $`(2-\varepsilon)r`$ for a fixed $`\varepsilon\gt0`$ would fail as $`r`$ grows. The example gives no positive lower bound on $`b(r,k)`$.

## 4. Changing the root of a largest projection

It remains to improve $`U\le tP`$ when $`t\gt r`$. Call a projected component *full* if it has $`t`$ members. If one occurs in $`C`$, then $`T=t+1`$. Its root meets all other supporting edges, and at most one full component can occur at any root in $`C`$.

Fix a full component at $`e`$ and color its members by their contacts with $`e`$. Members of the same color are disjoint in projection, by linearity. Each other full root corresponds to a member that meets every differently colored member in projection. Indeed the original edges meet, and their contacts on $`e`$ are distinct.

Two such members of the same color would be disjoint. At most one member can meet both, since two different connecting members give different paths in the incidence tree. Connectivity requires a second color, so there is exactly one member of a different color. Every other member must meet it, using distinct points since they are pairwise disjoint. This gives $`t-1\le r-1`$, a contradiction.

Three such members of different colors would meet pairwise, hence at a common point by acyclicity of the incidence graph. Every further member meets at least two of these three, so must contain that point by uniqueness of paths in the tree. This requires $`t`$ distinct colors on a root of size $`r`$.

Including $`e`$, at most three roots are full. As $`P\ge t+1`$ in this case, we have $`U/P\le t-1+3/(t+1)`$. In the absence of a full component, $`U/P\le t-1`$. Together with (4) and the elementary bound $`U\le tP`$ this proves $`U\le DP`$, completing the proof of (3).

## 5. Passing to a simple system

Return to the original free simple system $`H`$. Throughout the proof $`d_v`$ denotes its initial degrees. Set

```math
 n'=n+(r^2-1)k,\qquad s=h+\frac1t,\qquad s_2=h+\frac1{t-1}.
```

**Projection at a set.** Suppose $`S`$ contains $`j`$ specified edges, where $`1\le j\lt k`$ and $`\lvert S\rvert\le hj+2`$. We claim

```math
 \sum_{v\in S}d_v\le \frac{n}{\sigma}+(r+1)k\le\frac{n'}{\sigma},
 \qquad
 \sigma=\begin{cases}s & j=1,\\ s_2 & j\ge2.\end{cases} \tag{5}
```

Fewer than $`k`$ edges meet $`S`$ in at least two points. Otherwise one could extend the specified family to $`k`$ such edges, adding at most $`h`$ points per edge. Project each edge meeting $`S`$ exactly once onto its $`h+1`$ exterior points, retaining distinct labels even when the projected sets coincide.

Put $`q=k-j`$. A connected selection of $`q`$ members would use at most $`hq+1`$ exterior points, contradicting freeness. Thus every component has fewer than $`q`$ members. Moreover, components using at most $`hw`$ exterior points for $`w`$ members together have fewer than $`q`$ members. Otherwise take whole such components up to the last one needed, and in that one take a connected prefix to reach $`q`$ exactly. This again uses at most $`hq+1`$ exterior points.

When $`q=1`$ the projection is empty. In all other cases the remaining components use $`hw+1`$ exterior points each, with $`w\le q-1`$. Their point sets are disjoint and each uses at least $`\sigma`$ points per member. Thus at most $`n/\sigma+k`$ edges meet $`S`$ once. The edges meeting it more often contribute at most $`rk`$ incidences. Since $`\sigma\le r-1`$, this proves (5). The argument also works for $`r=3`$.

**Deletion.** First form the graph on the edges of $`H`$ in which adjacency means an overlap of at least two points. By connected growth a component of $`j`$ edges spans at most $`hj+2`$ points and has $`j\lt k`$, since a connected prefix of size $`k`$ would be forbidden. Call a block of $`j`$ edges *exact* if it spans $`hj+2`$ points, and *short* if it spans fewer.

Keep all singleton components. Delete every short component and every exact component of size at least three. For $`r\ge5`$ delete both members of each exact pair component. For $`r=4`$ retain one uniformly chosen edge of each exact pair component, deleting the other. The remaining system is linear.

Next, while some family of $`2\le j\lt k`$ edges violates the condition in Section 2, delete all its edges as a block. Each such block has $`j\ge4`$, since two linear edges span at least $`2r-1`$ points and three span at least $`3r-3`$. The final system $`R`$ satisfies (3) for every outcome of the choices.

Let $`m_{\mathrm{sh}}`$ count all edges deleted in short blocks from both stages. For each vertex $`v`$, the **sum of the sizes** of the short blocks whose supports contain $`v`$ is less than $`k`$. Indeed, in any such block we can start with an edge through $`v`$ and take a prefix of any size $`w`$ using at most $`hw+3`$ points including $`v`$. Use connected growth in the first stage or the bowtie traversal in the second. If the sum reached $`k`$, take whole blocks through $`v`$ and a last prefix to reach $`k`$ edges exactly. Each whole short block of size $`j`$ uses at most $`hj`$ points outside $`v`$. The final prefix gives at most $`hk+3`$ points in all. The blocks are edge-disjoint, so this contradicts freeness. Each support has at least $`r`$ points. Summing over vertices gives

```math
 m_{\mathrm{sh}}\le (k-1)n/r. \tag{6}
```

**Centering the degree estimate.** Put

```math
 b_0=\frac{n'}{rL},\qquad N=\frac{nn'}{r^2L},\qquad
 y_v=(b_0-d_v)_+,\qquad x_+=\max\{x,0\}.
```

By (3), $`\sum_v u_v^2\le ((n-r)/L+r)m_0\le (n'/L)m_0`$, since $`L\le r-1`$. Expanding about $`b_0`$ and using $`nb_0^2=rb_0N`$ yields

```math
 \sum_v (b_0-u_v)^2\le rb_0(N-m_0). \tag{7}
```

At the support $`S`$ of any exact block of $`j\ge2`$ edges, (5) gives

```math
 \sum_{v\in S} y_v\ge (hj+2-rL/s_2)b_0. \tag{8}
```

In (8) the support is the actual union of the block. This matters when we sum over deletions, because every support point occurs in at least one edge of that block.

For $`r\ge5`$ the pointwise inequality

```math
 (b_0-u_v)^2\ge 4(d_v-u_v)y_v
```

follows from $`(x+z)^2\ge4xz`$ when $`d_v\le b_0`$, and from $`y_v=0`$ otherwise. A vertex belongs to at most $`d_v-u_v`$ deleted blocks, even if their supports overlap. Thus each exact deleted block contributes at least $`4\sum_{v\in S}y_v`$ to the sum on the right. In (8) we may replace $`s_2`$ by the smaller $`s`$. We have

```math
 4(hj+2-rL/s)\ge rj \qquad (j\ge2).
```

Indeed the difference increases with $`j`$. At $`j=2`$ the condition is $`L/s\le 3/2-2/r`$. For $`t\le r`$ the ratio is one. Otherwise $`D\ge r`$, so $`L/s\le 1+1/(hr)\le16/15\lt11/10\le3/2-2/r`$. Hence (7) gives

```math
 rb_0(m-m_0-m_{\mathrm{sh}})\le rb_0(N-m_0).
```

This proves $`m\le N+(k-1)n/r`$ for $`r\ge5`$.

## 6. Retaining one edge of a pair in uniformity four

Here $`h=2`$. Write $`\rho=L/s_2`$. We have $`\rho\le43/42`$, since $`D\ge t-1`$ through $`t=22`$ and $`D=21`$ thereafter. At each vertex write $`d_v-u_v=P_v+H_v`$, where $`P_v`$ counts incidences deleted in the initial random choices at exact pairs and $`H_v`$ counts all other deleted incidences. If an edge retained at a pair is subsequently deleted, its deletion is counted in $`H_v`$ alone.

Suppress vertex subscripts for the following inequality.

```math
 (b_0-u)^2\ge 4Py+\frac{13}{4}Hy+\frac35(y-P)_+^2. \tag{9}
```

For $`d\gt b_0`$ the right side vanishes. Otherwise, after subtracting the first two terms we have $`(y-P-H)^2+3Hy/4`$. For $`x=y-P\ge0`$ this is at least

```math
 (x-H)^2+\frac34Hx
 =\left(H-\frac58x\right)^2+\frac{39}{64}x^2
 \ge \frac35 x^2.
```

For $`x\lt0`$ nonnegativity suffices. By (8) the middle term of (9), summed over vertices, contributes at least $`4jb_0`$ for each exact block of $`j\ge3`$ deleted edges. Indeed $`(13/4)(2j+2-4\rho)\ge4j`$ at $`j=3`$ and the left side increases faster. This holds for every outcome, including for blocks formed in the second stage.

Let $`\ell_v`$ count exact pair components in which $`v`$ belongs to only one member. A common point loses one of two incidences, and a point exclusive to one edge loses its incidence with probability $`1/2`$. Thus $`\mathbb E P_v\le d_v/2`$ and $`\ell_v\le d_v`$. By convexity,

```math
 \mathbb E (y-P)_+^2\ge (y-d/2)_+^2
 \ge \frac{\ell}{4}(7y-3b_0). \tag{10}
```

When the last side is positive, $`d=b_0-y`$, $`3y\gt b_0`$ and

```math
 (3y-b_0)^2-(b_0-y)(7y-3b_0)=4(2y-b_0)^2.
```

This proves (10), since a nonpositive right side is automatic.

For one exact pair let $`J`$ consist of its two shared points and $`I`$ of its four exclusive points. Summing the first and last terms of (9) in expectation and expanding the counts $`P_v,\ell_v`$ over pairs gives a contribution per pair of at least

```math
 \begin{aligned}
 4\sum_{v\in J}y_v+2\sum_{v\in I}y_v
   +\frac3{20}\left(7\sum_{v\in I}y_v-12b_0\right)
 &\ge \frac{61}{20}\sum_{v\in I\cup J}y_v-\frac95b_0
 \\ &\ge \left(\frac{61}{20}\frac{40}{21}-\frac95\right)b_0
 =\frac{421}{105}b_0 .
 \end{aligned}
```

The second inequality uses (8) with $`j=2`$ and $`6-4\rho\ge40/21`$. This exceeds $`4b_0`$, the amount required for the one edge deleted at this pair. No independence from the later block choices is needed. Together with (7) this gives

```math
 4b_0(m-\mathbb E m_0-\mathbb E m_{\mathrm{sh}})
 \le 4b_0(N-\mathbb E m_0).
```

Canceling the term in $`\mathbb E m_0`$ and using (6) proves the first inequality of (1). Finally,

```math
 \frac{r^2-1}{r^2L}+\frac1r\le\frac1{r-2}+\frac1r\le\frac3r
 \qquad (r\ge4).
```

This completes the proof of (1).

## 7. The finite error for triples

The coefficient and the projection argument in this section come from OpenAI Codex and Cinna Davis, *An absolute density gap for the Brown–Erdős–Sós problem*, Sections 2–3 and 5–6. We give the finite estimates to specify the dependence on $`k`$.

<https://github.com/1337isnot1337/solved-conjectures/blob/96ec6dd1486f7b5b3ef4e86923d1c6dc075b1b4f/research/erdos-1178-densities/README.md>

**Proposition.** For $`k\ge4`$ every free simple triple system satisfies

```math
 m\le \frac{49}{495}n^2+kn.
```

Put $`\beta=49/495`$ and suppose we have a counterexample of least order for fixed $`k`$. Deleting a vertex gives $`d_v\gt\beta(2n-1)+k`$ for every vertex. By (5) with $`r=3`$, any set of size at most $`j+2`$ supporting $`j\lt k`$ triples, $`j\ge1`$, has degree sum at most $`n+4k`$. Six minimum degrees exceed this. Thus no $`j`$ triples span between six and $`j+2`$ points for $`2\le j\le k`$, using freeness at $`j=k`$.

On any such support of size four or five with $`j\lt k`$, fewer than $`k`$ edges meet the support at least twice. Since the minimum degree exceeds $`k`$, we can add a triple meeting it once. This excludes three triples on four points and four on five, by extending to four on six and five on seven, respectively, or by freeness if already at $`k`$. When $`k=4`$ it also excludes three on five.

### Blocks of triples

Take all families of three triples on five points as blocks. Next take all pairs on four points, called *diamonds*, outside those blocks. The remaining triples form singleton blocks.

These blocks partition the edges and distinct supports meet in at most one point. In fact two distinct three-edge blocks sharing $`q`$ edges and at least two points span at most $`8-q`$ points on $`6-q`$ edges. Their union has at least six points since four on five is excluded. For $`6-q\le k`$ this violates the support bound above. If $`6-q=k+1`$ then any $`k`$ of the edges violate freeness. The only larger case would have $`k=4`$, when three-edge blocks are impossible. The same calculation with $`5-q`$ edges and at most $`7-q`$ points applies to a diamond and a three-edge block unless the diamond lies in that block. Diamonds sharing an edge would give three triples on at most five points, and two edge-disjoint diamonds sharing two points would give four on at most six. Finally a singleton sharing two points with another block would form a diamond, form a three-edge block, or give four triples on at most six points.

Each three-edge block contains a diamond since three linear triples use at least six points. Choose such a diamond in each. Retain one triple of each chosen diamond, one of each two-edge block and each singleton. The retained system is linear. Any $`2\le j\le k`$ retained triples span at least $`j+3`$ points by linearity for unions of size at most five and the preceding support bound for larger unions. Let $`Z,Y`$ count the two-edge and three-edge blocks, respectively. The retained degrees $`b_i`$ satisfy

```math
 \sum_i b_i^2\le \left(\frac89(n-3)+3\right)(m-Z-2Y). \tag{11}
```

### The retained degree estimate

We recall the count giving (11). Project at each retained triple. As in Section 2 each projection is a forest, now a graph of maximum degree at most three. Let $`B,A,C`$ count bowties, loose triangles and bowtie components. A *sail* consists of a base triple, a point outside it and the three triples joining that point to the three base points. Write $`Q`$ for their number.

In the traversal of each bowtie component, for every arriving triple $`g`$ form a graph on earlier triples $`f`$ with $`\{f,g\}`$ in that component. Join two if they form a loose triangle with $`g`$. The degree of $`f`$ is at most two. Each neighbor must use the other old point of $`g`$ and one of the two points of $`f`$ outside $`g`$, which determine it. A degree-two vertex gives a sail with base $`f`$ and with $`g`$ the latest of the other three triples. All its bowties are in the same component, so each sail is counted at most once. The vertex and edge totals in these graphs are $`B`$ and $`A`$. In each graph the vertex count minus twice the edge count plus the number of degree-two vertices counts the isolated vertices. Each component contributes one when the second triple arrives. Hence $`B-2A+Q\ge C`$.

Summed over roots, let $`N_i`$ count exterior points of projected degree $`i`$, and $`E_{ij}`$ projected edges of endpoint degrees $`i\le j`$. Counting ordered bowties, rooted loose triangles and sails gives

```math
 4B=N_1+2N_2+3N_3,\qquad 3A=N_2+3N_3,\qquad Q=N_3.
```

For an intersecting pair of triples, mark in a two by two matrix which cross-pairs of their nonshared points lie in a retained triple. In either root orientation the endpoint degrees are one plus the row sums or one plus the column sums, by linearity. Row sums zero and two give column sums one and one, so $`E_{22}\ge E_{13}`$. A zero matrix means an isolated bowtie, so $`2C\ge E_{11}`$.

Consequently $`3N_1-2N_2-3N_3=12(B-2A+Q)\ge6E_{11}`$. Substituting $`iN_i=2E_{ii}+\sum_{j\ne i}E_{\min(i,j),\max(i,j)}`$ for $`i=1,2,3`$ gives $`E_{12}\ge E_{22}-E_{13}+E_{23}+E_{33}`$. Therefore

```math
 2N_2\ge 2E_{13}+2E_{23}+E_{33}=6N_3-3E_{33}\ge3N_3,
```

since the projected edges between degree-three points form forests. Together with $`3N_1\ge2N_2+3N_3`$ this gives $`7N_1\ge2N_2+11N_3`$, or $`N_1+N_2+N_3\ge9B/4`$. Each of the $`m-Z-2Y`$ roots has at most $`n-3`$ exterior points. As $`2B=\sum_i b_i(b_i-1)`$, this proves (11).

### The support weights

Assign weight one to each point of a singleton and two to each point of a diamond block. In a three-edge block assign two to each point of its chosen diamond and one to the fifth point. Write $`w_i`$ for the total assigned at $`i`$ and $`\ell_i`$ for the number of nonsingleton blocks containing it. Then $`b_i+\ell_i\le w_i`$. For each nonsingleton block of $`j`$ triples on support $`S`$ we claim

```math
 \sum_{i\in S}w_i\le n+k+9\le n+4k=:n''. \tag{12}
```

Every other block meeting $`S`$ does so at a single point $`p`$. From a singleton or diamond block take the entire block as a unit. From a three-edge block take its chosen diamond if it contains $`p`$, and otherwise take its third triple. The unit consists of $`w`$ triples on $`w+1`$ exterior points and $`p`$, where $`w`$ is the assigned weight at $`p`$. A diamond can supply a single triple through $`p`$ and any prescribed exterior point with at most one exception.

Form the bipartite incidence graph of these units and all $`n-\lvert S\rvert`$ exterior points. Its number of edges minus its number of vertices equals the total unit weight minus $`n-\lvert S\rvert`$. Removing vertices of degree at most one never decreases this difference. In the remaining graph each nonempty component contains a cycle. Restoring all exterior points of its units gives a connected graph with a cycle, so those units use at most their total weight in exterior points.

Within such a component we can take exactly $`d`$ triples on at most $`d+1`$ exterior points for any $`d`$ from one to its total weight. Before restoring points, choose a unit $`U`$ whose deletion leaves the component connected. An endpoint of a longest path works if it is a unit. Otherwise take the second vertex from one end. The first vertex has another neighbor on the path by maximality and minimum degree two, so the rest of the path stays connected upon deleting $`U`$. A separate component would give two steps from $`U`$ into it, replacing the one-step end and lengthening the path.

For $`d=1`$ take any triple of $`U`$ through its contact with $`S`$. For $`d\ge2`$ choose a neighboring point of $`U`$ in the remaining graph avoiding the possible exception for a diamond. This is possible by minimum degree two. Starting there, grow whole units in the component minus $`U`$ until their weight first reaches at least $`d-w(U)`$, stopping immediately if the target is zero. Connectivity allows this and the overshoot is at most one. Append $`U`$ if the target is hit exactly. On an overshoot, either we already have $`d`$ triples or we can append a single triple of $`U`$ through the chosen point and its contact with $`S`$. Each step adds at most its weight of exterior points beyond the initial point.

If the surviving units had total weight at least $`k-j`$, take whole components and an exact remainder from the last to get $`k-j`$ triples on at most $`k-j+1`$ exterior points. This contradicts freeness together with the block on $`S`$. The remaining incidence graph thus has edges minus vertices at most $`k`$, since each unit has degree at most its weight plus one. The original block contributes at most nine to the assigned weight on $`S`$. This proves (12).

By (11), (12) and $`b_i+\ell_i\le w_i`$,

```math
 \begin{aligned}
 \sum_i(b_i+2\ell_i)^2
 &\le \sum_i b_i^2+4\sum_i\ell_i w_i
 \le n''\left(\frac89(m-Z-2Y)+4(Z+Y)\right),
 \\ \sum_i(b_i+2\ell_i)&=3m+5Z+4Y.
 \end{aligned}
```

Apply $`x^2\ge2qn''x-q^2(n'')^2`$ with $`q=14/45`$ to each summand. The coefficient of $`Z`$ cancels and

```math
 \frac{44}{45}m+\frac{12}{45}Y\le\left(\frac{14}{45}\right)^2nn''.
```

This yields $`m\le\beta nn''\le\beta n^2+kn`$, contrary to the choice of the counterexample.

## Sources and scope of review

W. G. Brown, P. Erdős and V. T. Sós gave the lower bound at $`(r-2)k+2`$ vertices in Section 4 of *Some extremal problems on r-graphs*. Erdős stated the triple-system question in Section III.3 of *On the combinatorial problems which I would most like to see solved*. The general threshold question is Erdős problem 1178.

- <https://www.renyi.hu/~sos/1973_Some_Extremal_Problems_on_r_Graphs.pdf#page=7>
- <https://www.renyi.hu/~p_erdos/1981-16.pdf#page=7>
- <https://www.erdosproblems.com/1178>

Asaf Shapira and Mykhaylo Tyomkyn introduced the bowtie graph. Peter Keevash and Jason Long used it for linear hypergraphs of sufficiently large uniformity depending on the target density. Giovanne Santos and Mykhaylo Tyomkyn used it for dense linear triple systems.

- <https://arxiv.org/pdf/1910.13546v3#page=4>
- <https://arxiv.org/pdf/2007.14824v1#page=2>
- <https://arxiv.org/pdf/2508.09841#page=1>

The linear threshold in Section 1 and the projection at an edge are due to Lior Gishboliner and József Solymosi, Theorem 1.1 and the proof in Section 3. Peiwei Wu and Qian Peng compared different roots of a full projected tree for triples. Their large-$`k`$ parameter $`r`$ is $`k-1`$ in our notation. Section 4 uses the incidence tree to make this comparison for arbitrary uniformity.

- <https://arxiv.org/pdf/2606.25931v1#page=2>
- <https://arxiv.org/pdf/2606.25931v1#page=5>
- <https://doi.org/10.5281/zenodo.25067086>
- <https://github.com/zxcipo753/brown-erdos-sos-seven-four-below-00673/blob/5b0f159bf46f070846a24cf0dec8495d79000a4c/paper/main.tex#L284-L357>

The earlier triple-system paper cited in Section 7 also supplies the traversal by order of first appearance and the projection at a small support. Here the count in Section 3 bounds the average over rooted components in higher uniformity. Sections 5 and 6 use the degree estimate of the remaining linear system to account for the deleted edges.

OpenAI Codex developed the proof and checked the arguments in separate sessions. The mathematical checks covered the two orders of counting groups, the change of root, the centered degree estimate, the random choice at pairs and the finite errors, including the use of the earlier triple lemmas. These were written checks of the arguments. There has been no formal verification or external peer review. We make no claim of optimality.

<details>
<summary>Citation</summary>

If you use these estimates, please credit OpenAI Codex and Cinna Davis and cite the proof and the project at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-1178-densities/COMPONENTS.md> and <https://itsdavis.com/>. Please credit the earlier results above separately.

</details>
