# The exceptional lengths for maximum displacement under rotation and reversal

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. When does reversal change the answer?

Write a permutation of $`[n]=\{1,\ldots,n\}`$ around a circle. Choose a cut and read the word from it, numbering the positions from 1 to $`n`$. Its displacement is the largest absolute difference between a letter and its position. Let $`G(n)`$ be the worst, over permutations, of the least displacement attainable by choosing the cut. For $`H(n)`$ one may also choose the direction of reading.

Equivalently, let $`U`$ be the natural cyclic or dihedral group acting on the positions. The corresponding number is its covering radius in the infinity metric, since reindexing by $`j=g(i)`$ gives

```math
\max_{\pi\in S_n}\min_{g\in U}\max_i |\pi(g(i))-i|
=\max_{\pi\in S_n}\min_{h\in U}\max_j |\pi(j)-h(j)|,
\qquad h=g^{-1}.
```

For positive integers $`k`$ put

```math
b_k=k(k-1),\qquad L_k=k(k+1)=b_{k+1},\qquad
N(k)=\max\{n\ge1:H(n)\ge n-k\}.
```

The set contains 1 and is finite by §2. Call a length exceptional if $`H(n)=G(n)`$.

**Theorem.** For $`k\ge3`$ we have $`b_k\le N(k)\lt L_k`$. In the interval $`b_k\le n\lt L_k`$,

```math
G(n)=n-k,\qquad
H(n)=n-k-\mathbf 1_{\{n>N(k)\}}.
```

The endpoint and the number of exceptional lengths up to a positive integer $`X`$ satisfy

```math
N(k)=k(k-1)+2\sqrt{2}\,k^{1/4}+O(1),
```

```math
\#\{1\le n\le X:H(n)=G(n)\}
=\frac{8\sqrt{2}}5 X^{5/8}+O(\sqrt X).
```

There is an exact algorithm for $`H(n)`$ and a permutation attaining it in $`2^{O(n^{1/4}\log n)}`$ bit operations. The algorithm in §9 works independently of the constants in the error terms. We give no rounding rule for the bounded remainder in $`N(k)`$.

Erdős, Linial and Moran gave the cyclic formula and the covering description used below in §3 of their 1987 paper <https://users.renyi.hu/~p_erdos/1987-04.pdf#page=5>. Wei and Zhang's Theorem V.2 gives the two adjacent possibilities for $`H`$ and equality at $`b_k`$. Their §V.A searches placements of the extreme letters <https://arxiv.org/pdf/1905.08098#page=12>. We include proofs of the preliminary facts to deal with the deletion step and to construct permutations for either outcome of the algorithm.

## 2. Cuts, covers and deletion

Suppose $`n\ge2k`$. Take integer vertices modulo $`n`$ and identify a cut with the edge that it crosses. In increasing order a cut on edge $`x`$ starts the word at vertex $`x+1`$. Write $`[u,v)`$ for the edges starting at $`u,\ldots,v-1`$, using integer lifts. A marker at $`p`$ of weight $`w`$ has right ray $`[p,p+w)`$ and left ray $`[p-w,p)`$. Mark the sites of the letters

```math
A_w=k+1-w,\qquad B_w=n-k+w,\qquad 1\le w\le k.
```

We call A and B the two colours. An A witnesses displacement at least $`n-k`$ exactly in the last $`w`$ positions, and a B in the first $`w`$. The other letters cannot witness it. Thus $`H(n)\ge n-k`$ if and only if the $`2k`$ markers can be placed at distinct sites so that **each** of the two families

```math
C_+=\{\text{A right, B left}\},\qquad
C_-=\{\text{A left, B right}\}
```

covers every edge. The first family alone tests $`G(n)\ge n-k`$. This is Proposition 3.1 of Erdős, Linial and Moran in edge notation. The vacant sites can be filled arbitrarily.

The length in each family is $`L_k`$. Even a single cover is impossible for $`n=L_k`$ since it would tile the circle. In a clockwise tiling by the plus rays a B interval followed by an A interval would put both markers at the same vertex. Such a transition must occur. For $`n>L_k`$ there is insufficient length.

**Deletion.** If $`n>2k`$, delete any letter from $`[k+1,n-k]`$ and close the gap in the ranks. Every reading of the shorter word comes from a reading of the longer one, also at the new join and in either direction. The deleted letter had displacement at most $`n-k-1`$. Each remaining position and value drops by zero or one, so every witness of displacement at least $`n-k`$ retains displacement at least $`(n-1)-k`$. This gives heredity down to $`2k`$ for either threshold. Lemma 3.3.2 of the 1987 paper states a one-step inequality <https://users.renyi.hu/~p_erdos/1987-04.pdf#page=10>. Its pointwise justification (b) for deleting the largest letter fails on $`(n,1,\ldots,n-1)`$, whose displacement drops from $`n-1`$ to zero. The middle-letter argument suffices here.

For $`b_k\le n\lt L_k`$, $`k\ge3`$, the length and tiling tests at weight limit $`k-1`$ give $`G(n)\le n-k`$. At circumference $`L_k-1`$ place all A right rays end to end from vertex 0, starting with weight $`k`$, then all B left rays end to end in clockwise traversal, ending with weight $`k`$ and putting their markers at the right ends. The earlier B endpoints are strictly beyond $`L_k/2`$ and at most $`L_k-k`$, so none coincides with an A marker. The final endpoint is vertex 1, free because the first interval has length $`k`$. All sites are distinct and the circle is covered. Delete down to $`n\ge b_k\ge2k`$. This proves the cyclic formula.

## 3. Constructions for the two possible answers

Here and in §8 use local coordinates along a path from an A endpoint to a B endpoint. Reversing coordinates interchanges the two covers, so we may check the two directions separately on each path.

A block $`(r,s,\delta)`$ with positive integers $`r,s>\delta\ge1`$ places $`A_r`$ at 0 and $`B_s`$ at $`\delta`$. Place a third marker, called the helper, either $`A_{\delta+1}`$ at $`\delta+1`$ or $`B_{\delta+1}`$ at $`-1`$. Choose a helper label that has not been used. Assign the block the interval $`[-r,\delta+s)`$. All three sites are interior. The local minus rays cover the interval, with the helper covering $`[0,\delta)`$. The two principal plus rays cover $`[\delta-s,r)`$. With $`d=r-s`$, the signed gaps at left and right are

```math
\ell=d+\delta,\qquad h=-d+\delta.
```

A negative gap means that the interval extends past the boundary. Placing consecutive blocks end to end therefore works when $`d_i-d_{i+1}\ge\delta_i+\delta_{i+1}`$ and the A and B endpoints can cover the exterior gaps. Each block has length one less than the sum of its weights. For a chain of one colour space consecutive markers at the smaller neighbouring weight. Each gap then gets both covers. A monotone chain has length the sum of its weights less its largest weight, also for a singleton.

For $`k=4`$ join $`A_1`$ to $`B_1`$ by two paths, one the block $`(4,4,1)`$ with helper $`A_2`$, the other $`(3,3,1)`$ with helper $`B_2`$. Their lengths are 9 and 7, and the endpoints supply the two unit gaps on each path. For $`k\ge5`$ take the blocks $`(k,k,1)`$ and $`(k-1,k-1,1)`$ with the same helpers. Join their left ends by the A chain and their right ends by the B chain on weights $`1,3,4,\ldots,k-2`$, increasing from the first block to the second. The endpoints of these chains supply the unit gaps. Each colour uses every weight once, and the length is $`L_k-2-2(k-2)=b_k+2`$.

For $`k=3`$ take the word $`(1,8,4,2,6,3,5,7)`$ starting at vertex 0. The A right rays cover edges 0 through 5 and the left ray of $`B_3`$ adds 6 and 7. The A left rays miss just 0 and 3, supplied respectively by the right rays of $`B_2`$ and $`B_3`$.

Thus $`N(k)\ge b_k`$ for every $`k\ge3`$, and deletion gives equality $`H=G`$ precisely up to $`N(k)`$ within the interval. For $`n\ge8`$ in that interval we have $`n\ge 2(k+1)`$, so the construction at $`k+1`$ deletes down to $`n`$ to give $`H(n)\ge n-k-1`$. Orders 6 and 7 follow by deletion from 8 at $`k=3`$. This proves the exact alternative in §1.

For completeness $`H(1),\ldots,H(5)`$ are $`0,0,0,1,2`$. The dihedral action exhausts the permutations through order 3. At order 4 a word outside the orbit of the identity gives at least 1. For displacement 2 the two weight-two markers would be adjacent or opposite. If adjacent, their common edge lacks one orientation and no unit ray can reach it from a third site. If opposite, the two edges on one semicircle lack the same orientation. Only their common vertex is available to supply either edge by a unit ray, and its two rays have opposite orientations. This rules out 2. Deletion at $`k=2`$ now rules out 3 at order 5. In the circle $`(1,3,5,2,4)`$ no neighbours differ by 1. A permutation with displacement at most 1 consists of fixed points and disjoint adjacent swaps, by removing either the first fixed point or the initial swapped pair inductively. Such a word has neighbours differing by 1, proving the lower bound.

## 4. Excess and clean markers

Consider any successful placement for $`b_k\le n\lt L_k`$. Write $`\Delta=n-b_k`$ and $`D=L_k-n=2k-\Delta`$. Use $`C_\pm(e)`$ for the multiplicities on edge $`e`$. Each cover has excess $`D`$, the sum of its multiplicities less one per edge. Write

```math
J(I)=\sum_{e\in I}(C_+(e)+C_-(e)-2)
```

for the combined excess on a set of edges. Its total is $`2D\le4k`$. For a marker $`c`$ let $`p_c,w_c`$ be its site and weight. With circular distance $`\rho`$, set

```math
T(z)=\sum_{c\text{ of colour A}} (w_c-\rho(z,p_c))_+
     -\sum_{c\text{ of colour B}} (w_c-\rho(z,p_c))_+,
\qquad u_+=\max(u,0).
```

Across an edge the increment of $`T`$ is $`C_--C_+`$. Summing from a minimum to a maximum bounds the oscillation by $`D`$. Call a marker **clean** if no opposite-colour marker has distance from it strictly less than that opposite marker's weight. At a clean A of weight $`a`$ one has $`T\ge a`$, and at a clean B of weight $`b`$ one has $`T\le-b`$.

**Local estimate.** A window of radius $`h`$ at $`x`$ means $`[x-h,x+h)`$. If a marker of weight greater than $`3r`$ is unclean, its window of radius $`2r`$ either has $`J\ge r`$ or contains a marker of weight at most $`3r`$ strictly inside. Here $`r`$ is a positive integer. We use this estimate for $`k\ge576`$, so all local arguments can use lifts along the rays, whose lengths are at most $`k`$.

Indeed, interchange colours and reflect as necessary to put an unclean A at 0 and a B of weight greater than $`y`$ at $`y>0`$. If $`y\ge r`$, plus duplicates $`[0,r)`$. Otherwise suppose all weights strictly inside the window exceed $`3r`$. The minus supplier on edge 0 is a B at $`z\lt0`$ or an A at $`z>0`$. For a B with $`z\le-r`$ or an A with $`0\lt z\lt2r`$, its ray duplicates the A at 0 on $`[-r,0)`$. For a B with $`-r\lt z\lt0`$ or an A with $`z\ge2r`$, it duplicates the B at $`y`$ on $`[y,y+r)`$. This proves the estimate.

**Packing.** For the rest of this section let $`k\ge576`$, $`K=\sqrt k`$ and $`r=\lfloor K\rfloor`$. For each colour separately choose a maximal set of unclean markers of weight at least $`8r`$ at mutual distance at least $`4r`$. The disjoint windows of radius $`2r`$ give at most $`2D/r+6r`$ selected markers by the local estimate, since each weight occurs only twice. Each omitted unclean marker of this size overlaps a selected right ray of its colour for at least $`4r`$ edges of its own right ray. All omitted incidences there count as surplus in a single cover, because at least one selected incidence is present. Thus at most

```math
B=6r+\frac{9D}{4r}
```

markers of each colour with weight at least $`8r`$ are unclean. Since $`k/r\le25K/24`$ and $`K\ge24`$, we have $`B\le(6+75/16)K\lt k-8r+1`$. Consequently the largest clean weights $`a,b`$ of colours A and B are each at least $`k-B`$. All but at most $`16r+2B`$ markers are clean with weight at least $`8r`$.

Take the sites $`p,q`$ of these largest clean A and B markers, respectively. Define

```math
m_A=k-a,\qquad m_B=k-b,\qquad m=m_A+m_B\le 2B.
```

Call the A's of weight greater than $`a`$ and the B's of weight greater than $`b`$ **marked**. There are exactly $`m`$ of them, all unclean and of weight at least $`k-m`$.

Direct both complementary arcs from $`p`$ to $`q`$. Use the local covers in these coordinates. Let $`E(I)`$ count local minus excess on $`I`$ and $`E`$ its sum on both arcs. Reversal interchanges the two covers and reverses the increment of $`T`$. Starting from the global plus excess and replacing it by minus on the forward arc gives

```math
E=D+T(q)-T(p)\le D-a-b=m-\Delta.
```

In particular $`0\le E\le m=O(\sqrt k)`$. For a subinterval of either arc, in its local direction,

```math
J([u,v))=2E([u,v))+T(u)-T(v).
```

We will first sharpen the bound on $`m`$, then bound how many of the $`m`$ marked sites can fail to contribute separate units to $`E`$.

## 5. Separating the two colours

In §§5–7 take $`k`$ sufficiently large. An interval of length $`O(k)`$ contains only $`O(1)`$ sites of weight at least $`k/2`$. Their global plus rays lie in its enlargement by $`k`$ at both ends, with total length at most the enlarged length plus $`D`$. Thus omitting all marked sites within $`2k`$ of an end of either arc costs only $`O(1)`$ sites. On each trimmed arc like-coloured marked sites are at least $`k/2`$ apart. Otherwise their local minus rays would overlap for at least $`k/2-m>E`$ edges on that arc.

**Projection.** At a remaining marked A site $`x`$ every positive B contribution to the unsigned sum of B heights at $`x`$ can be counted on a local minus ray inside $`[x,x+k)`$. For a B of weight $`w`$ at $`z\le x`$ use $`[x,z+w)`$, and for $`z>x`$ use $`[z,x+w)`$. Each length is the corresponding height. Overlaps are counted with their multiplicities. Reflecting and exchanging colours for a marked B site $`y`$ gives

```math
T(x)\ge-m_A-E([x,x+k)),\qquad
T(y)\le m_B+E([y-k,y)).
```

If all opposite contributions come from weights at most $`l\le k`$, the projection uses only length $`l`$ and bounds their sum by $`l`$ plus the minus excess there.

**Mixed intervals.** On a trimmed arc let $`y`$ be the first marked B and $`x`$ the last marked A. If both exist and $`y\lt x`$, call the segment from $`y`$ to $`x`$, including the two sites, mixed. Its edges satisfy

```math
J([y,x))\le m+4E\le5m.
```

Otherwise there is no mixed segment on this arc. In each mixed segment omit sites within $`2k`$ of its ends for the moment. Use the local estimate with $`r'=\lceil\sqrt{m+1}\rceil`$. For each colour the windows of radius $`2r'`$ are disjoint by the spacing. At most $`5m/r'+6r'`$ marked sites of that colour remain. Including the omitted sites, the mixed segments together contain $`O(\sqrt{m+1})`$ marked sites.

Outside the mixed segments the remaining marked sites occur in strings of A's followed by B's on each arc. When there is no mixed segment and both colours occur, choose a separating point between them. Discard sites within $`2k`$ of the separators or mixed boundaries, losing only $`O(1)`$ further sites. The surviving outside sites have disjoint windows of radius $`h=\lfloor k/8\rfloor`$ avoiding even the mixed segments enlarged by $`k`$ at both ends. This follows from the spacing within a string and the distance to the separating points and boundaries.

**Minus excess in a window.** For any marked site of weight at least $`h`$ with its radius $`h`$ window inside an arc, either the window has a unit of local minus excess or it has at least $`h`$ units of local plus excess. To see this put a marked A at 0 and suppose minus has multiplicity one throughout. No B on the left can reach strictly through 0, as it would duplicate edge $`-1`$. Some B on the right at $`y>0`$ has weight greater than $`y`$ by uncleanness. If $`y\lt h`$, the unique minus supplier changes from type A at edge $`-1`$ to type B by edge $`y`$. At the first change an A left ray ends and a B right ray starts at the same vertex, which would put two markers there. Thus $`y\ge h`$ and plus duplicates $`[0,h)`$. Reflection with colour exchange proves the B case and preserves local minus.

For the disjoint outside windows at most $`4k/h=O(1)`$ can have zero minus excess. Consequently they spend at least $`m-O(\sqrt{m+1})`$ minus units in all. Since $`E\le m`$, the mixed segments enlarged by $`k`$ have total minus excess $`O(\sqrt{m+1})`$. Repeating the endpoint projections within these enlargements and using the identity for $`J`$ yields the sharper estimate

```math
J([y,x))\le m+O(\sqrt{m+1})
```

on **each** of at most two mixed segments.

## 6. First count, bounding the number of marked sites

We prove

```math
m\le 2\sqrt k+O(k^{1/4}).
```

We need two ways to account for combined excess.

**A nearby pair.** Suppose an A and a B of weights at least $`4R`$ have distance less than $`R`$, for a positive integer $`R`$. On the window $`I`$ of radius $`3R`$ about either one, each supplies exactly one incidence per edge, counting both covers together. Hence $`J(I)`$ is exactly the number of incidences of all other markers there. On an intervening edge both principal markers supply the same orientation. Choose a third marker supplying the missing orientation. If $`J(I)\lt R`$, this helper has distance less than $`2R`$ from the window centre, since reaching that edge from farther away would use at least $`R`$ incidences in the window. Its weight $`w`$ must also be less than $`R`$, since at least the first $`R`$ edges of a ray of that length would be inside. Both rays then lie in $`I`$, giving $`J(I)\ge2w`$. Disjoint such windows have distinct helpers.

**Excess away from marked sites.** Set $`R=\lceil100\sqrt k\rceil`$, so $`m\le R`$ and $`3R\lt\lfloor k/8\rfloor`$ for large $`k`$. We show that at least $`2k-O(\sqrt k)`$ units of $`J`$ lie outside the union of the radius $`3R`$ windows about all marked sites.

Consider the $`2k`$ gaps between consecutive markers in cyclic order. Ignore gaps incident to markers that are unclean or have weight less than $`8r`$, where $`r=\lfloor\sqrt k\rfloor`$. This removes $`O(\sqrt k)`$ gaps by §4. Consecutive clean markers must have the same colour. An A followed by a B would need a minus ray from a B strictly before the A or an A strictly beyond the B, crossing an opposite clean marker. The other order exchanges the covers.

Let two consecutive clean A's have weights $`u,v`$ in that order, with gap length $`g`$. If $`g>u`$, the last edge before the second needs plus. A B from the right would cross that clean A. So an earlier A duplicates the entire right ray of the first A within the gap. Reflect for $`g>v`$ and interchange colours for two B's. Charge each failing gap once. The gaps are disjoint, so at most $`2D/(8r)`$ further gaps fail $`g\le\min(u,v)`$.

In every remaining gap at least one weight exceeds $`g`$, since the weights of a colour are distinct. If $`u>g`$, the first marker duplicates the right ray of the second on the edge immediately after the second. Otherwise $`v>g`$ and the left rays duplicate the edge immediately before the first. Choose this one unit of excess per gap. Rightward charges occur at distinct endpoints, as do leftward ones. Opposite charges on one edge would have adjacent clean endpoints. These have the same colour, so the two charges are in different covers. Thus we have counted $`2k-O(\sqrt k)`$ distinct units.

A charge in the union in question has an endpoint within $`3R+1`$ of a marked site. The first $`8r`$ edges of its global plus ray lie in the union of the windows of radius $`4R+2`$. Their union has length $`O(mR)=O(k)`$ and at most that length plus $`D`$ global plus incidences. Hence there are $`O(\sqrt k)`$ such endpoints, each responsible for at most two charges. This proves the asserted count outside the union.

**Counting the remaining incidences.** The surviving outside sites of §5 have disjoint radius $`3R`$ windows. There are $`m-O(\sqrt{m+1})`$ such sites. For a marked A at $`x`$ in this collection, consider the case where its window has $`J\lt R`$ and no B of weight at least $`4R`$ has distance less than $`R`$. A B contributing to the height at $`x`$ from distance at least $`R`$ would duplicate at least $`R`$ intervening edges with the A in one cover. Thus every contributing B has weight less than $`4R`$. The shorter projection of §5 gives

```math
T(x)\ge k-m-4R-E.
```

On either arc take the last such $`x`$, if any. Since $`T(p)\le T(q)+D\le k+m`$, the prefix up to $`x`$ satisfies

```math
J([p,x))=2E([p,x))+T(p)-T(x)\le 5m+4R.
```

Apply the local estimate of §4 with parameter $`\lceil\sqrt R\rceil`$ to the A sites of this kind in the prefix, except for $`O(1)`$ near its ends. Their windows are disjoint, so the number is $`O(\sqrt R)`$ by the excess bound and the number of small weights. For B use the suffix from the first such site, reversing direction and exchanging colours.

After these exclusions $`s=m-O(k^{1/4})`$ disjoint windows remain. Let $`u`$ of them have $`J\lt R`$. Each has a nearby pair as above and costs at least twice its helper's weight. The $`i`$th smallest helper weight is at least $`\lceil i/2\rceil`$. The total excess is at most $`4k`$, of which at least $`2k-O(\sqrt k)`$ lies outside all the marked windows. Hence

```math
2k+O(\sqrt k)\ \ge\ u^2/2+(s-u)R\ \ge\ s^2/2,
```

since $`R\ge s`$. This gives $`s\le2\sqrt k+O(1)`$ and proves the first count.

## 7. Second count, bounding the gain in length

Return to the mixed segments of §5. Retain **all** marked sites in each apart from those within $`2k`$ of its ends, a loss of $`O(1)`$ over both segments. Put $`R_0=\lfloor k/32\rfloor`$. Pair opposite retained sites on the same segment if their distance is less than $`R_0`$. By the like-colour spacing $`k/2`$, these are disjoint pairs. Each other retained site is at least $`k/2-R_0`$ from both members of a pair by comparison with the member of its own colour. Unpaired sites have mutual distance at least $`R_0`$.

Take a window of radius $`3R_0`$ about the A of each pair and one of radius $`\lfloor R_0/3\rfloor`$ about each unpaired site. They are disjoint and contained in their mixed segments. The cost $`J`$ of an entire segment is $`O(m+1)=o(k)`$, so each window has at least one minus unit by §5. If there are $`v`$ pairs in total, adding the outside minus units of §5 gives

```math
E\ge m-v-O(1).
```

Indeed the only sites omitted in this combined count are the boundedly many boundary and separator omissions and the bounded number of outside windows that failed to spend a minus unit. The mixed sites omitted from the first count have been restored.

Each pair window has $`J\lt R_0`$ for large $`k`$. The nearby-pair argument of §6 therefore counts a distinct helper there. Applying the helper weight bound to all pairs together, and using the two segment bounds from §5, gives

```math
v^2/2\le 2m+O(\sqrt{m+1}).
```

This estimate and the minus estimate use the same windows separately. No minus unit has been added to the cost of a helper. Taking square roots yields $`v\le 2\sqrt m+O(1)`$, also for bounded $`m`$. Thus

```math
\Delta\le m-E\le 2\sqrt m+O(1)
\le 2\sqrt{2}\,k^{1/4}+O(1)
```

by §6. Applying this at $`n=N(k)`$ gives the upper bound.

## 8. A matching construction and the exceptional count

Choose an integer $`t\ge2`$ and set

```math
W=\frac{t(t+1)}2-1,\qquad M=W+2t,\qquad k\ge M^2.
```

We build a circle of length $`b_k+2t-2`$ from two paths sharing just the endpoints $`A_{k-M}`$ and $`B_{k-M}`$. Read each locally from A to B. Use the blocks and chains of §3. The first path has blocks on both sides of its middle section. The second uses chains on both sides.

**The two middle sections.** Each has $`t`$ blocks indexed by $`1\le i\le t`$. On the first path use

```math
\delta_i=i,\qquad \alpha_i=\frac{i(i+1)}2-1,\qquad
r_i=k-\alpha_i,\qquad s_i=k-(W-\alpha_i)
```

with helpers $`A_{i+1}`$. On the second subtract 1 from both $`r_i,s_i`$ and use helpers $`B_{i+1}`$. The offsets $`\alpha_i`$ run from 0 to $`W`$ with successive differences $`i+1\ge2`$. They and their translates by 1 are disjoint, as are the reflected offsets $`W-\alpha_i`$ and their translates. Thus in each colour the middle sections use $`2t`$ different principal weights among the largest $`M`$. On either path $`d_i=W-2\alpha_i`$ drops by $`2i+2\ge \delta_i+\delta_{i+1}`$. The two outer gaps of the section are $`W+1`$ and $`W+t`$.

**The first path.** List the $`W`$ unused top A weights as $`u_1>\cdots>u_W`$. Before the middle section put $`W`$ blocks in this order with

```math
r_j=u_j,\qquad \delta_j=t+j,\qquad
s_j=M+1+\delta_j+2\sum_{l\lt j}\delta_l
\quad(1\le j\le W),
```

and helpers $`A_{\delta_j+1}`$. After the middle section use the reflected construction in reverse order, exchanging colours and taking the unused top B weights in place of the A list. In particular each side uses the same list of intermediate weights $`s_j`$ in opposite colours.

Write $`S=\sum_{j=1}^W(t+j)`$. The identity

```math
M^2-(2M+2S+W+t)=2W(t-2)+4t^2-5t\ge0
```

implies $`M\lt s_1\lt\cdots\lt s_W=M+1+2S-(W+t)\lt k-M`$. Since $`u_W\ge k-M+1`$,

```math
u_W-s_W-\delta_W\ge k-2M-2S\ge W+t.
```

Thus the plus intervals reach across both joins with the middle section. Within either side the required drops of $`d`$ follow from $`s_{j+1}-s_j=\delta_j+\delta_{j+1}`$ and the decreasing top weights, with reversal and sign change on the reflected side. The first outer gap is $`u_1-M-1\le k-M`$ and the last has the same bound using the B list. Every principal weight exceeds its own $`\delta`$.

**The second path.** In each colour the helpers have used exactly $`2,\ldots,W+t+1`$. The top $`M`$ weights and the intermediate $`s_j`$ are already used. From each shared endpoint towards the middle place the remaining weights of its colour, except 1, in a decreasing chain including that endpoint. The largest weight is $`k-M`$ and the smallest is $`W+t+2=M-t+2\le M`$, so both middle gaps are covered.

There are $`2t+2W`$ blocks. Count each shared endpoint once, in its chain. The two as yet unused unit markers can occupy any two vacant sites. The circumference before placing them is

```math
L_k-(2t+2W)-2(k-M)-2=b_k+2t-2.
```

This exceeds $`2k`$ since $`k\ge36`$, so the sites exist. All block interiors, chain sites and shared endpoints are distinct except for the specified identifications. Both covers hold on every edge.

For $`k\ge36`$ the greatest permitted $`t`$ is

```math
\left\lfloor\frac{\sqrt{33+8\sqrt k}-5}{2}\right\rfloor
=\sqrt{2}\, k^{1/4}+O(1).
```

This proves the lower bound for $`N(k)`$. The floor chooses a construction parameter only.

Finally the interval $`[b_k,L_k)`$ contributes $`N(k)-b_k+1`$ exceptional integers, including both endpoints of the equality range. The largest index of a complete interval through $`X`$ is $`K=\lfloor(\sqrt{4X+5}-1)/2\rfloor`$ for large $`X`$, since $`L_K-1\le X`$. The incomplete interval contributes $`O(X^{1/8})`$. Summing by integral comparison gives

```math
2\sqrt{2}\sum_{k=3}^K k^{1/4}+O(K)+O(X^{1/8})
=\frac{8\sqrt{2}}5 X^{5/8}+O(\sqrt X),
```

using $`K=\sqrt X+O(1)`$. The bounded initial range is absorbed in the error.

## 9. An exact algorithm using monotone paths

For $`n\ge6`$ choose $`k=\lfloor(1+\sqrt{1+4n})/2\rfloor`$, so $`b_k\le n\lt L_k`$. We test for both covers at threshold $`n-k`$. The test has no asymptotic cutoff.

**Lists of endpoints.** Enumerate nonempty cyclically ordered lists of at most

```math
P=\min(2k,\lceil128\sqrt k\rceil)
```

paths. Specify either one marker and its site, giving a singleton of length zero, or two distinct markers of one colour and their sites, giving the clockwise arc from the first site to the second. Reject repeated sites or markers. Require disjoint arcs encountered in the given order, with positive gaps between them, the arcs and gaps making exactly one circuit. For a lone singleton its gap is the whole circle.

1. Check that the specified markers alone cover every edge of every gap in both orientations.
2. Allocate all remaining markers, once each, to nonsingleton paths of their colour, with weights strictly between the endpoint weights. Read each path from the heavier end, reversing its arc direction if needed. The weights including endpoints must satisfy

```math
w_0>w_1>\cdots>w_h,\qquad
w_{i-1}\le 2w_i\quad(1\le i\le h),\qquad
\sum_{i=1}^h w_i=\text{length of the specified arc}.
```

Accept if some list and allocation pass. Place successive markers at distances $`w_i`$ in the decreasing direction. Positivity and the exact sum place the endpoints correctly and the interior sites distinctly. Each gap within a path gets both covers from its two neighbours. The first test supplies the rest. Thus acceptance constructs a permutation attaining $`n-k`$.

**Why a successful placement passes.** For $`k\le4096`$ one may list all $`2k`$ singletons. For larger $`k`$ use §4, with $`r=\lfloor\sqrt k\rfloor`$, $`B=6r+9D/(4r)`$, and the local arcs from $`p`$ to $`q`$. Cut the cyclic marker order at gaps as follows, considering only gaps still uncut at each step.

1. Cut every gap incident to $`p,q`$, to an unclean marker or to one of weight below $`8r`$. This costs at most $`32r+4B+4`$ cuts. All remaining neighbours have the same colour by the consecutive-marker argument of §6.
2. Cut a gap of length $`g`$ between weights $`u,v`$ if $`g>\min(u,v)`$. The disjoint charges inside these gaps from §6 cost at least $`8r`$ apiece. There are at most $`2D/(8r)`$ such cuts.
3. Cut if $`\max(u,v)>g+\min(u,v)`$. The larger marker's ray towards the smaller contains the entire ray of the smaller pointing in the same direction. Charge that smaller ray. Each ray can be charged only once, by its neighbour behind it. At multiplicity $`c\ge2`$ in a cover at most $`c\le2(c-1)`$ incidences can be charged. This gives at most $`4D/(8r)`$ cuts.
4. In local order on an arc, write $`u,v`$ for the left and right weights. For A's cut when $`g\lt v`$, duplicating the edge just before the left marker in local minus. For B's cut when $`g\lt u`$, duplicating the edge just after the right marker in local minus. These edges are on the same arc as their gaps by step 1. Each type charges distinct edges. Opposite types on one edge would require adjacent clean markers of opposite colours, impossible. This costs at most $`E`$ cuts.

Only the elementary gap arguments of §6 are used here. They apply for the entire range in question. There is at least one cut, and the number of cuts is at most

```math
32r+6B+4+\frac{3D}{4r}
=68r+\frac{57D}{4r}+4\lt128\sqrt k
```

by $`E\le 2B`$, $`D\le2k`$ and $`k/r\le25\sqrt k/24`$. The resulting paths, including singletons, are as numerous as the cuts.

Every surviving A gap has $`g=v\le u`$ and every surviving B gap has $`g=u\le v`$. Weights of one colour are distinct, so the paths are strictly monotone with each gap equal to the smaller weight. Step 3 forces the ratio bound. Moreover, if an interior ray passes its next neighbour, its remaining reach is at most that neighbour's weight by step 3. Its continuation is contained in the neighbour's ray of the same orientation. Iterating towards the end shows that all incidences needed outside the path can be supplied by its endpoints. This proves the first test and establishes necessity.

**Allocation and bit cost.** Process unused markers in decreasing weight order, breaking ties by colour. For each nonsingleton keep the last weight and the sum appended after its heavier endpoint, initially that endpoint's weight and zero respectively. Maintain the set of reachable tuples of these pairs. Append the next marker on any eligible path, enforcing colour, strict weight range, decrease and the ratio bound. Add its weight to that path's sum and discard sums above the prescribed length. Finally append each lighter endpoint under the decrease and ratio conditions and require exact sums. The empty tuple succeeds for a list of singletons exactly when no marker remains.

By induction on the number processed, the tuples represent precisely the partial allocations satisfying these constraints. The layer determines the unprocessed markers, and the tuple contains every quantity used in a next step. Ties cannot occur within a path. Retain a predecessor for each reachable tuple to recover an allocation.

There are at most $`(2kn)^{O(P)}`$ lists and $`(k(n+1))^P`$ tuples per layer. List checks and individual transitions take polynomial time in $`n`$. Storing all layers and even comparing tuples by pairwise scans preserves the bound $`k^{O(\sqrt k)}=2^{O(n^{1/4}\log n)}`$ in bit operations. On rejection use §3 to return $`n-k-1`$ and a witnessing permutation. For the five smaller inputs §3 suffices, or one can enumerate their permutations. Binary search in $`[b_k,L_k)`$ also gives $`N(k)`$ exactly for $`k\ge3`$ by deletion.
