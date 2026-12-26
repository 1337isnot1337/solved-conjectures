# The largest family of congruent or similar triangles in even dimensions

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. Two maxima

Erdős and Purdy asked how many pairwise congruent or pairwise similar triangles one can make from $`n`$ points in Euclidean space. See §4, p. 251 of <https://users.renyi.hu/~p_erdos/1971-20.pdf#page=6> and the separate definitions in <https://users.renyi.hu/~p_erdos/1975-40.pdf#page=2>. We count unordered noncollinear triples of distinct points once each. Triangles may share vertices.

Let $`C_d(n)`$ maximize the number with one multiset of side lengths and $`S_d(n)`$ the number with one such multiset up to multiplication by a positive scalar. Both the $`n`$-point set in $`\mathbb R^d`$ and the target are free to depend on $`n`$. In the second problem the scale may vary from triple to triple. We can use squared lengths throughout.

For $`r\ge3`$ and nonnegative integers $`m_i`$ summing to $`n`$, put

```math
\begin{aligned}
 e_3(\mathbf m)&=\sum_{i\lt j\lt k}m_i m_j m_k,\qquad x_+=\max(x,0),
 \\ \epsilon(x)&=\mathbf1_{4\nmid x},\qquad Q(x)=x-\epsilon(x),
 \\ E(x)&=4\lfloor x/12\rfloor+((x\bmod12)-8)_+,
 \\ R(\mathbf m)&=e_3(\mathbf m)+\sum_i Q(m_i)(n-m_i),
 \\ A(\mathbf m)&=R(\mathbf m)+\sum_i E(m_i).
\end{aligned}
```

Write $`n=2rb+2c+e`$ with $`0\le c<r`$ and $`e\in\{0,1\}`$. Let $`\mathbf b`$ have $`r-c-e`$ entries $`2b`$, $`e`$ entries $`2b+1`$ and $`c`$ entries $`2b+2`$.

**Theorem.** Fix $`d=2r\ge6`$. For all sufficiently large $`n`$ depending only on $`d`$,

```math
 C_{2r}(n)=\max_{\mathbf m}R(\mathbf m)=R(\mathbf b).
```

Only equilateral triangles attain this maximum. The equilateral similarity maximum is $`\max_{\mathbf m} A(\mathbf m)=A(\mathbf b)`$. It equals $`S_{2r}(n)`$, with only the equilateral shape optimal, except in the following cases.

In dimension six write $`n=12k+\sigma j`$ with $`0\le j\le6`$, $`\sigma=\pm1`$, and put $`m=4k`$. Either choice at a midpoint gives the same conclusion. The exceptions are precisely $`j\in\{1,2,3\}`$ with $`k`$ composite. For $`p`$ the least prime factor of $`k`$,

```math
 S_6(n)=m^3+(6+\sigma j)m^2+4\sigma j m
       +\mathbf1_{j=3}(4-2\sigma)-16p>A(\mathbf b).
```

In these cases the optimal squared sides, up to scale, are $`2,1+t,1+t`$ where

```math
 \alpha=\frac{2\pi a}{4p},\qquad
 t=\frac{1+\cos\alpha}{1-\cos\alpha},\qquad
 1\le a<\frac{2p}{\pi}\arccos(-1/3),\quad a\in\mathbb Z,\quad a\ne p.
```

There is exactly one maximizing point set up to Euclidean similarity for each such shape. The number of shapes and the number of point sets up to similarity are both

```math
 \left\lfloor\frac{2p}{\pi}\arccos(-1/3)\right\rfloor-1.
```

All extremizers lie on $`r`$ circles with a common center in mutually perpendicular planes. Sections 5–6 describe the equilateral equality cases and §§9–10 give the exceptional constructions and their uniqueness. In particular $`S_{2r}(n)>C_{2r}(n)`$ throughout this range since $`\sum_i E(b_i)>0`$ for large $`n`$. The general question remains open. We leave odd dimensions and even dimensions below six aside.

Clemen, Dumitrescu and Liu already proved both equilateral formulas. See Theorem 3 for arbitrary sizes and Proposition 25 for unit size in *The number of regular simplices in higher dimensions*, <https://doi.org/10.1112/blms.70452>, <https://arxiv.org/pdf/2507.19841#page=2>, <https://arxiv.org/pdf/2507.19841#page=16> and <https://arxiv.org/pdf/2507.19841#page=17>. A dilation handles any one prescribed equilateral size.

The leading term and the partition in §2 also follow by adapting the expanded-clique method of Clemen, Dumitrescu and Liu, restated by Clemen and Liu in Lemma 7 of <https://arxiv.org/pdf/2609.26801#page=4>. The adaptation fixes the matching of sides on finite products. For congruence alone in six dimensions the leading coefficient $`1/27`$ follows already from the equal-area bound recorded on 11 December 2026 at <https://github.com/1337isnot1337/solved-conjectures/issues/1373#issuecomment-7634023395> and the construction below. See the equal-area proof at <https://github.com/1337isnot1337/solved-conjectures/blob/548cdbe7c3f343e685dee717c4c190f258c4c7fb/research/erdos-purdy-simplex-volumes/triangles.md> and the parallel Lean work of MendozaLab at <https://github.com/MendozaLab/erdos-purdy-simplex-counts/tree/d2f5459ea32101c49261dd07381a2eb559f5ecbc>.

Erdős credits H. Lenz with the orthogonal-circle construction for repeated distances in <https://users.renyi.hu/~p_erdos/1960-08.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1960-08.pdf#page=2>. Erdős and Purdy credit A. Oppenheim with applying the construction to simplices of equal volume in <https://users.renyi.hu/~p_erdos/1971-20.pdf#page=3>. For the $`m^3`$ congruent equilateral triangles in six dimensions see <https://users.renyi.hu/~p_erdos/1975-25.pdf#page=6>, <https://users.renyi.hu/~p_erdos/1975-40.pdf#page=11> and <https://users.renyi.hu/~p_erdos/1975-40.pdf#page=12>. We give a direct proof to compare arbitrary shapes with the equilateral benchmarks. In even dimensions at least eight the shape follows already from a large complete product. In six dimensions three orthogonal circles give just one transversal shape, whatever their radii. The decision then depends on chords and on the triangles inside each circle.

## 2. Almost all triples that count use three different parts

We prove the geometric statements for either problem and also for either problem restricted to equilateral triangles. Call a triple qualifying if it realizes the chosen target. Along any sequence of extremizers with $`n\to\infty`$ put

```math
 s=n/r,\qquad B=\binom r3/r^3,\qquad D=3B=\binom{r-1}2/r^2.
```

Take $`r`$ perpendicular coordinate planes with unit circles centered at zero. Use sizes differing by at most one, placing as many disjoint squares as possible on each circle. All triples using three circles are equilateral of side $`\sqrt2`$. Each square supplies four more pairs which give that side with any point of any other circle. This Lenz construction gives at least

```math
 Bn^3+r(r-1)s^2-O_r(n). \tag{1}
```

Indeed for $`m_i=s+z_i`$ with $`\sum z_i=0`$ we have

```math
 e_3(\mathbf m)=Bn^3-(r-2)s\sum_i z_i^2/2+e_3(\mathbf z).
```

Also $`e_3(\mathbf m)\le Bn^3`$, with equality for real sizes only at equality of all sizes. Averaging any two entries increases their product times the sum of the others and leaves the remaining contribution unchanged. A positive maximum needs at least three positive entries.

### A partition by affine spans

We use the lifted partition from our work on counting all isosceles triangles. Here the equations for a single shape will fix **all three** cross-distances on suitable products.

Lift a site $`x`$ to $`(x,|x|^2)`$. For $`0<\eta<1`$ partition a set of $`N`$ sites into cells of size at least $`\eta^{2d+3}N`$, apart from at most $`(d+2)\eta N`$ discarded sites. Every affine hyperplane contains all lifts of a cell or at most an $`\eta`$ fraction of them.

To see this, at a node with $`M`$ sites start with the whole node as remainder. Discard a remainder smaller than $`\eta M`$. Otherwise, if a hyperplane contains more than an $`\eta`$ fraction but not all of the remainder, remove its intersection to a child node and continue. Keep the remainder as a cell if there is no such cut. Recurse on each child. Each child has more than $`\eta^2M`$ sites and strictly smaller affine dimension in the lift. There are at most $`d+1`$ descents and discards cost at most $`\eta N`$ at each depth. This proves the bounds.

On independent uniform samples from $`q\le3`$ cells, an equation separately affine in the lifted variables either holds identically or holds with probability at most $`q\eta`$. For a failure tuple, freeze the last variable at its value there. By induction the restricted equation holds with probability at most $`(q-1)\eta`$, starting with a false constant at $`q=0`$. Otherwise the last sample must belong to a hyperplane missing the frozen value, or the equation is impossible.

There are at most six matchings of the sides. Each matching requires squared distances to have given values or given ratios, which after clearing ratios are separately affine equations by $`|x-y|^2=|x|^2+|y|^2-2x\cdot y`$. If no matching holds identically, one failed identity per matching bounds the qualifying fraction by $`18\eta`$. This works also with a single prescribed point in place of one of the three cells.

For an identity matching, fixing two arguments fixes the opposite side and hence the scale. Varying the remaining argument cannot change either incident length. Varying one at a time shows that each pairwise distance is constant on its product. A zero would force all three distances to vanish, impossible for cells with several sites. Thus the product qualifies everywhere, and a repeated cell cannot occur.

### The graph and its partition

Join every pair across cells whose mutual distance is constant. Give discarded sites no edges. Each incident cell lies on a sphere about a site of its neighbor and hence, with at least three sites, spans at least a plane. The direction spaces $`\mathop{\mathrm{span}}(P-P)`$ of adjacent cells are perpendicular, by taking the mixed difference of the four squared distances across two sites in each. A clique of size $`r+1`$ would require at least $`2r+2`$ dimensions. By the preceding product bound, summing with the actual cell sizes, at most $`O_d(\eta n^3)`$ qualifying triples fail to be graph triangles. Repeated cells are included in this estimate. Take $`\eta=n^{-1/(4d+6)}`$, so every cell has at least $`\sqrt n`$ sites. By (1) the graph has at least $`Bn^3-O_d(\eta n^3)`$ triangles.

Here are the graph estimates we need. A graph on $`v`$ vertices with clique number at most $`q`$ has at most $`(1-1/q)v^2/2`$ edges. Give the vertices uniform weights of total one. For two nonadjacent positive vertices move both weights to the one with greater or equal total neighbor weight. This does not decrease the sum of weight products over edges. The final support is a clique, where the sum is at most $`(1-1/q)/2`$ by the sum of squares inequality.

Put $`\gamma=1-1/r`$ and $`H=(r-2)/(2(r-1))`$. A minimum degree is at most $`\gamma v`$. The neighborhood of a vertex of degree $`t`$ has clique number at most $`r-1`$, so deleting it removes at most $`Ht^2`$ triangles. As $`H\gamma^2=D`$, successive minimum-degree deletions bound the total by $`\sum_{v=1}^n Dv^2=Bn^3+O_r(n^2)`$.

First delete while minimum degree is below $`(\gamma-\delta)v`$, with $`\delta=\sqrt\eta`$. Each such step saves at least $`H\gamma\delta v^2`$ against the sum. Completing the bound by ordinary deletions shows that while $`v\ge n/2`$ there are at most $`O_r(\sqrt\eta\,n)=o(n)`$ such steps. The first procedure therefore stops with $`n-o(n)`$ vertices.

Choose an $`r`$-clique greedily in this remainder, since $`(r-1)(1/r+\delta)<1`$. Each vertex misses at least one clique member, counting itself as a miss. There are at most $`(1+r\delta)v`$ misses altogether. All but $`o(n)`$ vertices miss just one. Those missing only the same member form an independent set, since an edge would extend the other $`r-1`$ clique members. Each class has size at most $`(1/r+\delta)v`$, so each has size $`s+o(n)`$. Assign all remaining sites arbitrarily to obtain parts $`P_1,\ldots,P_r`$.

Call a triple transversal if it uses three distinct parts. All but $`o(n^3)`$ qualifying triples are transversal. Conversely there are at most $`Bn^3`$ transversals, so (1) shows that all but $`o(n^3)`$ transversals qualify.

## 3. Every site lies in one of the planes

Repartition each $`P_i`$ by the lift, now with a **fixed** small $`\eta`$ satisfying $`18\eta<1`$ and $`(d+2)\eta<1`$. Call the retained cells cores of label $`i`$. Each has size at least a fixed positive fraction of $`n`$. A product of cores of three different labels has qualifying fraction $`1-o(1)`$ by §2, so it qualifies everywhere. Each pair of cores of different labels therefore has constant cross-distance.

Take one core per label. Their direction spaces are mutually perpendicular, each of dimension at least two. Since $`d=2r`$ they are planes $`U_i`$ whose direct sum is the whole space. Changing a single core leaves its plane unchanged, since the other planes determine its orthogonal complement.

For any core of label $`i`$, every core point of a different label projects onto $`U_i`$ at the same point. Indeed the projected point is equidistant from the projections of the given core, which span the plane, so subtraction of squared distances gives uniqueness. This common projection is independent of the chosen core of label $`i`$, by using the same exterior point. Translate by the negative sum of the common projections. Every core of label $`i`$ now lies in $`U_i`$, and has constant norm by its constant distance to an exterior core point. The norm is positive because the core has many distinct points.

For any triple of cores of distinct labels the dot product at a vertex $`x`$ is $`(y-x)\cdot(z-x)=|x|^2>0`$. Thus the target is acute. We next show that no single site can fall outside the planes, even among the discards.

Let $`T(x)`$ count qualifying triples through $`x`$. Delete a site of minimum $`T`$ and replace it by a fresh point of a core circle. Its distances to all cores of other labels are unchanged from those of a member of the chosen core. Every pair of surviving core points in two different other labels therefore works. At most $`n`$ predicted pairs used the deleted site. The discard bound and extremality give

```math
 \min_x T(x)\ge \binom{r-1}2s^2-O_d(\eta n^2)-o(n^2).
```

The left side is independent of the partition. Taking the lower limit after division by $`n^2`$ and then letting $`\eta`$ decrease gives $`T(x)\ge Dn^2-o(n^2)`$ uniformly. This argument keeps the target fixed.

Use a fixed partition as above with $`(d+20)\eta<1/(2r^2)`$. For a given $`x`$ consider core pairs on whose product with $`x`$ a matching holds identically. Call their labels visible from $`x`$. The two labels must differ, since two cores with the same direction plane cannot have constant cross-distance. Pairs outside these products account for at most $`(d+20)\eta n^2`$ qualifying triples through $`x`$. Indeed discards cost at most $`(d+2)\eta n^2`$ and the other products cost at most $`18\eta n^2`$ by §2. With at most $`r-2`$ visible labels the products supply at most $`\binom{r-2}2s^2+o(n^2)`$, contradicting the degree bound.

Equidistance to a visible core forces zero projection onto its plane. Hence $`x`$ belongs to one of the $`U_i`$. It cannot be zero, since zero forms a right triangle with a pair in a visible product. The sets $`Y_i`$ of sites in $`U_i`$ thus partition the sites. For all but $`o(n)`$ sites of $`P_i`$ only $`o(n^2)`$ pairs from distinct other parts fail to qualify, by averaging the transversal failures in §2. Each pair of other labels supplies $`s^2+o(n^2)`$ pairs, more than the exceptional bound above. All other labels are therefore visible for these sites, which puts them in $`Y_i`$. It follows that $`|Y_i\mathbin{\triangle}P_i|=o(n)`$ and $`|Y_i|=s+o(n)`$.

There are boundedly many radii in each $`Y_i`$. For any site take a visible core pair. Both labels differ from its own. The fixed cross-distance of these cores gives at most six choices for the distance from the site to a specified member of the first core, using the target ratios. Subtracting the squared norm of that member from the squared distance gives the squared radius of the site. The number of core pairs is bounded in terms of $`d,\eta`$. No separation of the target ratios was used.

## 4. From planes to circles

Call squared radii weights. Pass to a subsequence on which the number of weights per plane is fixed and their population fractions converge, indexing weights in increasing order within each plane. A weight is large if its limiting fraction is positive. Its value may still vary with $`n`$. Every plane has a large weight, and the other weights together have $`o(n)`$ sites. For all large $`n`$ every choice of large weights in three different planes qualifies. Otherwise its entire product of order $`n^3`$ fails, contrary to §2 and the $`o(n)`$ transfers.

For weights $`a,b,c`$ a transversal triangle has squared sides $`a+b,b+c,c+a`$. Half the sum of two squared sides less half the third recovers the weight at their common vertex. The target thus specifies the unordered triple of weights, up to common scale for similarity.

If $`r\ge4`$, choose four large weights in different planes and sort them as $`a\le b\le c\le f`$. All their sorted subtriples are proportional. Comparing $`(a,b,c)`$ with $`(a,b,f)`$ yields $`c=f`$, and comparing the two triples ending in $`c,f`$ gives $`a=b`$. Now $`(a,a,c)`$ and $`(a,c,c)`$ imply $`a=c`$. Thus every large weight agrees and the target is equilateral.

We need two estimates in the planes. Call triples meeting exactly two planes mixed and triples in a single plane internal.

* Through a fixed site there are $`O_d(n)`$ qualifying mixed triples. For a repeated plane, fix the exterior site and one interior site. For each possible radius of the second interior site, its required distance to the first takes boundedly many values by the target ratios and the known exterior distance. Its circle centered at zero meets each circle about the nonzero first site in at most two points. There are boundedly many radii. This gives the estimate whether the prescribed site is interior or exterior, by choosing the other of the two fixed sites in at most $`n`$ ways.
* There are only $`O_d(n)`$ qualifying internal triples altogether. In complex coordinates on a plane they satisfy $`z=\lambda x+(1-\lambda)y`$ for one of at most twelve values of $`\lambda\notin\{0,1\}`$, from vertex orders and reflections of the target. Given $`x\ne0`$ and the radii of $`y,z`$, the two circle equations on $`y`$ have different centers, giving at most two solutions.

For $`r=3`$ suppose the target is scalene, so its three weights are distinct. A mixed triple on large weights cannot have equal weights in the repeated plane, as this gives equal exterior distances. If two different large weights occur in that plane, freeze the proposed exterior large weight and one large weight of the unused plane. Both weights in the repeated plane must complete this **same pair**. Congruence makes the completion unique by the sum. For similarity two different completions require two equal ratios of larger to smaller among pairs of the target weights. With three distinct positive weights only the two adjacent ratios can agree. The weights are then proportional to $`(1,t,t^2)`$ for $`t>1`$. The frozen pair is $`ta,t^2a`$ and its two completions are $`a,t^3a`$ for some $`a>0`$.

The largest ratio of squared sides of this target is $`(t^2+t)/(1+t)=t`$. For the proposed mixed triple the two exterior squared distances have ratio

```math
 \frac{t^3+t}{1+t}>t\qquad\text{or}\qquad
 \frac{t^3+t^2}{1+t^2}>t.
```

Thus no mixed triple on large weights qualifies. All remaining mixed triples together cost $`o(n^2)`$ by the first estimate. Even with every transversal this contradicts (1).

With a repeated target weight two given weights uniquely determine the third. For similarity, two equal given weights specify the repeated value and the scale, including the equilateral case. For unequal given weights the fixed ratio of repeated to single weight determines which is repeated. Each plane consequently has just one large weight, by fixing two other planes. Through any site $`x\in Y_i`$, mixed and internal triples cost $`O_d(n)`$, and pairs using any of the remaining $`o(n)`$ sites of small population cost $`o(n^2)`$. Missing even one product of large weights from two other planes would lose $`s^2+o(n^2)`$ out of at most $`Dn^2+o(n^2)`$ transversal pairs. The degree bound forces $`x`$ to complete each such pair. By uniqueness it has its plane's large weight.

We have proved the asserted circle support and full transversal qualification. The subsequence argument rules out any infinite sequence of exceptions. For $`r=3`$ normalize the weights to $`1,1,t`$ with $`t>0`$, scaling the target as well in the congruence case. If $`t\ne1`$, the repeated squared side is $`1+t`$. In a mixed triple using just the two unit circles the repeated squared side is $`2`$, impossible for congruence. Each of the four remaining ordered choices of repeated and exterior circle allows at most one chord length. A given length gives at most $`m_i`$ unordered pairs on a circle of population $`m_i`$, by degree at most two. Mixed triples therefore contribute at most $`4s^2+o(n^2)`$, short of the $`6s^2-O(n)`$ needed in (1) even allowing $`O(n)`$ internal triples. This proves the equilateral necessity for congruence.

## 5. The equilateral counts and equality cases

Scale the common radius to one. All transversals have side $`\sqrt2`$. A mixed triangle is equilateral exactly when the two sites on the repeated circle differ by a quarter-turn. On a circle with $`x`$ sites the maximum number of such pairs is $`Q(x)`$. Each full four-cycle contributes four edges, and each run in a nonempty proper subset of a cycle loses one edge against its size. Equality means full squares and at most one further run of consecutive vertices of a square. An internal equilateral triangle of side $`\sqrt2`$ would require three pairwise perpendicular vectors in a plane. This gives $`R`$ for congruence.

For similarity each internal equilateral triangle is a full orbit of a third-turn, so there are at most $`x/3`$. As $`x=s+o(n)`$ in a maximizer, losing one quarter-turn pair costs $`n-x>x/3`$. Replacing that circle alone shows that $`Q(x)`$ is necessary. Group square orbits into orbits under rotation by $`\pi/6`$. In each twelve-site orbit the three square rows are residues modulo three and the four equilateral triples are residues modulo four. Each such triple meets each row once.

Write $`x=4f+u`$, $`0\le u<4`$. Three full rows together give four triangles. The possible partial row of size $`u`$ gives $`u`$ triangles if accompanied by two full rows, zero otherwise. Trading a complete twelve-site orbit for a partial one loses four and gains at most three. Thus equality requires $`\lfloor f/3\rfloor`$ complete orbits, and when $`u>0`$ and $`f\equiv2\pmod3`$ the partial row must accompany the two remaining full rows. These conditions suffice. They give exactly

```math
 4\lfloor f/3\rfloor+u\mathbf1_{f\equiv2\bmod 3}=E(x),
 \qquad 0\le x/3-E(x)\le8/3.
```

This proves the formula $`A`$. Both scores can be constructed for every partition, including empty parts, by choosing fresh orbits on each circle. The upper bounds only required balance for maximizing sets. In particular any maximizing partition gives an extremal equilateral construction and hence has all entries $`s+o(n)`$ by the bound on $`e_3`$ in §2 and compactness after division by $`n`$.

For $`r\ge4`$ the unique maximizing sizes for either score are $`\mathbf b`$ up to permutation. To prove this let $`x\le y`$ be two sizes and $`g=y-x`$. Moving $`h`$ sites from the larger to the smaller changes $`e_3+\sum m_i(n-m_i)`$ by $`h(g-h)(n-x-y+2)`$. For bounded $`h`$ the change in the internal term is bounded. Each additional part indivisible by four among the two costs $`(r-1)s+o(s)`$ at leading order, and a decrease saves as much.

* For $`g\ge5`$ take $`h=4`$. Both residues stay fixed and the gain is at least $`4(n-x-y+2)-O(1)`$.
* For $`g=4`$ take $`h=2`$. The gain at order $`s`$ is at least $`4(r-2)-2(r-1)>0`$ in units of $`s`$. For $`g=3`$ take $`h=1`$. At most one old part is divisible by four, giving at least $`2(r-2)-(r-1)>0`$ in the same units.
* Two odd entries now differ by zero or two. Moving one site between them makes both even. At gap two the change improves the product and cannot increase the number of entries indivisible by four. At gap zero one new entry is divisible by four, saving $`(r-1)s+o(s)`$ at cost $`(r-2)s+o(s)`$.

Hence the spread is at most two with at most one odd entry. The sum forces exactly $`\mathbf b`$. The six-dimensional ties in these estimates require a separate calculation.

## 6. Rounding in dimension six

From now on $`r=3`$, $`s=n/3`$. Use $`m,k,\sigma,j`$ from §1. For any three sizes put

```math
\begin{aligned}
 z_i&=m_i-s,\qquad V=\tfrac12\sum z_i^2,\qquad P=z_1z_2z_3,\qquad B_0=s^3+6s^2,
 \\ M&=m_1m_2m_3+\sum_i m_i(n-m_i)=B_0-(s+2)V+P,
 \\ \epsilon_i&=\epsilon(m_i),\qquad K=V+2\sum_i\epsilon_i,\qquad
 \rho=s-\sum_i E(m_i)\in[0,8].
\end{aligned}
```

For any maximizing family we have $`V=O(1)`$. Indeed there are at most $`M`$ transversal and mixed triangles combined, since equal exterior sides prescribe a single chord length for each ordered pair of circles. Internal triangles contribute $`O(n)`$. By balance $`|P|\le(\max|z_i|)V=o(s)V`$. Now (1) gives the bound on $`V`$, and also bounds the loss from $`M`$ by $`O(s)`$. All these constants are uniform over the maximizing shapes.

Directly,

```math
\begin{aligned}
 R(\mathbf m)&=B_0-Ks+P-2V+\sum_i\epsilon_i z_i,
 \\ A(\mathbf m)&=B_0+(1-K)s+P-2V+\sum_i\epsilon_i z_i-\rho.
\end{aligned}\tag{2}
```

Write $`m_i=m+\sigma a_i`$, so $`\sum a_i=j`$. Then

```math
 2K=\sum_i g(a_i)-j^2/3,\qquad g(a)=a^2+4\mathbf1_{4\nmid a}.
```

Costs $`K`$ at fixed $`j`$ differ by integers since $`g(a)\equiv a\pmod2`$. For the exact ties let $`H=\sum_{i<l}a_i a_l`$, $`G=a_1a_2a_3`$, $`e'=\sum_i\epsilon_i`$ and $`U=\sum_i\epsilon_i a_i`$. Expansion gives

```math
 R=m^3+(6+\sigma j)m^2+(4\sigma j+H-2e')m+T,\qquad
 T=2H+\sigma(G-je'+U),\qquad H-2e'=j^2/3-K .
```

The table gives every minimizing vector up to permutation, writing $`012`$ for $`(0,1,2)`$. The entries of $`T`$ follow the order of these vectors.

| $`j`$ | Minimizers | $`\min\sum g`$ | $`K_0=\min K`$ | $`T`$ | Best for either equilateral count |
| --- | --- | --- | --- | --- | --- |
| 0 | 000 | 0 | 0 | 0 | 000 |
| 1 | 001 | 5 | $`7/3`$ | 0 | 001 |
| 2 | 002 | 8 | $`10/3`$ | 0 | 002 |
| 3 | 003, 012 | 13 | 5 | $`0,\ 4-3\sigma`$ | 012 |
| 4 | 004, 022 | 16 | $`16/3`$ | $`0,\ 8-4\sigma`$ | 022 |
| 5 | 014, 023, 122 | 21 | $`19/3`$ | $`8-4\sigma,\ 12-5\sigma,\ 16-6\sigma`$ | 122 |
| 6 | 024, 222 | 24 | 6 | $`16-4\sigma,\ 24-4\sigma`$ | 222 |

Indeed $`g(0),\ldots,g(4)`$ are $`0,5,8,13,16`$, and $`|a|\ge5`$ costs at least 29. A negative and a positive entry could both move one step toward zero, decreasing cost. The other nonnegative sorted vectors with entries at most four are $`011,111,013,112,113,033,114,123`$, with respective sums $`10,15,18,18,23,26,26,26`$.

By (2) and bounded deviations a nonminimum $`K`$ loses at linear order in either equilateral problem. On the interval between $`m`$ and $`m+4\sigma`$, $`E`$ is affine on integer arguments by its formula. Hence the tied vectors have equal sums of $`E`$. The largest $`T`$ wins strictly for either sign, giving $`\mathbf b`$ up to order, including the equal sizes at $`j=6`$. This finishes the equilateral classification.

## 7. Three rotations for a nonequilateral shape

Suppose a nonequilateral shape attains $`S_6(n)`$, allowing a tie. Its squared sides are $`2,1+t,1+t`$ on circles of weights $`1,1,t`$ with $`t\ne1`$. The third circle may be smaller than the unit circles.

When a mixed triangle has repeated exterior squared length $`w`$, the base square must be $`2w/(1+t)`$. On a unit circle this requires squared chord $`2`$ against circle three and $`4/(1+t)`$ against the other unit circle. On circle three the required square is $`2`$. For $`t<1/2`$ this is impossible, and for $`t=1/2`$ at most $`m_3/2`$ diameters work. Either loss from $`M`$ is of order $`s^2`$, impossible by §6. We may assume $`t>1/2`$.

The three chord angles are $`\pi/2,\alpha,\beta`$, with $`0<\alpha,\beta<\pi`$ and

```math
 u=\cos\alpha=\frac{t-1}{t+1}\in(-1/3,1)\setminus\{0\},
 \qquad \cos\beta=1-\frac1t=\frac{2u}{1+u}.
```

For sites $`F`$ in angular coordinates modulo $`2\pi`$ put $`d_\theta(F)=\#\{x\in F:x+\theta\notin F\}`$. For $`0<\theta<\pi`$ the unordered chord count is $`\#F-d_\theta(F)`$, since each pair has just one orientation of positive step $`\theta`$. For the three sets $`F_i`$ write

```math
 p_i=d_{\pi/2}(F_i),\qquad q_i=d_\alpha(F_i)\quad(i=1,2),\qquad
 h=d_\beta(F_3).
```

Let $`\varphi`$ be the angle between the two equal sides and $`\Delta=\pi-\varphi`$. The cosine law gives $`\cos\Delta=-(1+u)/2`$. An internal apex at $`x`$ requires precisely $`x\pm\Delta`$ on its circle. Indeed equal chords give symmetric offsets, and for offsets $`\pm\theta`$ with $`0<\theta<\pi`$ the inscribed angle at $`x`$ is $`\pi-\theta`$. The apex is unique, so the internal count $`I_i`$ is the number of such sites and is at most $`m_i`$. The exact total is

```math
 F=M-m_2q_1-m_1q_2-m_3(p_1+p_2)-(m_1+m_2)h+\sum_i I_i . \tag{3}
```

Each of the five deficits is bounded by §6, as each costs at least $`s-O(1)`$.

If $`\alpha/(2\pi)`$ is irrational, each unit circle contains a full square since at most $`3p_i`$ points can be in partial squares. Its four vertices belong to distinct infinite $`\alpha`$-orbits. Each occupied orbit lacks at least one successor, so $`q_i\ge4`$. Also $`p_i\ge\epsilon_i`$. Compared with the equilateral mixed count at the same sizes, the extra loss is at least

```math
 3(m_1+m_2)-(m_1+m_2)=2(m_1+m_2)>n
```

for large $`n`$, even allowing $`h=0`$. No internal gain can cover it.

### Independence of the remaining rotations

Let $`\ell`$ be the finite order of the step $`\alpha`$ modulo $`2\pi`$. The range of $`u`$ implies $`\ell\ge5`$. We prove

```math
 j'\Delta\equiv k'\beta\pmod{2\pi},\quad j',k'\in\mathbb Z
 \quad\Longrightarrow\quad j'=k'=0. \tag{4}
```

We recall the elementary polynomial facts used here. A root of a monic integer polynomial has monic minimal polynomial over the rationals with integer coefficients. Indeed products of primitive integer polynomials are primitive, by reduction modulo each prime. Clearing denominators and taking primitive parts in a monic factorization therefore makes the leading coefficients units. In particular a rational root of a monic integer polynomial is integral.

For a primitive $`\ell`$-th root $`\zeta`$, all primitive powers are conjugate over the rationals. To see this let $`f`$ be its monic minimal polynomial. If $`q`$ is a prime not dividing $`\ell`$ and $`\zeta^q`$ has a different minimal polynomial $`g`$, then $`fg`$ divides $`Z^\ell-1`$ and $`f`$ divides $`g(Z^q)`$ over the integers. Modulo $`q`$ the latter is $`g(Z)^q`$, so the reductions of $`f,g`$ share a factor. This contradicts squarefreeness of $`Z^\ell-1`$ modulo $`q`$ by its derivative. Iterate over prime factors of any positive exponent coprime to $`\ell`$. Consequently any rational polynomial identity in $`u=(\zeta+\zeta^{-1})/2`$, $`\zeta=\exp(i\alpha)`$, holds at every primitive cosine, by clearing powers of $`\zeta`$.

Put $`P_0(Z)=2`$, $`P_1(Z)=Z`$ and $`P_{a+1}(Z)=ZP_a(Z)-P_{a-1}(Z)`$. These are integral and monic for $`a\ge1`$, with $`P_a(z+z^{-1})=z^a+z^{-a}`$. Thus every root of $`P_a(Z)-2`$ for $`a>0`$ lies in $`[-2,2]`$, since solving $`z+z^{-1}=Z`$ gives $`z^a=1`$. All roots of the minimal polynomial of $`u`$ lie in $`[-1,1]`$ since it divides $`P_\ell(2Z)-2`$. Neither endpoint nor zero can occur by irreducibility and the given value of $`u`$. The constant term of this monic minimal polynomial therefore has absolute value strictly between zero and one. Thus $`u`$ cannot satisfy any monic integer polynomial. Write

```math
 X=2\cos\Delta=-(1+u),\qquad
 Y=2\cos\beta=\frac{4u}{1+u}=4+\frac4X .
```

The same conclusion holds for $`X`$, since the substitution $`Z\mapsto-1-Z`$ preserves monicity up to sign. If $`a=|j'|>0`$ and $`b=|k'|`$, the relation in (4) would make $`X`$ a root of

```math
 Z^b\big(P_a(Z)-P_b(4+4/Z)\big).
```

This is monic integral of degree $`a+b`$, since the second term after clearing denominators has degree at most $`b`$. This rules out $`a>0`$, even when $`b=0`$.

If $`a=0`$ and $`b>0`$, then $`P_b(Y)=2`$. Except for $`\ell=6,10`$ there is a primitive cosine $`u'<-1/3`$. Use exponents $`(\ell-1)/2`$ for odd $`\ell`$, $`\ell/2-1`$ for $`4\mid\ell`$, and $`\ell/2-2`$ for $`\ell\equiv2\pmod4`$ with $`\ell\ge14`$. They are coprime to $`\ell`$ (in the last case the exponent is odd with gcd dividing four). The cosines are respectively $`-\cos(\pi/\ell),-\cos(2\pi/\ell),-\cos(4\pi/\ell)`$, all below $`-1/3`$. Transferring the identity after clearing denominators gives a root $`4u'/(1+u')<-2`$ of $`P_b(Z)-2`$, impossible.

For $`\ell=6`$ one has $`Y=4/3`$. For $`\ell=10`$, dividing $`\zeta^4-\zeta^3+\zeta^2-\zeta+1=0`$ by $`\zeta^2`$ gives $`4u^2-2u-1=0`$ and $`Y^2=16/5`$. The first value is a rational noninteger, and in the second case $`Y`$ has monic minimal polynomial $`Z^2-16/5`$ since $`16/5`$ is not a rational square. Neither can satisfy the monic equation. This proves (4).

## 8. How many chords can be lost?

Put $`L=\mathop{\mathrm{lcm}}(4,\ell)\ge8`$. On each unit circle the quarter-turn and $`\alpha`$ generate the rotations by multiples of $`2\pi/L`$. Call an orbit of this group a level. Both deficits vanish exactly on unions of full levels. If just one vanishes on a level, the missing-successor set for the other rotation is invariant under the first, so a nonzero deficit there is at least four. Each nonempty incomplete level therefore costs at least two in $`p_i+q_i`$, and $`p_i+q_i\ge2\epsilon_i`$.

On circle three, (4) implies $`h\ge1`$ because every occupied $`\beta`$-orbit is infinite and its finite subset has a last point. If $`h\le2`$ then $`I_3=0`$. An internal apex and its two neighbors would occupy three distinct $`\beta`$-orbits by (4) with multipliers one and two of $`\Delta`$.

Define nonnegative integers

```math
 D'=\sum_{i=1,2}(p_i+q_i-2\epsilon_i),\qquad
 J=D'+2(h-\epsilon_3).
```

From (2) and (3), using the bounded deficits and deviations,

```math
 F-A(\mathbf m)=\sum_i I_i-(1+J)s+O(1).
```

For $`h\ge3`$ we have $`J\ge4`$, losing even with $`3s`$ apices. Otherwise $`I_3=0`$ so the internal count is at most $`2s+O(1)`$, forcing $`J\le1`$. Thus

```math
 h=\epsilon_3=1,\qquad D'\le1.
```

If $`\epsilon_i=0`$ on a unit circle both deficits vanish. If $`\epsilon_i=1`$ each deficit is positive, since one alone would cost at least four. There is at most one incomplete occupied level per unit circle. The extra mixed loss in (3) over the equilateral loss at the same sizes is exactly $`D's+Z`$, where $`Z=0`$ if $`D'=0`$, and otherwise $`Z`$ is the deviation of the one part charged for the extra missing chord.

Compare with a minimum-cost equilateral vector in §6. The bound of $`2s+O(1)`$ on apices gives $`F\le B_0+(2-K-D')s+O(1)`$. Since $`K-K_0`$ is integral, we must have

```math
 K+D'\le K_0+1,\qquad V\le19/3+1-2=16/3,\qquad w=\max_i|z_i|\le8/3 .
```

Here $`\epsilon_3=1`$ and $`V\ge3w^2/4`$ since the other two deviations sum to the negative of the largest in modulus. All minimizing vectors in §6 satisfy the same bounds on $`V,w`$, by the table.

### The two ends of each column

On a unit circle, translation by $`\Delta`$ acts without cycles on the levels, since (4) implies $`\Delta/(2\pi)`$ is irrational. In each orbit of levels index them by the integers in steps of $`\Delta`$. Number the $`L`$ sites of one level and transport this numbering by translation, forming $`L`$ columns. Count the sites with each column number over all such orbits of levels. If there are $`f`$ full levels in total and one partial level of size $`a`$ (zero if absent), then $`L-a`$ columns have $`f`$ sites each and the other $`a`$ have $`f+1`$.

An apex needs both immediate neighbors within the same column and orbit. A run of length $`b`$ has $`(b-2)_+`$ apices. Splitting among runs or orbits cannot increase this bound, since each run loses $`\min(b,2)`$. We obtain

```math
 I_i\le (L-a)(f-2)_++a(f-1)_+=(m_i-2L)_+ . \tag{5}
```

For $`f=0,1`$ both sides of the equality vanish. For $`f\ge2`$ both equal $`(f-2)L+a`$. Consecutive full levels followed by the partial level attain the bound.

If $`2L>\min(m_1,m_2)`$, the sum of the two bounds is at most $`|m_1-m_2|=O(1)`$, less than the equilateral $`s-\rho`$ with no saving on mixed losses. Hence $`2L\le\min(m_1,m_2)`$. Now (5) bounds the sum by $`2s-z_3-4L`$. Using $`\epsilon_3=1`$ in (2) gives

```math
 F\le B_0+(2-K-D')s+P-2V+\epsilon_1z_1+\epsilon_2z_2-Z-4L. \tag{6}
```

The last possible tie at linear order is $`K+D'=K_0+1`$. Every subset sum of the three deviations has modulus at most $`w`$. Also $`|P|\le w^3/4`$, since the two deviations other than one of largest modulus have the same weak sign and their absolute values sum to $`w`$. Thus $`P-2V\le0`$ by $`V\ge3w^2/4`$ and $`w\le8/3`$. In (6) the terms after the linear term total at most

```math
 2w-4L\le16/3-32=-720/27 .
```

For a minimum-cost equilateral vector, (2) has the same linear coefficient and the remaining terms total at least

```math
 -(8/3)^3/4-32/3-8/3-8=-704/27 .
```

The strict gap proves $`K=K_0`$ and $`D'=0`$.

## 9. The divisor condition and the exact score

Each unit circle consists of full levels, possibly with one further level having $`p_i=q_i=1`$ on it. In that level there is exactly one partial square since the quarter-turn deficit is one. The rotation by $`\alpha`$ cycles all the square rows transitively, since together the two rotations generate the level. The sum of positive drops of row sizes in this cyclic order is at most $`q_i`$, as a drop requires that many missing successors. Having both a full and an empty row would cost at least four. Thus the occupied sites or their complement in the level are confined to the partial row. Complementation preserves the deficits, since a permutation sends as many sites out of a subset as into it. As $`\alpha`$ moves that row to a different one, the confined subset has size exactly one.

Both unit sizes are therefore within one of multiples of $`L`$. In the minimizing table their difference is at most four, so the multiples agree since $`L-2\ge6`$. In the table an entry 2 cannot be a unit size offset, as $`4\mid L`$. Entries 0 and 1 require the multiple $`m`$, while 3 and 4 require $`m+4\sigma`$. The third size must fail divisibility by four. At $`j=0`$ this is impossible. At $`j=4,5,6`$ every minimizing vector either has no possible third size, has two entries 2, or would put the two units near different multiples (014, 023 or 024). The survivors, with the third circle last, are exactly

```math
 (m,m,m+\sigma j)\quad(1\le j\le3),\qquad
 (m,m+\sigma,m+2\sigma)\quad(j=3). \tag{7}
```

In particular $`L\mid m`$. Write $`L=4b'`$, where $`b'\ge2`$ divides $`k`$. If $`k`$ is prime this forces $`L=m`$, impossible since $`2L\le\min(m_1,m_2)`$. Thus even a tie with a nonequilateral optimum requires the exception in §1.

Conversely let $`k`$ be composite with least prime factor $`p`$. The smallest possible $`L`$ is $`4p\le4\sqrt k`$, which meets the size constraint for all large $`k`$. Take $`\alpha=2\pi/L`$, $`t=(1+\cos\alpha)/(1-\cos\alpha)`$, and use the circles of weights $`1,1,t`$. For either vector in (7), place the unit sites on consecutive full levels in steps of $`\Delta`$, followed if necessary by a level with one site or with one site missing, according as the size is $`m+1`$ or $`m-1`$. For $`m-1`$ use $`m/L-1`$ full levels before the incomplete one. On the third circle take $`m_3`$ successive sites at angles $`x+b\beta`$ for $`0\le b<m_3`$. By (4) the third circle has $`h=1`$ and no internal copies. The unit deficits are $`p_i=q_i=\epsilon_i`$, and (5) is attained.

For any surviving choice the upper bound is now $`R(\mathbf m)+m_1+m_2-4L`$, attained by this construction at the smallest $`L`$. For the first vector in (7), §6 gives

```math
 m^3+(6+\sigma j)m^2+4\sigma j m-4L .
```

At $`j=3`$ the second vector increases $`R`$ by $`4-3\sigma`$ and $`m_1+m_2`$ by $`\sigma`$, gaining $`4-2\sigma>0`$. Both bounds decrease strictly with $`L`$. The winning vector is exactly $`\mathbf b`$ up to order. The gain over the best equilateral family is

```math
 2m+\sigma\mathbf1_{j=3}-16p-\sum_i E(b_i)
 \ \ge\ 4k-16\sqrt k-2/3>0
```

for all sufficiently large $`k`$, since $`\sum E(b_i)\le n/3`$. This proves the asserted score and both directions of the exception.

## 10. All exceptional shapes and point sets

Equality requires $`L=4p`$. In this cyclic group the quarter-turn and $`\alpha=2\pi a/(4p)`$ have indices $`p,a`$ with $`0<a<2p`$. They generate the group precisely for $`\gcd(p,a)=1`$, excluding just $`a=p`$. The order of $`\alpha`$ alone may be smaller than $`4p`$. The inequality $`u>-1/3`$ is exactly

```math
 a\lt x_p=\frac{2p}{\pi}\arccos(-1/3).
```

We have $`p<x_p<2p`$, and $`x_p`$ cannot be integral. Otherwise $`-2/3`$ would be a rational root of the monic polynomial $`P_{4p}(Z)-2`$. For every remaining integer the construction in §9 works with this $`\alpha`$, using the full joint orbit for a level. Equations (4) and (5) apply unchanged. The ratio $`2/(1+t)`$ of the unique squared side to a repeated one distinguishes the shapes. Their count is therefore $`\lfloor x_p\rfloor-1`$, unbounded along $`k=p^2`$.

For a given winning shape, (7) and the strict comparison fix the sizes up to exchanging the unit planes. Since $`\beta`$ has infinite order, $`h=1`$ means one consecutive path on the third circle. On each unit circle there are at least $`k/p-1\ge\sqrt k-1`$ full levels. Every column in (5) thus has at least three occupied sites for large $`k`$. Equality forces one run per column. Indeed two or more runs with total length at least three lose at least three apices instead of two. A column avoiding the partial level exists even for a single missing site. It forces all full levels to form a single consecutive block in one orbit of levels. A column meeting the partial level, if present, forces it to adjoin an end of that block.

Independent plane rotations set the starting positions, reflections exchange ends, and rotation by a multiple of $`2\pi/L`$ moves the single occupied or missing site to any position in its level without changing the full levels. These operations extend to ambient isometries. After translation and common scaling all choices for this shape are therefore equivalent. Conversely any circle containing more than six sites shares three with one of the three supporting circles and must coincide with it. Each supporting circle has more than six sites for large $`n`$, so they are intrinsic to the point set. The ratio of the single squared radius to a repeated squared radius recovers $`t`$. Distinct winning shapes give inequivalent point sets, as claimed.
