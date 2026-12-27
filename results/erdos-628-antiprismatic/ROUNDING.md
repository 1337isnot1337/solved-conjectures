# Integer round-up and integer decomposition for the Schläfli graph

OpenAI Codex and Cinna Davis · 26 December 2026

Let $`G`$ be the Schläfli graph of degree 16 on 27 vertices. A colour can be assigned to any stable set of $`G`$. Given a demand $`w_v`$ at each vertex, let $`k(w)`$ be the fewest colours that give each vertex at least its demand in distinct colours. Let $`f(w)`$ be the minimum total mass of colours when a colour may have any nonnegative real mass and demand is measured in mass.

**Theorem.** For every $`w\in\mathbb Z_{\ge0}^{27}`$,

```math
                         k(w)=\lceil f(w)\rceil .
```

Equivalently, the stable set polytope of $`G`$ has the integer decomposition property. For every integer $`T\ge1`$, every lattice point in its $`T`$-fold dilation is the sum of $`T`$ stable set indicators, allowing the empty set.

Zero demands are arbitrary. In particular one can colour an induced subgraph by setting all demands outside it to zero. One can also replace each vertex by a clique of size $`w_v`$, joining two such cliques completely exactly when their labels are adjacent. Its ordinary chromatic number is $`k(w)`$, since the copies at a vertex need distinct colours and can use any $`w_v`$ of the colours assigned there.

The proof uses a restriction on the possible slacks in the dual of fractional colouring. If an optimal fractional colouring gives positive mass to a line whose three points have positive demand, some optimal integer colouring uses that line, however small its fractional mass. When no such colour is used, a matching argument completes the rounding. We give the rounding proof first and then prove the slack restriction by classifying the maximal dual vertices.

We use the double-six labels and involution of Qian Peng and Peiwei Wu, *Prescribed Erdős–Lovász Tihany Splits in Claw-Free, Locally Bipartite, and Small-Stability Graphs*, §3, <https://github.com/zxcipo753/tihany-splitting-claw-free-and-locally-bipartite/blob/280c5d573abe766e2b9cea3a7488b86082188ea3/tihany_splitting_claw_free_and_locally_bipartite.tex#L123-L158>. Their weighted question in §9 motivated this problem, <https://github.com/zxcipo753/tihany-splitting-claw-free-and-locally-bipartite/blob/280c5d573abe766e2b9cea3a7488b86082188ea3/tihany_splitting_claw_free_and_locally_bipartite.tex#L454-L457>.

For the terminology and the equivalence with integer decomposition see Yohann Benchetrit, *Integer round-up property for the chromatic number of some h-perfect graphs*, pp. 1 and 4, <https://arxiv.org/pdf/1406.0757#page=1> and <https://arxiv.org/pdf/1406.0757#page=4>. OpenAI Codex developed the proof below. Section 9 compares the resulting facet count with the earlier ZIB enumeration.

## 1. The two graphs and the line cover

Use the index set $`[6]=\{1,\ldots,6\}`$. The points are $`a_i,b_i`$ for the six indices and $`c_{ij}=c_{ji}`$ for their fifteen unordered pairs. The lines are the following triples.

* The 30 **ordered lines** are $`a_i b_j c_{ij}`$ for $`i\ne j`$.
* The 15 **matching lines** are $`c_{ij}c_{k\ell}c_{mn}`$ for the perfect matchings of $`[6]`$.

Juxtaposition here denotes a set. Two distinct points are *collinear* if they occur on a common line. Write $`H`$ for the collinearity graph. We colour its complement $`G`$. To say that one point *sees* another will always mean collinearity, while a *clique* will mean a clique of $`G`$, a set of pairwise noncollinear points.

In $`H`$ the two rows of $`a`$'s and $`b`$'s are each independent. Opposite row points see each other at distinct indices only. A row point sees exactly the pair points containing its index, among the $`c`$'s. Two different pair points see each other exactly when their pairs are disjoint. Every collinear pair is on exactly one line. Every row point lies on five lines, and each pair point lies on two ordered lines and three matching lines. Thus $`H`$ has degree 10 and $`G`$ has degree 16. This is the Schläfli convention in A. E. Brouwer's *Schläfli graph*, <https://aeb.win.tue.nl/graphs/Schlaefli.html>.

**Unique contact.** A point outside a line sees exactly one of its members. On a matching line, a row point sees the pair containing its index, and an outside pair sees the one disjoint pair. On $`a_i b_j c_{ij}`$, an outside $`a_k`$ sees $`b_j`$ unless $`k=j`$, when it sees $`c_{ij}`$. The other row works by exchanging the rows. An outside pair sees the row point at its one shared index with $`ij`$, or sees $`c_{ij}`$ if disjoint.

Consequently every triangle of $`H`$ is a line and cannot extend to a larger complete subgraph of $`H`$. Collinear points have only their line completion as a common neighbour in $`H`$. Noncollinear points have five common neighbours in $`H`$, one on each line through the first point by unique contact with the second. Taking complements among the other 25 points, adjacent points of $`G`$ have $`25-(10+10-5)=10`$ common neighbours in $`G`$, and nonadjacent distinct points have $`25-(9+9-1)=8`$.

The stable sets of $`G`$ are exactly the subsets of lines. In particular each stable set can be extended to a line, using the full system even if some demands vanish.

Let $`B`$ be the point by line incidence matrix and $`B_L`$ its column at $`L`$. Since surplus coverage is allowed, extending stable sets gives

```math
\begin{aligned}
 f(w)&=\min\{\mathbf1^\top x: Bx\ge w,\ x\in\mathbb R_{\ge0}^{45}\},
 \\ k(w)&=\min\{\mathbf1^\top x: Bx\ge w,\ x\in\mathbb Z_{\ge0}^{45}\}.
\end{aligned}
```

Lines can repeat. Both minima exist, since we can cover points separately and restrict to costs at most the cost of that cover. We always have $`k(w)\ge f(w)\ge\max_v w_v`$.

For a vector $`y`$ on the points put $`y(L)=\sum_{v\in L}y_v`$. Define

```math
 \mathcal D=\{y\in\mathbb R^{27}: y\ge0,\ y(L)\le1\text{ for every line }L\}.
```

This polytope lies in the unit cube. A *maximal* point of $`\mathcal D`$ means one that no other feasible point dominates coordinatewise. A line is *tight* at $`y`$ if $`y(L)=1`$. Maximality is equivalent to every point lying on some tight line. Indeed a coordinate on no tight line can be increased a little, and a tight line forbids increasing any of its coordinates without decreasing another.

We use the dual equality

```math
                    f(w)=\max_{y\in\mathcal D} y^\top w .
```

Here is a direct proof. The inequality $`y^\top w\le f(w)`$ follows by summing the line inequalities against a cover. For the converse let $`s\lt f(w)`$. The convex cone

```math
 K=\{(u,t): Bx\ge u,\ \mathbf1^\top x\le t\text{ for some }x\ge0\}
```

is closed, since along any convergent sequence the witnessing vectors are bounded by their costs and have a convergent subsequence. The point $`q=(w,s)`$ lies outside $`K`$. Let $`q_0`$ be a nearest point of $`K`$, which exists by restricting the search to a closed ball. For $`h=q-q_0`$, the segment from $`q_0`$ to any $`q'\in K`$ gives $`h^\top(q'-q_0)\le0`$ by expanding squared distance. Taking $`q'=0,2q_0`$ gives $`h^\top q_0=0`$, so $`h^\top q>0`$ and $`h^\top q'\le0`$ on $`K`$. Write $`h=(y,-a)`$. Testing on negative coordinate directions in $`u`$, the positive cost direction and each $`(B_L,1)`$ gives $`y\ge0`$, $`a\ge0`$ and $`y(L)\le a`$. If $`a=0`$ then $`y=0`$, impossible. Thus $`y/a\in\mathcal D`$ has objective greater than $`s`$. Compactness now gives the equality.

For any nonnegative objective we may choose a **maximal vertex** as a maximizer. First maximize that objective, then the sum of the coordinates on the maximizing face, then each coordinate successively to break any remaining ties. The final point is a vertex, since in any expression as a midpoint both endpoints would have to tie at every step. A distinct point dominating it would improve the first or second objective. This works even for the zero objective.

## 2. From line sums to integer colours

We state the geometric fact that will be proved in Sections 3–8.

**Line sum lemma.** If $`y`$ is a maximal vertex of $`\mathcal D`$ and $`d`$ is the least positive integer for which $`dy`$ is integral, then $`d\in\{1,2,3\}`$ and

```math
                   d\,y(L)\in\{d-1,d\}
                   \quad\text{for every line }L .
```

### Taking a whole line

We prove $`k(w)\le T`$ by induction on the nonnegative integer $`T`$ for all nonnegative integral demands with $`f(w)\le T`$. At $`T=0`$ every demand is zero. Zero demand also needs no lines at any larger budget.

Take a fractional optimum $`x`$. Suppose some line $`L`$ with $`x_L>0`$ has positive demand at all three points. Then $`w'=w-B_L`$ is nonnegative and integral. Consider *each* maximal dual vertex $`y`$, with its own denominator $`d`$.

If $`y^\top w=T`$, then

```math
 T=y^\top w\le\sum_M x_M y(M)\le\sum_M x_M=f(w)\le T .
```

Equality forces $`y(L)=1`$. Otherwise the integer $`d\,y^\top w`$ is at most $`dT-1`$, and the line sum lemma gives $`d\,y(L)\ge d-1`$. In both cases

```math
                        y^\top w'\le T-1 .
```

The objective $`w'`$ has a maximal vertex among its maximizers, so $`f(w')\le T-1`$. Induction gives a cover of $`w'`$ to which we add $`L`$. We subtracted one copy from the demand vector. The coefficient $`x_L`$ only had to be positive to force tightness in the equality case. All three demands had to be positive to keep $`w'`$ nonnegative.

For example, at unit demand everywhere, mass $`1/5`$ on each line is optimal. Its cost is nine and no smaller cost could cover 27 incidences. Taking a fully demanded line that the optimum does not use can fail. Put unit demand just on $`a_1,a_3,a_5,c_{12},c_{34},c_{56}`$. The three ordered lines starting at the indicated row points and using their indicated pairs give cost three, optimal since a line meets the first row at most once. Taking the matching $`c_{12}c_{34}c_{56}`$ would leave all three row demands with budget two.

### When every used line meets at most two positive demands

Delete all zero-demand positions from the lines used by $`x`$. At each remaining point trim the surplus by transferring mass from a set containing it to the set with that point removed. Split the mass if needed. This preserves coverage at every other point. Discard empty pieces. We obtain exact fractional coverage by collinear pairs and singletons, at total cost $`C\le T`$. Write $`n=\sum_v w_v`$. Counting each pair twice in the coverage and once in the cost shows that the total pair mass is $`n-C`$.

On $`H`$ maximize $`\sum_e m_e`$ subject to

```math
           m_e\ge0,\qquad \sum_{e\ni v}m_e\le w_v
           \quad\text{for every }v.
```

The maximum $`\nu^*`$ is at least $`n-T`$ by the pair masses just obtained. Take a vertex attaining it, possible by boundedness and the successive tie breaking of Section 1.

Keep the integer parts of the edge weights. Consider a connected component with at least one edge in the graph of edges with nonzero fractional part. Its incidence columns restricted to tight degree rows are independent. Otherwise a dependence supported on those edges would allow a sufficiently small change of either sign, preserving all tight degrees and keeping all changed weights positive. At a tight degree row the sum of incident fractional parts is an integer. Thus a leaf of the component has slack degree. A tree on $`v`$ vertices would have at most $`v-2`$ tight rows for $`v-1`$ columns. In every other case there are at least $`v`$ columns, so independence forces exactly $`v`$ edges and all rows tight. There are no leaves, hence every degree is two. An even cycle admits an alternating dependence. On an odd cycle the two fractional parts at each vertex must sum to one, forcing them all to be halves.

Any two vertex-disjoint odd cycles of $`H`$ have an edge between them. In fact fix an edge $`pq`$ of the first and let $`r`$ complete its line. A second cycle avoiding all contacts with $`p,q`$ would omit $`r`$ and, by unique contact, lie among the eight points seeing $`r`$ off that line. They induce four disjoint edges, one per other line at $`r`$, since any further edge would give a triangle at $`r`$ that is not a line. They cannot contain the second cycle.

Pair off the fractional cycles arbitrarily. For each pair take a joining edge and match the two even paths left by deleting its endpoints. This uses exactly one unit at each cycle vertex, the capacity left after keeping the integer parts. The joining edge may already have positive integer multiplicity. For one unpaired odd cycle, if present, leave one vertex unused and match the remaining path. This loses half a unit of pair mass. The resulting integral family has $`\lfloor\nu^*\rfloor\ge n-T`$ pairs, counting multiplicities. Fill every remaining demand with singletons. The cost is $`n`$ minus the number of pairs, at most $`T`$. Extend each piece to a line.

These two cases prove the induction. Taking $`T=\lceil f(w)\rceil`$ gives the theorem, since $`k(w)`$ is integral and at least $`f(w)`$.

### Integer decomposition

Put $`Q=\mathop{\mathrm{conv}}\{\mathbf1_S:S\text{ stable in }G\}`$, including the empty set. Since $`Q`$ lies in the unit cube, its lattice points are indicators. In a convex combination giving such a point, every indicator of positive coefficient agrees with it coordinate by coordinate. Hence the lattice points of $`Q`$ are exactly the stable set indicators and each is a vertex.

For $`T\ge1`$ integral and $`w\ge0`$ integral we have

```math
\begin{aligned}
 w\in TQ &\quad\Longleftrightarrow\quad f(w)\le T,
 \\ w\text{ is a sum of }T\text{ lattice points of }Q
   &\quad\Longleftrightarrow\quad k(w)\le T .
\end{aligned}
```

For the forward implications extend the stable sets to lines, scaling the convex coefficients of $`w/T`$ by $`T`$ in the first case. Conversely pad a cover to total mass $`T`$ with empty sets and delete surplus incidences one point at a time as above. In the integral case delete whole occurrences. This gives exact equality of vectors, and in the fractional case division by $`T`$ gives the convex combination. The round-up theorem therefore gives integer decomposition. Conversely integer decomposition implies round-up by taking $`T=\lceil f(w)\rceil`$ when $`w\ne0`$. At $`w=0`$ both costs are zero and any positive number of empty summands works.

## 3. Frames and the classification to be proved

A *frame* is a labelling with the line list of Section 1. We will change frames to put specified points in convenient positions. The following operations preserve lines.

* Permute the indices or exchange the rows.
* Partition $`[6]`$ into triples $`X,Y`$. For each $`i\in X`$ exchange $`a_i`$ with the pair point on $`X\setminus\{i\}`$. For each $`j\in Y`$ exchange $`b_j`$ with the pair point on $`Y\setminus\{j\}`$. Fix all remaining points.

The last operation is an involution. An ordered line internal to $`X`$ exchanges its first-row point and its pair point with the corresponding labels of another ordered line in $`X`$, and likewise for $`Y`$ with the second row. A line from $`X`$ to $`Y`$ exchanges with a matching having just one crossing pair. Ordered lines from $`Y`$ to $`X`$ and matchings with three crossing pairs are fixed.

These operations act transitively on the points since any pair point can be moved to a row. They also act transitively on ordered noncollinear pairs. Once the first point is $`a_6`$, the second can be $`b_6`$, some $`a_i`$ with $`i\ne6`$, or a pair avoiding 6. Taking $`6\in Y`$ fixes $`a_6`$ and can send $`b_6`$ to any pair avoiding 6. It can also send any given $`a_i`$ with $`i\ne6`$ to a pair avoiding 6 by choosing $`i\in X`$.

### Two centres

Place two noncollinear points at $`z=a_6`$ and $`p=b_6`$. For $`i,j\in I=[5]`$ write

```math
 h_i=c_{i6},\qquad u_i=b_i,\qquad v_i=a_i,\qquad D_{ij}=c_{ij}\quad(i\ne j).
```

The five $`h_i`$ are their common neighbours in $`H`$. We call $`u_i,v_i`$ the private neighbours of $`z,p`$, respectively. The entire line list becomes

```math
\begin{array}{ll}
 z h_i u_i,\quad p h_i v_i & (i\in I),
 \\ h_i D_{ab} D_{cd} & (\{a,b,c,d\}=I\setminus\{i\}),
 \\ u_i v_j D_{ij} & (i\ne j).
\end{array}
\tag{1}
```

Call the last lines *private lines*. We use $`ij`$ for the unordered pair indexing $`D_{ij}`$. The point $`D_{ij}`$ sees all $`h`$'s except $`h_i,h_j`$. With the centres fixed we can permute all five $`h`$'s arbitrarily. The remaining labels are then determined by the centre lines and these two missed indices. In particular, given a noncollinear pair and one common neighbour, we can put them at $`a_1,a_2,c_{12}`$, respectively. First place the pair and then use transitivity of its stabilizer on the common neighbours.

### Cliques and rows

A clique containing $`z,p`$ can add only $`D`$'s indexed by mutually intersecting pairs. Such a family is contained in a star or a triangle. Indeed, given $`ij,ik`$, a pair omitting $`i`$ must be $`jk`$, and no further distinct pair meets all three. With fewer than two pairs the star alternative suffices.

A maximal family is a full star of four pairs or a triangle. The stars give six-cliques, all equivalent by pair transitivity and the permutations of $`I`$. One six-clique is the original first row, so any six-clique can serve as a row. A triangle on three indices gives, with $`z,p`$, exactly the common neighbours of the two $`h`$'s at the other indices. These five-sets are therefore all equivalent to the set of $`h`$'s in (1). They are maximal cliques. Any proper subclique of one fits in a row, since it has at most four points and after choosing two of them the remaining at most two pairs fit in a star. Singletons and the empty set also fit in a row. Thus the only cliques failing to fit in a row are the unextendible five-sets. Each recovers its unordered pair of centres uniquely, since in (1) only $`z,p`$ see all five $`h`$'s.

A point outside a row sees either two of its members if it is a pair point, or five if it belongs to the opposite row. This determines the opposite row and the index matched to each of its points. In (1), for any $`k\in I`$ the four $`h_i`$ with $`i\ne k`$ together with $`u_k,v_k`$ form a six-clique. Its opposite row consists of the four $`D_{ki}`$ with $`i\ne k`$ and the two centres, since each of these sees five members. The matching lines of this frame miss both rows. By (1) each such line is therefore either a line $`h_kDD`$ or a private line.

### The eight types

Here is the full classification. The entries in the second column are the positive coordinates of a maximal vertex $`y`$. All others vanish. A row in the table means a six-clique. In a frame on that row the pair points are the fifteen $`c_{ij}`$. The exterior of a point consists of the sixteen other points noncollinear with it. In the last four types the notation is that of (1), and a triangle means the three pairs on three of the five indices.

| Type | Positive coordinates | Least denominator | Possible line sums | Orbit size |
|---|---|---:|---|---:|
| Row indicator | One row at 1 | 1 | 0, 1 | 72 |
| Five-set indicator | All $`h_i`$ at 1 | 1 | 0, 1 | 216 |
| Tight row | One row at $`2/3`$, all pair points at $`1/3`$ | 3 | 1 | 72 |
| Tight point | One point at 1, its exterior at $`1/2`$ | 2 | 1 | 27 |
| Two units | $`z,p`$ at 1, all $`D`$ at $`1/2`$ | 2 | $`1/2`$, 1 | 216 |
| Fourteen halves | $`z,p,u_s,v_s`$ and all $`D`$ at $`1/2`$ for one $`s\in I`$ | 2 | $`1/2`$, 1 | 1,080 |
| Fifteen halves | All $`h,u,v`$ at $`1/2`$ | 2 | $`1/2`$, 1 | 216 |
| Triangle | All $`h`$ at $`2/3`$, all $`u,v`$ and a triangle of $`D`$ at $`1/3`$ | 3 | $`2/3`$, 1 | 2,160 |

We prove exhaustion in Sections 4–7. Section 8 checks the entries in the table and counts the orbits. Only the line sums and denominators enter Section 2.

### Comparing vectors at a vertex

Fix a maximal vertex $`y`$ of $`\mathcal D`$. Its zero coordinates and tight line equations determine it uniquely even among real vectors of unrestricted sign. In fact a nonzero solution of the corresponding homogeneous equations gives feasible perturbations of both signs for a sufficiently small step, since every other inequality has positive slack. Conversely uniqueness implies extremality, since any two feasible points averaging to $`y`$ satisfy all those equations. They have integer coefficients and right sides, so each vertex is rational.

We will repeatedly use the following consequence. If a signed vector $`Y`$ vanishes wherever $`y`$ vanishes, and for some scalar $`b`$ satisfies

```math
                Y(L)=b\quad\text{whenever }y(L)=1,
```

then $`Y=by`$, by considering $`Y-by`$. We call this a comparison. It requires no inequality on the other lines. In particular a nonzero comparison with constant sum $`b`$ on **all** lines forces $`b\ne0`$ and every line tight at $`y`$.

## 4. When every line is tight

Write the row and pair coordinates as $`A_i=y_{a_i}`$, $`B_i=y_{b_i}`$, $`C_{ij}=y_{c_{ij}}`$. Here $`B_i`$ denotes a scalar. If all coordinates were positive, we could shift one row up and the other down by the same amount in either direction, fixing all line sums. Thus there is a zero. There is also a positive coordinate. The graph $`G`$ is connected, since each component has at least 17 of the 27 points. A path between opposite kinds of coordinates gives a noncollinear pair with one positive and one zero. Put them at $`a_6,b_6`$ in this order.

Subtract the two ordered equalities at $`ij`$. We obtain $`A_i-B_i=c`$ independent of $`i`$, with $`c>0`$ by the chosen pair. Put $`s=1-c`$. Then $`C_{ij}=s-B_i-B_j`$, and a matching has sum $`3s-\sum_i B_i=1`$, so $`s>0`$. With $`r_i=B_i/s`$ we have

```math
 r_i\ge0,\qquad r_i+r_j\le1\ (i\ne j),\qquad
 s=\frac1{3-\sum_i r_i},\qquad \sum_i r_i\lt 2 .
```

The strict inequality follows from $`s\lt 1`$. A small variation of $`r`$ preserving its zeros and the saturated pair equations would give another solution of all the original tight equations and zeros. Indeed recover $`s`$ by this formula, then $`B_i=sr_i`$, $`A_i=1-s+B_i`$, $`C_{ij}=s(1-r_i-r_j)`$. All $`A_i`$ stay positive and this parametrization is injective. Uniqueness precludes such a variation.

If a coordinate is one it is the only positive one. If the maximum lies strictly between half and one, it is unique and every saturated pair includes it. Increase it a little and decrease each saturated partner by the same amount. All these partners are positive, so this gives a forbidden variation. If the maximum is at most half, any positive coordinate below half can vary freely. One half alone can vary, and two halves alone can move oppositely. The strict sum bound leaves only three possibilities for $`r`$.

* If all entries vanish, $`s=1/3`$, giving the tight row.
* A single one gives $`s=1/2`$. The corresponding $`a_i`$ is a unit, its neighbours in $`H`$ are zero and the exterior is at half.
* Three halves give $`s=2/3`$. The three corresponding $`a`$'s and the three pairs on the complementary triple have weight $`2/3`$. These six points form a clique. Use them as the first row. The opposite row now has constant weight by the two ordered equalities at every pair. If that weight is $`b'`$, the pair weights are $`1/3-b'`$, so a tight matching forces $`b'=0`$. This is again the tight row.

## 5. A positive row

**Row lemma.** Suppose in some frame the first row is strictly positive and no tight matching line contains a zero. Then $`y`$ is the row indicator, has every line tight, or is of triangle type.

Use the coordinates $`A_i,B_i,C_{ij}`$ from Section 4 in this frame. Put

```math
             x_i=1-A_i,\qquad q_i=x_i+B_i,\qquad m=\min_i x_i .
```

An ordered line in direction $`i\to j`$ gives $`C_{ij}\le x_i-B_j`$. Tightness in this direction requires $`q_i\le q_j`$ by the opposite inequality. Call $`ij`$ a zero edge if $`C_{ij}=0`$. By maximality and the matching hypothesis, every zero edge satisfies $`x_i=B_j`$ or $`x_j=B_i`$. Either equality suffices for a zero edge.

If there is no tight matching, the first-row indicator is a comparison of sum one and hence equals $`y`$. This applies when $`m=0`$, since every edge incident to a minimizing index then has weight zero. Assume $`m>0`$ and some matching is tight. Every edge in a tight matching is positive.

For any parameters $`s,r_1,\ldots,r_6`$ set

```math
 b=3s-\sum_i r_i,\qquad
 Y_{a_i}=b-s+r_i,\qquad Y_{b_i}=r_i,\qquad
 Y_{c_{ij}}=s-r_i-r_j .
 \tag{2}
```

Each ordered line has sum $`b`$, as does every matching. Nonzero parameters give a nonzero vector. Thus if we can choose such parameters with $`r_i=0`$ at each $`B_i=0`$ and $`r_i+r_j=s`$ at every zero edge, all lines are tight.

Every positive $`B_i`$ has an incident zero edge. Otherwise take $`s=0`$, $`r_i=1`$, all other $`r`$'s zero in (2). We have a comparison with $`b=-1`$, so $`1=-B_i`$, a contradiction. Put

```math
 S=\{i:x_i=m\},\qquad S_0=\{i\in S:B_i=0\}.
```

If $`i\in S_0`$, a tight line at $`b_i`$ needs $`j\ne i`$ with $`x_j=C_{ij}\le m-B_j`$. Thus $`j\in S_0`$ too. A unique minimum $`i`$ therefore has $`B_i>0`$. In this case all other $`B_j\le m`$, and all zero edges involve $`i`$ since $`x_j>m`$ elsewhere. Taking $`s=r_i=1`$ and all other $`r`$'s zero completes this case by (2).

With two or more minima, each $`B_i\le m`$ by choosing a minimum distinct from $`i`$. Define

```math
 T=\{i:B_i=m\},\qquad R=S\cap T,\qquad N=[6]\setminus(S\cup T).
```

The zero edges are exactly the pairs with one endpoint in $`S`$ and the other in $`T`$, omitting loops. All $`B_i`$ on $`N`$ vanish by the incident zero edge property. When $`S_0`$ is empty, take $`s=1`$ and $`r_i=1/2`$ at positive $`B_i`$, zero elsewhere. Every zero edge has both endpoints positive in the second row. When $`R`$ is empty or $`|T|\le1`$, take $`s=1`$ and $`r=\mathbf1_T`$, since each zero edge has exactly one endpoint in $`T`$. These choices settle the indicated cases by (2).

We are left with $`|S_0|\ge2`$, $`|T|\ge2`$ and $`R\ne\varnothing`$. In a tight matching each member of $`R`$ must pair into $`N`$, so $`1\le |N|\le2`$, the upper bound following from the disjoint sets $`S_0,T`$. If $`|N|=2`$, the other four indices are two in $`S_0`$ and two in $`T`$. If $`|N|=1`$, then $`|R|=1`$ and its partner uses up $`N`$. The nonempty set $`T\setminus R`$ must pair internally, as its edges to $`S`$ are zero. Thus $`|T|=3`$ and $`|S_0|=2`$. In both cases $`S=S_0\cup R`$.

For the remaining comparisons write

```math
 Y_{a_i}=b-X_i,\qquad Y_{b_i}=P_i,\qquad Y_{c_{ij}}=E_{ij}.
```

A tight direction $`i\to j`$ requires $`E_{ij}=X_i-P_j`$ in our comparison.

**One index in $`N`$.** Take

```math
 b=1,\qquad P_i=0,\qquad X_i=\mathbf1_{\{q_i>2m\}},\qquad
 E_{ij}=\min(X_i,X_j).
```

Every zero edge meets $`S`$, where $`q_i\le2m`$. A tight direction has $`X_i\le X_j`$, as required. Every tight matching pairs $`R`$ to $`N`$ and uses the pairs $`T\setminus R`$ and $`S_0`$. Only the pair $`T\setminus R`$ contributes one, since its two $`q`$'s exceed $`2m`$ and the other pairs meet $`S`$. This gives $`Y=y`$, impossible because $`B_i=m>0`$ on $`T`$.

**Two indices in $`N`$.** Take $`b=3`$, $`X_i=1+\mathbf1_N(i)`$, $`P_i=\mathbf1_T(i)`$. Give $`E`$ value zero on the zero edges, two on the pair $`N`$, and one elsewhere. The zero edges are the pair $`T`$ and all pairs between $`S_0`$ and $`T`$. Their tight directions run from $`S`$ to $`T`$, giving $`X_i-P_j=0`$. Between $`S_0`$ and $`N`$ only the direction out of $`S_0`$ can be tight, by the strict order of $`q`$ there. It gives one. Between $`T`$ and $`N`$ both formulas give one, as they do within $`S_0`$. Within $`N`$ both give two. A tight matching has to pair both members of $`T`$ into $`N`$, leaving the pair $`S_0`$, so its comparison sum is three. We conclude $`y=Y/3`$. In particular $`S=[6]\setminus N`$ and $`T=R`$.

To identify this vector take the two $`b`$'s indexed by $`N`$ as centres. Their common neighbours are the four $`a`$'s off $`N`$ and the pair point on $`N`$, precisely the five points at $`2/3`$. Their private neighbours are the eight pairs joining $`N`$ to its complement and the two $`a`$'s on $`N`$, all at $`1/3`$. Index the four common row neighbours by their old indices and the fifth by $`\ast`$. Of the remaining positive points, each $`b_t`$ with $`t\in T`$ misses just $`t,\ast`$ among these five, while the pair point on $`S_0`$ misses just the two on $`T`$. By (1) these three points are the $`D`$'s of a triangle on $`T\cup\{\ast\}`$, all at $`1/3`$. This proves the row lemma.

## 6. A coordinate above one half

Call a point *high* if its weight exceeds $`1/2`$. High points form a clique, since two on one line would already have sum greater than one. Every point seeing a high point has weight strictly below half.

For any point $`z`$, the vector with a unit at $`z`$, zero on its neighbours in $`H`$ and half on its exterior has all line sums one by unique contact. If all zeros of $`y`$ are neighbours of $`z`$, this is a comparison and gives exactly the tight point type.

**One high.** Take that point as $`z`$. A zero on its exterior would lie only on lines having one neighbour of $`z`$ of weight below half and one other exterior point of weight at most half. It could lie on no tight line. Thus the preceding comparison applies.

**Two highs.** Place them at $`z,p`$ in (1). The $`h,u,v`$ coordinates are all below half. A zero $`D`$ could be tight neither on a private line nor on an $`hDD`$ line, so every $`D`$ is positive.

If some $`h_i`$ is positive, put the two highs at $`a_1,a_2`$ and that common neighbour at $`c_{12}`$. The other four first-row points are noncollinear with both highs, hence were $`D`$'s in (1). The row is positive. A tight matching through a zero would need two pair points at half. Their pairs would both have to avoid indices 1 and 2, since a pair using either sees a high. This leaves $`c_{12}`$ as the zero, impossible. Apply the row lemma.

Suppose instead all $`h_i`$ vanish. If one centre, say $`p`$, has weight below one, all $`v_i`$ are positive. Indeed a zero $`v_i`$ would have a slack centre line, and on any private line its partners have weights below half and at most half, respectively. Now all zeros are neighbours of $`z`$, so the tight point comparison contradicts the second high. If both centres have weight one, all private neighbours vanish and no private line is tight. Keeping the centres at one and taking every $`D`$ at half, all else zero, gives a comparison of sum one on the centre and $`hDD`$ lines. This gives the two units type.

**At least three highs fitting in a row.** Put all highs in the first row. Every opposite row point sees a high, so has weight below half. A first-row zero would have no tight line, since each pair point has weight at most half. A tight matching containing a zero would need two disjoint pairs at half, both avoiding all high indices. At most three indices remain, which is insufficient. The row lemma applies.

### Five highs that do not fit in a row

By Section 3 the highs must now be exactly an unextendible five-set. Place them at the $`h_i`$ in (1). All other points see at least one of them, so are strictly below half. If no private line is tight, the indicator of the five highs is a comparison of sum one. Otherwise a tight private line exists and every such line has all three entries positive.

Put

```math
 \delta_i=1-y_{h_i},\qquad t=\max_{i\in I}\delta_i,\qquad
 K=\{i:\delta_i=t\},\qquad J=I\setminus K .
```

Every $`\delta_i`$ is positive. If one vanished, both private neighbours at that index and all $`D`$'s avoiding it would vanish by their lines through $`h_i`$. This would put a zero on every private line. The centre inequalities give $`y_z,y_p\le\delta_i`$ for every $`i`$. Equality of either centre weight with $`t`$ would force the entire corresponding private side to vanish. Hence $`y_z,y_p\lt t`$. For $`k\in K`$ both $`u_k,v_k`$ are positive, since a zero there could be tight neither privately nor on its centre line.

For each $`k\in K`$ use the row of the four other $`h`$'s and $`u_k,v_k`$ from Section 3. It is positive. If any of these frames satisfies the row lemma we are done. Otherwise each frame has a tight matching line through a zero. It cannot be private, so by the description of its two rows it is an $`h_kDD`$ line. One of its pair points is zero and the other has weight $`t`$.

For each $`i\notin\{a,b\}`$ we have $`y_{D_{ab}}\le\delta_i`$ by the line with $`h_i`$ and the complementary pair. Consequently the family

```math
                    \mathcal F=\{ab:y_{D_{ab}}=t\}
```

has the following properties. Every member contains $`J`$, so $`|J|\le2`$. For every $`k\in K`$ some member avoids $`k`$. Any two members intersect, since disjoint ones on a line with some $`h_i`$ would give $`2t\le\delta_i\le t`$, impossible.

**One or two indices in $`J`$.** We first show that all pairs meeting $`J`$ have positive weight. A zero pair can only be tight on an $`h_iDD`$ line, and its disjoint partner must then have weight $`\delta_i`$.

If $`|J|=1`$, a pair meeting $`J`$ has every possible missing index $`i`$ in $`K`$. A partner of weight $`t`$ must also contain $`J`$ and cannot be disjoint. If $`|J|=2`$, the pair $`J`$ itself has weight $`t`$, since it is the only possible member of the nonempty family $`\mathcal F`$. All pairs inside $`K`$ vanish by disjointness from it and the $`hDD`$ inequality. For a pair meeting both $`J`$ and $`K`$, a missing index in $`K`$ would require a disjoint partner of weight $`t`$, again impossible. A missing index in $`J`$ leaves the partner inside $`K`$, with weight zero whereas $`\delta_i>0`$. This proves positivity as claimed.

A zero private neighbour must have index in $`J`$. Its centre line must be tight, so the corresponding centre has positive weight $`\delta_i`$. Set $`r=|J|`$, let $`e_i=1`$ on $`K`$ and $`e_i=1-1/r`$ on $`J`$, and put

```math
 Z=(1-1/r)\mathbf1_{\{y_z>0\}},\qquad
 P=(1-1/r)\mathbf1_{\{y_p>0\}} .
```

Use the comparison

```math
\begin{aligned}
 b&=2-Z-P,\qquad Y_z=Z,\qquad Y_p=P,\qquad Y_{h_i}=b-e_i,
 \\ Y_{u_i}&=e_i-Z,\qquad Y_{v_i}=e_i-P,\qquad Y_{D_{ij}}=2-e_i-e_j .
\end{aligned}
```

The observations about zeros show that $`Y`$ vanishes on all of them. The centre and private line sums are $`b`$. Each $`hDD`$ sum is $`b+4-\sum_i e_i=b`$. Since $`1\le b\le2`$, the identity $`Y=by`$ would give $`y_{h_k}=1-1/b\le1/2`$ at every $`k\in K`$, a contradiction.

**All deficits equal.** Here $`J`$ is empty. The intersecting family $`\mathcal F`$ has no common index, hence is a triangle. Every other pair is disjoint from one of its edges and so vanishes. All private neighbours are positive. Give value two to every $`h`$, one to every private neighbour and each triangle $`D`$, zero elsewhere. The centre lines have sum three. A tight private line must use a triangle pair since all private neighbours are below half. A tight $`hDD`$ line also needs such a pair since $`t>0`$, and cannot use two intersecting pairs. Both kinds of tight line thus have sum three in this vector. Comparison with $`b=3`$ gives the triangle type.

## 7. All coordinates at most one half

Let $`U=\{v:y_v=1/2\}`$ and consider the induced graph $`H[U]`$. It is triangle-free, since a collinearity triangle is a line. Each edge in it completes to a zero. Conversely each zero lies on a tight line, and every tight line through a zero has two halves.

If a vertex cover of $`H[U]`$ fits in a row, that row is positive. Indeed each zero sees at least one selected endpoint and cannot belong to the same row as that endpoint. Every tight line through a zero meets the row, so no matching in this frame can be such a line. The row lemma applies. All its outcomes have a high point by Sections 4 and 5, a contradiction. This observation includes the empty vertex cover when there are no edges.

### The bipartite case

Each part of a bipartition of $`H[U]`$ is a clique of $`G`$ and a vertex cover of $`H[U]`$. Unless the previous argument applies, both parts are unextendible five-sets. Put one at the $`h`$'s in (1) and call the other $`W`$. These ten points are all the halves.

If both centres belong to $`W`$, all private neighbours vanish. Its other three points are intersecting pairs. They must form a triangle, since three spokes of a star could extend to four. Every other $`D`$ vanishes by disjointness from a triangle edge on a line with a half $`h`$. Now every positive coordinate is a half and every tight line contains one half from each part. Increasing one part and decreasing the other by the same small amount preserves all zeros and tight lines, contrary to extremality.

If only $`z`$ belongs to $`W`$, all $`u_i`$ vanish. Some $`v_i`$ belongs to $`W`$, since otherwise we could add $`p`$. Its centre line forces $`y_p=0`$. Each line at any $`v_j`$ now contains another zero, either $`p`$ or a $`u`$. A tight line at $`v_j`$ therefore requires $`y_{v_j}=1/2`$. This gives five such halves with only four slots left in $`W`$. Exchange the centres if only $`p`$ belongs to $`W`$.

If neither centre belongs to $`W`$, it contains both private types, since otherwise one centre could be added. The only possibility is $`u_i,v_i`$ at one index and no further private neighbours, because unlike types at distinct indices are collinear. Both centres vanish. The other three members are intersecting pairs avoiding $`i`$. If they form a triangle, every other $`D`$ vanishes as above. Take the index $`\ell`$ outside this triangle distinct from $`i`$. Every line at $`u_\ell`$ contains another zero, either $`z`$ or a pair using $`\ell`$. This forces an extra half. If the three pairs form a star with centre $`j`$, then $`h_j`$ is isolated in $`H[U]`$. It sees neither private neighbour at $`i`$ nor any pair containing $`j`$. The four remaining $`h`$'s are a vertex cover fitting in a row. This returns us to the row lemma.

### Locating an odd cycle

Suppose $`H[U]`$ is not bipartite. For completeness a component with no odd cycle can be coloured by parity of distance from a chosen vertex. An edge joining equal parities would give an odd closed walk, from which cutting at repeated vertices leaves an odd cycle. Thus we can choose a shortest odd cycle. It is induced, since a chord splits it into two shorter cycles of which one is odd. Its length is at least five.

Number its vertices cyclically starting at 0. Let $`r`$ be the zero completing the edge $`01`$. It sees both endpoints. By unique contact with their line, it misses the cycle vertices $`-1,2`$ and sees every other cycle vertex, since the cycle has no chord. If the length is at least seven, $`r`$ sees $`3,4,5`$, so it completes both $`34`$ and $`45`$. This contradicts uniqueness of the line through $`r`$ and vertex 4. Hence we have a pentagon.

The five edge completions see five distinct triples on the pentagon, each meeting every cycle edge. They are distinct zeros and pairwise noncollinear. Indeed each sees an endpoint on the line of any other completion and by unique contact cannot see that completion too. Each cycle vertex sees exactly three of these zeros by cyclic symmetry of the five triples. If the five zeros fit in a row, a cycle vertex could not be in it and would see three or four members of that row, contrary to the two or five contacts of Section 3.

Put the five zeros at the $`h`$'s in (1). Both centres must be halves, since every line through either has a zero and one of those lines is tight. The cycle vertices are $`D`$'s, the only points seeing exactly three of the $`h`$'s. Their five index pairs have disjointness graph a pentagon, so their intersection graph is also a pentagon. No index appears three times, which would give a triangle in the intersection graph. The ten incidences therefore use each of the five indices twice. These distinct pairs form a simple 2-regular graph on five indices, necessarily a five-cycle. Denote this index cycle by $`C`$.

### Excluding intermediate weights

Double the remaining coordinates and write

```math
 \alpha_i=2y_{u_i},\qquad \beta_i=2y_{v_i},\qquad
 \gamma_{ij}=2y_{D_{ij}},\qquad
 A=\{i:\alpha_i=1\},\qquad B'=\{i:\beta_i=1\}.
```

These coordinates lie in $`[0,1]`$. Both index sets are nonempty by tightness at the centres. We have

```math
 \alpha_i+\beta_j+\gamma_{ij}\le2\quad(i\ne j),\qquad
 \gamma_{ij}=1\quad(ij\in C).
 \tag{3}
```

If $`\gamma_{ij}\lt 1`$, no $`hDD`$ line through it is tight, so at least one of its two private orientations is tight. It follows that $`\gamma_{ij}=0`$ exactly when one index belongs to $`A`$ and the other to $`B'`$, in either order. No such distinct indices are adjacent on $`C`$.

We will vary the private coordinates strictly between zero and one, keeping fixed the zeros and ones in these doubled coordinates. We keep the centres and $`h`$'s fixed as well. Tight centre and $`hDD`$ equations involve only fixed values. On a tight private line with $`\gamma=0`$ both privates are fixed. With $`\gamma=1`$ the two private values sum to one, so they are either both fixed or both intermediate and must change oppositely. For $`0\lt\gamma_{ij}\lt 1`$, change it by the negative of the change in the private sum of a tight orientation. If both orientations are tight, they must give the same change. In that event both private sums exceed one, so all four private coordinates at $`i,j`$ are positive.

Suppose first that some $`i\in A,j\in B'`$ are distinct. They are nonadjacent on $`C`$. Every other index is adjacent to at least one of them and has a zero private coordinate by (3). Therefore the only pair that might have four positive private coordinates is $`ij`$, where $`\gamma_{ij}=0`$. No intermediate $`\gamma`$ has two tight orientations. Give every intermediate $`\alpha`$ change $`+1`$ and every intermediate $`\beta`$ change $`-1`$. These changes meet all the stated requirements.

Otherwise $`A=B'=\{i\}`$. At both cycle neighbours of $`i`$, the two private coordinates are zero by (3). The two remaining indices $`j,k`$ are adjacent on $`C`$. Give all intermediate private coordinates at $`j`$ change $`+1`$ and those at $`k`$ change $`-1`$. A tight equation with $`\gamma=1`$ and intermediate privates must join $`j,k`$. A double tight orientation with intermediate $`\gamma`$ can only join $`i`$ to one of $`j,k`$, since $`\gamma_{jk}=1`$. The two private values at that other index must then be equal, since both privates at $`i`$ are one. They change alike, as required.

If any intermediate private coordinate existed, these directions, with the compensating changes in the intermediate $`\gamma`$'s, would preserve every zero and tight equation of the original dual and give a nonzero perturbation. This contradicts extremality in $`\mathcal D`$. Once all private values are zero or one, a tight private orientation at an intermediate $`\gamma`$ is impossible by (3). Thus all doubled values are zero or one.

### Identifying the half patterns

Suppose first that both $`A`$ and $`B'`$ have size at least two. The neighbours on $`C`$ of any two adjacent indices in $`A`$ would exclude four indices from $`B'`$. Any two nonadjacent indices in $`A`$ exclude precisely the three other indices. Thus $`B'`$ consists of that nonadjacent pair, and interchanging the roles shows $`A=B'`$.

Otherwise exchange centres if necessary to take $`A=\{s\}`$. We must have $`s\in B'`$. If $`v_s`$ were zero, its centre line would be slack and a tight private line would require a half $`u_i`$ with $`i\ne s`$. Only the two nonneighbours $`j,k`$ of $`s`$ on $`C`$ can join $`s`$ in $`B'`$. Exactly one extra, say $`j`$, would leave the zero $`u_j`$ without a tight line. Its only possible opposite private half of distinct index is $`v_s`$ and $`\gamma_{js}=0`$.

We check the changes of centres for the remaining possibilities explicitly.

* If $`A=B'=\{s\}`$, no $`\gamma`$ vanishes. The halves are $`z,p,u_s,v_s`$ and the ten $`D`$'s, giving the fourteen halves type.
* If $`A=\{s\}`$ and $`B'=\{s,j,k\}`$, only $`D_{sj},D_{sk}`$ vanish among the pairs. Write $`\ell,m`$ for the other indices. Take $`z,D_{\ell m}`$ as new centres. They are noncollinear halves. Their five common neighbours are $`h_s,h_j,h_k,u_\ell,u_m`$, all zero. The only half seen by $`z`$ is $`u_s`$. Among the pairs disjoint from $`\ell m`$ only $`D_{jk}`$ is positive, and the private neighbours at $`\ell,m`$ and all $`h`$'s vanish. Thus $`D_{jk}`$ is the only half seen by $`D_{\ell m}`$. The two lines to these half neighbours both pass through $`h_s`$. In the new frame both private index sets are the same singleton. Every new $`D`$ is a half, since a zero there would need a tight private line with distinct half indices. This is again the fourteen halves type.
* If $`A=B'=\{i,j\}`$, exactly $`D_{ij}`$ vanishes among the pairs. Recenter at $`h_i,h_j`$. The new common neighbours are $`z,p`$ and the three pairs on $`I\setminus\{i,j\}`$. The private neighbours of $`h_i`$ are $`u_i,v_i`$ and $`D_{jk}`$ for $`k\notin\{i,j\}`$. Those of $`h_j`$ are $`u_j,v_j`$ and the corresponding $`D_{ik}`$. All fifteen listed points are halves, accounting for the original two centres, four private halves and nine positive pairs. All other entries vanish. This gives the fifteen halves type.

This exhausts the case with no high point and completes the list of possible maximal vertices.

## 8. Verifying the types and counting their orbits

We now verify feasibility, maximality and extremality for every type in the table. We also check its line sums. The values displayed include a coordinate of denominator $`d`$ in lowest terms in each case, and every coordinate is a multiple of $`1/d`$. This proves minimality of the stated common denominator.

We use two elementary observations about equations on graphs. On a connected graph with an odd cycle, equations requiring the endpoint values of every edge to sum to one force every value to be half. Indeed deviations from half change sign on each edge. Also, disjointness on the ten pairs of $`I`$ is connected, since two intersecting pairs have a common disjoint pair. It contains the pentagon of successively disjoint pairs

```math
                         13,\ 24,\ 15,\ 23,\ 45,\ 13 .
```

**The two indicators.** A line meets a clique in at most one point. For either maximal clique, every outside point sees a member, so lies on a line of sum one. Each selected point is the only nonzero on every incident line. The zeros and tight lines thus fix all coordinates. The row indicator is zero on matching lines and the five-set indicator in (1) is zero on private lines.

**The tight row.** Each ordered line has sum $`2/3+1/3`$ and each matching has three thirds. With the opposite row fixed at zero, the ordered equations in the two directions force all first-row values equal and all pair values equal to their complement. A matching fixes the latter at $`1/3`$.

**The tight point.** Unique contact gives sum one on every line. Put the unit at $`z`$ and choose any exterior point for $`p`$ in (1). Fix the zeros on the $`h`$'s and $`u`$'s. The first centre equations give the unit at $`z`$. The $`hDD`$ equations force all $`D`$ values to be halves by disjointness. The private equations then fix every $`v_j`$ at half and the other centre equations give $`y_p=1/2`$.

**Two units.** In (1) all centre and $`hDD`$ lines have sum one and cover every point. The private lines have sum half. The zero $`h,u,v`$ coordinates and tight centre lines fix the two units. The tight $`hDD`$ equations fix all halves by disjointness.

**Fourteen halves.** Each centre line has its centre and possibly a selected private neighbour at half. Every $`hDD`$ line has two halves. Each private line has its $`D`$ at half and at most one selected private neighbour since the indices differ. Thus the sums are half and one. Each zero $`h`$ is on a tight $`hDD`$. A zero private neighbour has a tight line with the opposite selected private neighbour and a $`D`$, since its index differs from $`s`$. Among the halves, the $`D`$'s induce the connected disjointness graph. Each selected private neighbour sees the four $`D`$'s involving $`s`$ and its own centre. Each centre sees only its selected private neighbour among the halves. Thus the graph on the halves is connected, contains an odd cycle and has just two degree-one points, the centres. Each edge of that graph gives a tight line with a zero, so every half lies on a tight line and is fixed by the edge equations.

**Fifteen halves.** Each centre line contains two halves, each $`hDD`$ line one and each private line two. All points lie on tight centre or private lines. The graph on the halves contains the paths $`u_i,h_i,v_i`$ and edges $`u_i v_j`$ for $`i\ne j`$, and these are all its edges. It is connected and contains the pentagon $`u_i,h_i,v_i,u_j,v_k,u_i`$ for three distinct indices $`i,j,k`$. Thus the zeros and tight lines force all halves. Precisely the five $`h`$'s have degree two in this graph.

**Triangle.** Every centre line has sum one. A private line has sum $`2/3`$ plus the weight of its pair. An $`hDD`$ line has sum $`2/3`$ plus the weight of at most one triangle pair, since the two pairs are disjoint. Each triangle pair lies on a tight private line. Each other pair is disjoint from some triangle pair and hence lies on a tight $`hDD`$. This proves maximality.

To see uniqueness, fix the zeros. The tight centre equations give $`y_{u_i}=y_{v_i}=1-y_{h_i}=\delta_i`$. For each triangle pair $`ab`$ and each $`i`$ off that pair, the line through $`h_i,D_{ab}`$ has a zero third point and is tight. Thus $`\delta_i=y_{D_{ab}}`$ for all three such indices. The three triples of indices so obtained overlap and cover $`I`$. All deficits and all triangle weights are equal. A tight private equation on a triangle pair makes the common value $`1/3`$.

This proves the line sum lemma. In particular its application in Section 2 includes the two integral types, where the allowed slack is one. No count of vertices or facets is needed for that application.

### Orbit sizes

Every line-preserving permutation preserves $`H`$ and $`G`$, and conversely their automorphisms preserve lines since these are the triangles of $`H`$. The frame operations are transitive within each type by Section 3. For types with two centres one can first place the centres in either order and then permute their five common neighbours. This also places any prescribed singleton index or triangle. Distinct types have distinct multisets of coordinate values, so the eight orbits remain distinct under the full automorphism group.

There are $`27\cdot16/2=216`$ unordered noncollinear pairs. Each lies in five rows, by the five possible full stars. Each row contains $`\binom62`$ pairs, giving $`216\cdot5/\binom62=72`$ rows. A tight row is determined by its six high points, since these determine the opposite row by its five contacts. There are therefore 72 vectors of each row type. There are 27 choices for the tight point. Each unextendible five-set determines its pair of centres and conversely, so there are 216 five-set indicators. The two units also determine a unique pair, with 216 choices.

For fourteen halves the two degree-one points recover the centres. The selected private neighbours determine their common index by the centre lines, giving five choices per pair, or 1,080 vectors. For fifteen halves the five degree-two points recover the $`h`$'s and thus the centres, giving 216 vectors. This count uses the recentered form, so no multiplicity from the original choices of two private indices enters. For the triangle type the five highs recover the centres. The three positive $`D`$'s then recover one of $`\binom53=10`$ triangles. This gives 2,160 vectors. In the order of the table the total number of maximal vertices is

```math
              72+216+72+27+216+1080+216+2160=4059 .
```

## 9. The stable set facets and the earlier enumeration

The stable sets of $`G`$, counted by cardinality from zero to three, give $`1+27+27\cdot10/2+45=208`$ vertices of $`Q`$. Its dimension is 27 by the origin and the unit vectors, which also show that each of the 27 nonnegativity inequalities defines a facet.

Every other facet has a supporting inequality $`y^\top x\le 1`$ with $`y\ge0`$. Indeed a negative coefficient would force every maximizing stable set to omit that coordinate, since deleting it increases the objective. The facet would then be the coordinate facet. For a nonzero nonnegative normal the maximum is positive by the unit vectors, so we can normalize it to one. Validity for such a normal is equivalent to $`y\in\mathcal D`$, by extension to lines.

The tight stable set indicators of a facet with right side one span the full space linearly. They affinely span a hyperplane missing the origin. In particular every coordinate occurs in a tight stable set and thus in a tight line. Further, if $`y`$ were the midpoint of two feasible normals, each of them would agree on every tight indicator, hence everywhere. We have a maximal vertex of $`\mathcal D`$.

Conversely, at a maximal vertex the tight line indicators and the coordinate vectors at the zeros span the full space by the uniqueness argument in Section 3. Each zero lies on a tight line. The indicator of that line minus the indicator of the line with this point deleted gives its coordinate vector, and both sets are tight. Thus the tight stable set indicators span the full space. Since they all lie at right side one, their affine span has dimension 26, proving the facet assertion. Consequently $`Q`$ has $`4059+27=4086`$ facets.

The facet enumeration was reported earlier at ZIB. Marc Pfetsch, *Polyhedral Computations. An Introduction to Porta and polymake*, slide 66, reports 4,086 facets for the Schläfli stable set polytope, <https://co-at-work.zib.de/berlin/download/slides/COatW-2005-10-05-Pfetsch-Polyhedra.pdf#page=66>. Martin Grötschel, *LP-IP Survey*, slides 43 and 45, records 208 input points, 4,086 output inequalities and examples, <https://co-at-work.zib.de/beijing/lectures/LS01-060925-LP-IP-Polyhedra/01M2-Polyhedra-Basics.pdf#page=43> and <https://co-at-work.zib.de/beijing/lectures/LS01-060925-LP-IP-Polyhedra/01M2-Polyhedra-Basics.pdf#page=45>. See also Grötschel, *Basics of polyhedral theory, flows and networks*, 20 December 2012, slides 48–50, <https://www.zib.de/userpage/groetschel/teaching/WS1213/121220Foliensatz1.pdf#page=48>.

Pfetsch mentions seven classes and Grötschel mentions eight. Our eight orbits are defined specifically by relabelling points in the normalized facet normals after excluding coordinate facets. We make no identification with the class conventions of those slides. The proof derives the list from the line equations and uses the slack of each individual line to round covers.
