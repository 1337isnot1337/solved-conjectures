# A sharp line bound for finite linear spaces

A finite linear space has $`v`$ points and $`b\ge 2`$ lines. Each line has at least two points and every pair of points lies on exactly one line. A near pencil has a line of size $`v-1`$ and the $`v-1`$ pairs joining its points to the remaining point. To **break** a line means to replace it by the lines of any finite linear space on its own points, leaving every other line unchanged.

**Theorem 1.** Let $`n\ge 3`$ be an integer and $`v=n^2+n+1`$. Exclude near pencils, projective planes of order $`n`$, and projective planes of order $`n`$ with one line broken. Then

```math
b\ge v+2n=n^2+3n+1.
```

**Theorem 2.** Under the same exclusions, for $`n\ge 5`$ the spaces with $`b=v+2n`$ are exactly those from constructions A, B and C below, up to isomorphism. In particular, equality is possible if and only if a projective plane of order $`n`$ or $`n+1`$ exists.

**Disjoint lines.** If two lines of size $`n+1`$ are disjoint, whether or not they are longest lines, the bound of Theorem 1 holds for every $`n\ge 3`$. For $`n\ge 5`$, equality in this problem occurs precisely in construction C. It is attainable exactly when a projective plane of order $`n+1`$ exists. For $`n\ge5`$ in the absence of such a plane, the bound increases by at least one. We do not determine the minimum above the bound.

These statements address Problems 1 and 5 of Erdős, Fowler, Sós and Wilson, *On 2-designs*, pp. 141–142, <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=11> and <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=12>. We use $`n`$ for their $`p`$. The pair axiom on p. 131 alone admits a single full line. We impose $`b\ge 2`$ as in the minimum-line discussion on p. 132, <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=2>.

## 1. The constructions

Write $`q=n+1`$, so $`v=q^2-q+1`$. We use a projective plane of order $`s`$ in its usual incidence sense. Each line has $`s+1`$ points, each point lies on $`s+1`$ lines, every pair of points determines a line and every pair of lines meets in one point. There are $`s^2+s+1`$ points and as many lines, by counting from one point and dually from one line.

**A. Two broken lines.** In a projective plane of order $`n`$, break two different lines, using exactly $`q`$ lines on the $`q`$ points of each. Each replacement is a near pencil or a projective plane, as proved in Section 2. Near pencils always suffice. The two original lines share only one point, so their replacements cover disjoint sets of pairs. Each adds $`q-1=n`$ lines. Exactly $`v-2`$ lines of size $`q`$ remain and any two of them meet. A single break leaves $`v-1`$ such lines.

For B and C take an affine plane of order $`q`$. Its $`q^2`$ points have $`q+1`$ parallel classes of lines, each a partition into $`q`$ sets of size $`q`$. Lines from different classes intersect once and any two points determine a line. Deleting one line of a projective plane of order $`q`$ and all its points gives such a plane. The points of the deleted line specify the classes. Conversely, adjoin one point to all lines in each class, distinct for different classes, and put these points on one new line. This restores the projective plane axioms.

Choose $`q-1=n`$ classes. For each chosen class make a **group** of $`q`$ new points, one for each affine line of that class. For each affine point $`t`$ make a **row** of $`n`$ entries, the points representing the chosen lines through $`t`$. Use the groups and rows as lines. Pairs in a group occur there, and pairs from different groups occur in exactly one row by affine intersection. There are $`nq=v-1`$ points and $`n+q^2=v+2n`$ lines.

**B. One common point.** Put one additional point in all the groups and in no row. Each old point belongs to exactly one group. The line sizes are $`q+1`$ and $`q-1`$.

**C. One or two marked points.** Take one affine line in an unused class, or take two, one in each unused class. For each such line add a distinct point to exactly the rows indexed by its points. In the two-line case also delete any one group entry from the group and all its rows. Each chosen-direction line meets each of the specified lines once. The two specified lines, when present, meet once. These facts give pair uniqueness for the new points, and deletion preserves it on the remaining points. Even after deletion each row has size at least $`n-1\ge 2`$, so no line disappears or coincides with another. At least $`n-1`$ groups remain as disjoint lines of size $`q`$.

All three constructions therefore have $`v`$ points and $`v+2n`$ lines. A near pencil and a plane both have $`v`$ lines. The counts of lines of size $`q`$ exclude a single break in A and B. A single break cannot have disjoint lines of size $`q`$, since all such lines are untouched plane lines. This also excludes it in C and proves that the disjoint-line hypothesis rules out all three exceptions in Theorem 1.

For a direct example for Problem 5, delete $`q-1`$ points of one affine line and discard its singleton trace. All other lines lose at most one point. This leaves $`q^2-q+1`$ points, $`q(q+1)-1`$ lines and $`q-1`$ disjoint intact lines in the original parallel class. Both this example and the two-break example are recorded by Metsch, *Linear Spaces with Few Lines*, Section 9, p. 86, <https://doi.org/10.1007/BFb0083254>.

The examples give sharpness at infinitely many orders. For instance, over the field of residues modulo any prime $`s`$, the one- and two-dimensional subspaces of a three-dimensional vector space, incident by inclusion, give the required projective plane. Two distinct one-spaces span a two-space and two distinct two-spaces intersect in a one-space. A two-space contains $`(s^2-1)/(s-1)=s+1`$ one-spaces, and passage to a quotient gives the same count through a point.

## 2. Two elementary facts about planes

A space on $`s^2+s+1`$ points with every line of size $`s+1`$, for $`s\ge 2`$, is a projective plane of order $`s`$. Counting the other points from any point gives degree $`s+1`$. From a point outside a line, joining it to all points of the line uses every line through it. Thus every two lines meet. There is a triangle, and the union of its sides has $`3s\lt s^2+s+1`$ points, so there is a fourth point on none of its sides.

We also need the line bound of de Bruijn and Erdős and its equality case, Theorem 1 of <https://www.renyi.hu/~p_erdos/1948-01.pdf#page=1>. Here is a proof for an arbitrary finite linear space with at least two lines. Every degree $`r_x`$ is at least two, since degree one forces the whole point set onto a line. For the real point-by-line incidence matrix $`T`$,

```math
TT^{\mathsf T}=H+\mathbf 1\mathbf 1^{\mathsf T},
\qquad H=\mathop{\mathrm{diag}}(r_x-1).
```

This matrix is positive definite. Hence there are at least as many lines as points. If the counts agree, $`T`$ is invertible and $`T^{\mathsf T}(TT^{\mathsf T})^{-1}T=I`$. By multiplication,

```math
(TT^{\mathsf T})^{-1}
=H^{-1}-\frac{uu^{\mathsf T}}{1+\mathbf 1^{\mathsf T}u},
\qquad u=H^{-1}\mathbf 1.
```

Two disjoint columns would have strictly negative inner product for this inverse matrix, since $`u`$ is positive. Thus any two lines meet. It follows that $`r_x=|L|`$ whenever $`x`$ lies off $`L`$.

If the union of two lines is the whole space, one of them must be a two-point line. Otherwise choose two points on each away from their intersection and match them by two cross lines. Each cross line consists only of its two endpoints, contradicting intersection. This gives a near pencil. If no two lines cover the space, a point outside any two shows they have equal size. Calling the common size $`s+1`$ gives degree $`s+1`$ everywhere and hence $`s^2+s+1`$ points. The case $`s=1`$ would be a triangle, already covered by two lines. The first fact now gives a projective plane.

## 3. Bounding the longest line

Assume the exclusions of Theorem 1 and $`b\le v+2n`$. We will prove that strict inequality is impossible, then classify equality for $`n\ge 5`$.

Fix a line of size $`k`$ and write $`N=v-k`$. There are at least two exterior points, since a full line is impossible and a line of size $`v-1`$ forces a near pencil. Joining each of two exterior points to the fixed line uses two families of $`k`$ lines, with at most one in common. Including the fixed line gives $`2k\le b`$. Since $`v+2n`$ is odd,

```math
k\le (n^2+3n)/2\le n^2.
```

Let $`m`$ count the other lines meeting the fixed line. For each let $`y`$ count its exterior points. Counting cross pairs and then ordered exterior pairs gives

```math
\sum y=kN,\qquad \sum y(y-1)\le N(N-1).
```

Summing $`(y-n)(y-n+1)\ge 0`$ gives

```math
n(n-1)m\ge f(k),\qquad
f(k)=(v-k)\big((2n-1)k-(v-1)\big).
```

The relevant comparisons are

```math
\begin{aligned}
f(n+2)&=n(n-1)(n^2+3n)-2(n-1),
\\ f(k)-f(n+2)&=(k-n-2)\big((2n-1)(n^2-k)+n^2-n+1\big).
\end{aligned}
```

For $`k\ge n+3`$ the second expression is at least $`n^2-n+1>2(n-1)`$, impossible since $`m\le b-1\le n^2+3n`$. For $`k=n+2`$ we have $`m\ge n^2+3n-2/n`$. Integrality forces $`m=b-1=n^2+3n`$. Thus every line has size at most $`q+1`$, and a line of size $`q+1`$ occurs only at equality and meets every other line.

Let $`r_x`$ denote the degree of $`x`$ and $`E=\sum_x(r_x-q)`$. Counting incidences and ordered point pairs over all lines $`L`$ gives

```math
\begin{aligned}
0&\le\sum_L (|L|-n)(|L|-q)
 \\ &=v(v-1)-2n(vq+E)+nqb
 \\ &=nq(b-v)-2nE.
\end{aligned}
```

In particular $`E\le q(b-v)/2\le v-1`$. If $`E=v-1`$, every line has size $`n`$ or $`q`$.

## 4. A rank bound for intersecting lines

Choose any $`G`$ pairwise intersecting lines of size $`q`$. Write $`C`$ for their incidence columns, $`B`$ for the remaining $`K=b-G`$ columns and $`J`$ for an all-ones matrix of the indicated dimensions. Put $`M=nI_v+J_v`$. As $`C^{\mathsf T}C=nI_G+J_G`$ and $`n+v=q^2`$,

```math
C^{\mathsf T} M^{-1} C
=\frac1n C^{\mathsf T}(I_v-J_v/q^2)C=I_G.
```

Thus the columns of $`M^{-1/2}C`$ are orthonormal. In particular $`D=v-G\ge 0`$, and

```math
W=M-CC^{\mathsf T}
=M^{1/2}\big(I_v-M^{-1/2}CC^{\mathsf T}M^{-1/2}\big)M^{1/2}
```

is positive semidefinite, since the middle factor is an orthogonal projection. The full incidence matrix gives

```math
BB^{\mathsf T}=W+\mathop{\mathrm{diag}}(r_x-q).
```

The principal submatrix on points with $`r_x>q`$ is positive definite. Their number is therefore at most $`K`$. The intersection hypothesis on the chosen columns matters. For two disjoint lines of size $`q`$ their inner product under $`M^{-1}`$ would be $`-1/n`$.

## 5. Three points of minimum degree

Suppose every line has size at most $`q`$. The lines through $`x`$ partition the $`nq`$ other points after removing $`x`$. Thus $`r_x\ge q`$, with equality precisely when all these lines have size $`q`$. Call such points regular and write $`R`$ for their number, $`F=v-R`$. Then

```math
F\le E\le q(b-v)/2.
```

At equality $`b=v+2n`$ this gives $`R\ge 1`$. For $`b\le v+2n-1`$ it gives $`R\ge(n+3)/2\ge 3`$.

In this section assume $`R\ge 3`$. Select all lines through at least one regular point. Each meets every line of size $`q`$, since a regular point outside such a line uses all its $`q`$ joins to that line. Section 4 applies. Three regular points alone supply at least $`3q-3`$ distinct lines by inclusion and exclusion. Hence

```math
D\le v-3n=(n-1)^2,\qquad F\le K=D+b-v\le D+2n.
```

Let $`c_x`$ be the row sum of $`C`$ at $`x`$ and $`s_x=q-c_x`$. Each selected line through $`x`$ accounts for $`n`$ distinct other points. Thus $`s_x\ge 0`$, and $`s_x=0`$ exactly at the regular points, since $`q`$ selected lines exhaust all neighbors. Counting selected incidences and ordered intersections gives $`\sum c_x=qG`$ and $`\sum c_x(c_x-1)=G(G-1)`$. Substitution gives

```math
\sum_x s_x=qD,\qquad
\sum_x s_x(s_x-1)=D(D-1),\qquad
\sum_x s_x^2=D(D+n).
```

Summing $`\mathbf 1_{s>0}\ge s-\binom{s}{2}`$ over these nonnegative integers, and applying Cauchy–Schwarz on their support, yield

```math
F\ge qD-\binom D2,\qquad
F\ge \frac{q^2D}{D+n}.
```

For the second inequality, $`D=0`$ is immediate. Otherwise one can cancel $`D`$ after applying Cauchy–Schwarz.

For $`n\ge4`$ the first inequality rules out $`D=3`$, since $`3n>3+2n`$. The second and $`F\le D+2n`$ imply

```math
g(D)=D(n^2-n+1-D)-2n^2\le 0.
```

On $`[4,(n-1)^2]`$ this concave quadratic is positive. Its endpoint values are $`2n^2-4n-12`$ and $`n(n^2-4n+1)`$, both positive for $`n\ge4`$. For $`n=3`$ we only need the strict case $`b\le v+2n-1`$. Here $`D\le4`$, and at $`D=3,4`$ the integer bound gives $`F\ge 9,10`$ respectively, exceeding $`D+5`$. In all required cases $`D\le2`$.

### Reconstructing the missing pairs

Call a pair missing if no selected line contains it. Each point $`x`$ has exactly $`ns_x`$ missing neighbors. The matrix $`W`$ has diagonal $`s_x`$ and off-diagonal entries equal to one on missing pairs and zero elsewhere.

If $`D=0`$ there are no missing pairs, giving a plane by Section 2. If $`D=1`$, the moments give $`q`$ points with $`s_x=1`$ and all other values zero. Exactly the pairs within this set are missing. Adding it as one line gives a plane, while the original remaining lines form a break of this line. A sole remaining line would make its points regular. Both possibilities are excluded.

If $`D=2`$, there is one point $`z`$ with $`s_z=2`$, exactly $`2n`$ points with $`s_x=1`$, and all other values vanish. The missing neighbors of $`z`$ are precisely those $`2n`$ points. Represent $`W`$ as a Gram matrix. The $`2n`$ vectors at these points are unit vectors. Since unit vectors coincide exactly when their inner product is one, distinct points in this set form a missing pair exactly when their vectors coincide. Each class of equal vectors has size $`n`$ because each such point has $`n`$ missing neighbors including $`z`$.

The missing pairs therefore form two complete graphs of size $`q`$ sharing just $`z`$. Every remaining line lies in exactly one of them. Neither can be filled by just one line, since that would make its points other than $`z`$ regular. By Section 2 each requires at least $`q`$ lines. Consequently

```math
2q\le K=2+b-v\le 2+2n=2q.
```

This forces $`b=v+2n`$. Filling the two graphs with their whole vertex sets instead gives a plane by Section 2. The given space is exactly construction A.

This proves Theorem 1. Indeed, under strict inequality Section 3 rules out any line of size $`q+1`$, and then at least three points are regular. For the remainder assume $`b=v+2n`$ and $`n\ge5`$.

## 6. The remaining degree patterns

We reduce the remaining cases to groups and rows. In one case we obtain construction B after completing the rows in Section 8. In the others we find one or two points of degree $`q`$, called marks, with every other degree $`q+1`$, and a line of size $`q`$ containing no mark.

### All lines have at most n + 1 points

Only $`R=1,2`$ remain. Mark the regular points. Every other degree is $`q+1`$. Indeed, if one were larger, $`E\le v-1`$ would force $`R=2`$, $`E=v-1`$ and one degree $`q+2`$. All line sizes would be $`n`$ or $`q`$ by Section 3. But at every point we have

```math
\sum_{L\ni x}(q-|L|)=n(r_x-q),
```

since the lines through it cover the other $`nq`$ points once. At the point of degree $`q+2`$ this sum would be $`2n>q+2`$, an impossibility.

At each unmarked point the sum is $`n`$ over $`n+2`$ lines, so at least two lines have size $`q`$. If there are two marks choose an unmarked point on their join. If there is one mark choose any unmarked point. In either case at most one of the lines through the chosen point contains a mark, as required.

### Some line has n + 2 points

Let $`L`$ have size $`q+1`$. By Section 3 every other line meets $`L`$. Thus every outside point has degree $`q+1`$. For each $`y\in L`$ the lines through $`y`$ other than $`L`$, with $`y`$ removed, partition the $`n^2-1`$ outside points into $`m_y=r_y-1`$ nonempty parts. Parts from different partitions meet in at most one point. Hence a part has size at most the number of parts in any other partition. Also

```math
m_y\ge (n^2-1)/(n+1)=n-1,\qquad
\sum_{y\in L}m_y=b-1=(n+2)(n+1)-2.
```

If $`m_y=n-1`$ for some $`y`$, all its parts have size $`n+1`$. Every other partition then has at least $`n+1`$ parts, hence exactly that many by the sum. All these parts have size $`n-1`$, by comparison with the first partition and their total size. Remove $`y`$ from its $`n`$ lines, including $`L`$, to obtain disjoint groups of size $`q`$ covering all remaining points. Every line avoiding $`y`$ has size $`n`$ and meets each group at most once, hence exactly once. These $`q^2`$ rows cover every cross-group pair uniquely. Section 8 supplies the affine plane, and restoring $`y`$ gives B.

Otherwise the minimum of the $`m_y`$ is $`n`$ and occurs $`h\ge2`$ times, by the sum. Every part has size at most $`n`$, by comparison with a different minimum partition. Each minimum partition has one part of size $`n-1`$ and $`n-1`$ parts of size $`n`$. For the latter parts restore their centers $`y`$ and select the resulting $`h(n-1)`$ lines of size $`q`$. Two selected lines with the same center meet there. A part of size $`n`$ meets every part of each other minimum partition, so selected lines with different centers meet too.

Apply Section 4 to this selection, omitting $`L`$. The $`h`$ centers have degree $`q`$, and every other degree exceeds $`q`$. On the centers the principal submatrix of $`W`$ is $`I_h+J_h`$, since each is on $`n-1`$ selected lines and none of these lines joins two centers. Thus $`BB^{\mathsf T}`$ is positive definite on the full point space. Indeed a vector with zero quadratic form would have to vanish off the centers by the diagonal term and then on the centers by this principal submatrix. It follows that

```math
v\le b-h(n-1),\qquad h(n-1)\le 2n.
```

Therefore $`h=2`$. The sum of the $`m_y`$ forces every other $`m_y=n+1`$. Mark the two centers of degree $`q`$. All other points have degree $`q+1`$.

Take an outside point in the short part of a minimum partition. Its incident lines have size at most $`q`$, since all parts have size at most $`n`$. The sum formula above gives at least two incident lines of size $`q`$. Its line to the center of the short part has size $`n`$, so at most one of these two lines contains a mark. This finishes the reduction.

### Relation to previous embedding theorems

In the common-point case just found, the exceptional point has degree $`q-1`$. Every other point has degree $`q+1`$, by the partition counts. In the marked cases the only exceptions to degree $`q+1`$ are the one or two marks. At $`v=q^2-q+1`$ and $`b=q^2+q-1`$ these degree patterns already imply an embedding in a projective plane of order $`q`$ by L. M. Batten's theorem, <https://doi.org/10.1017/S1446788700034595>. For one exception J. Totten's theorem suffices, <https://doi.org/10.1017/S1446788700013331>. The point of Sections 3–6 is to force the alternatives, including the degree restriction needed for these theorems. We derive the remaining constructions directly.

## 7. Recovering the groups with marks present

Let $`a\in\{1,2\}`$ be the number of marks and let $`A`$ be a line of size $`q`$ containing none. Each of its points has degree $`q+1`$, so $`q^2`$ other lines meet it. Exactly $`b-1-q^2=n-1`$ lines miss it. Each point off $`A`$ uses $`q`$ joins to $`A`$. Thus each unmarked point off $`A`$ lies on exactly one of the lines missing it, and each mark on none. Those lines have size at most $`q`$ by Section 3. They partition $`n^2-a`$ points, with capacity $`(n-1)q=n^2-1`$. Together with $`A`$ they give $`n`$ groups, all of size $`q`$ except one of size $`q-1`$ if there are two marks.

Each intact group meets every nongroup line, since its $`n-1`$ companion groups already exhaust the lines missing it by the same count. Form $`q^2`$ rows from the nongroup lines by removing the marks. If a group is short, its $`q-1`$ entries occur in $`q`$ rows each, so exactly $`q`$ rows miss it. Add a new entry to the group and to each row missing it. Every row now contains one entry from each group. Pairs of old entries from different groups occur once. Each point of an intact group belongs to $`q`$ rows, exactly $`q-1`$ of which met the short group, so pairs involving the new entry occur once too. The rows remain distinct, since two intact groups already distinguish them by pair uniqueness.

For each mark, its $`q`$ original lines yield pairwise disjoint rows. No old entry can repeat since those lines shared the mark. If a new entry was needed, exactly one of the lines missed the short group, by joining the mark to its $`q-1`$ points. With two marks their two families share exactly one row, the join of the marks. Section 8 shows that each family is a line in an added parallel class, with the two classes distinct when there are two marks. Reversing this procedure is exactly C.

## 8. Completing the rows to a plane

We have $`q^2`$ rows on $`q-1`$ groups of $`q`$ entries each. A row contains one entry per group and every pair from different groups occurs in one row. Regard rows as points and the rows containing any fixed entry as a line. Each such line has size $`q`$, by pairing its entry with those of a second group. Each group supplies a parallel class. Two different rows agree in at most one entry.

The completion needed here is the case of $`q-3`$ mutually orthogonal Latin squares of order $`q`$ in Shrikhande's theorem, <https://www.renyi.hu/~mweiner/shrikhande.pdf#page=3>. Two groups index the cells and each further group supplies a square. We give the argument to track all prescribed families of rows.

Join two different rows in a graph if they have **no** entry in common. Each row agrees with $`(q-1)^2`$ other rows, so the graph has degree $`q^2-1-(q-1)^2=2(q-1)`$.

* For adjacent rows, $`(q-1)(q-2)`$ rows agree with both, by choosing an entry from each in different groups. No row is counted twice. Thus the number of common neighbors is $`q^2-2-2(q-1)^2+(q-1)(q-2)=q-2`$.
* For distinct nonadjacent rows, count each row as agreeing with itself. The two agreement sets intersect in the $`q`$ rows having the shared entry and $`(q-2)(q-3)`$ rows obtained by choosing distinct other groups. Taking the complement of the union gives $`q^2-2(1+(q-1)^2)+q+(q-2)(q-3)=2`$ common neighbors.

At any vertex the induced graph on its neighbors is $`(q-2)`$-regular on $`2(q-1)`$ vertices. If three vertices in it were pairwise nonadjacent, their closed neighborhoods within it would each have size $`q-1`$ and intersect pairwise in at most one vertex, since the center is already a common neighbor outside. Their union would have size at least $`3(q-1)-3>2(q-1)`$ for $`q>4`$, a contradiction. The complementary graph on this neighborhood is therefore triangle-free and $`(q-1)`$-regular.

A triangle-free $`d`$-regular graph on $`2d`$ vertices with $`d>0`$ is complete bipartite. The two neighborhoods at the ends of an edge are independent and disjoint, and together contain every vertex. Regularity gives every cross edge. It follows that each neighborhood in our original graph splits into two cliques of size $`q-1`$ with no edges between them.

Consequently each edge lies in a unique maximal clique of size $`q`$, and each vertex lies in exactly two such cliques. There are $`2q`$ cliques by incidence counting. Two distinct ones meet in at most one vertex. Their intersection graph is $`q`$-regular, since each vertex of a clique belongs to one other clique. It is triangle-free. Three cliques cannot meet at a single vertex, and three distinct pairwise intersections would form a triangle in the original graph. Such a triangle lies in one maximal clique by the neighborhood splitting, contradicting uniqueness on each edge.

The intersection graph is therefore complete bipartite, with $`q`$ cliques on each side. Each side is a parallel class of new lines. Each new line meets each old line once, since its $`q`$ rows use distinct entries in each group. Every pair of rows is now joined exactly once, by its shared entry or by its unique clique. This is an affine plane of order $`q`$. Any prescribed family of $`q`$ pairwise disjoint rows is a clique of size $`q`$ and hence one of the new lines. Two such families intersecting once lie in different classes.

This proves the completion used in Sections 6 and 7. The constructions in Section 1 now give both directions of Theorem 2. Only C has disjoint lines of size $`q`$, which proves the stated consequence for Problem 5.
