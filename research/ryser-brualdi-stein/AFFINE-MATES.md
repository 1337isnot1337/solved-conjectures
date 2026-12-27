# Partitions into transversals over large affine blocks

This is a structural result toward [the all-orders Latin square problem](https://github.com/1337isnot1337/solved-conjectures/issues/2443). It gives full transversals for a class of extensions without requiring a near-transversal in the base. There is no conclusion for a square without the indicated block structure.

## Results

Let $p$ be prime. Fix a Latin square $L$ of order $`n\ge 2`$. Its lines are its rows, columns and symbol classes. Label each line fiber by $`V=\mathbb F_p^d`$ of size $`q=p^d`$. Replace each cell $v$ by a block of the form

```math
z=A_v x+B_v y+t_v,
```

with $`A_v,B_v`$ invertible linear maps on $V$ and $`t_v\in V`$. The data can vary independently from block to block. The extension is a Latin square of order $nq$. A full transversal meets every line exactly once. A partition of the square into full transversals gives an orthogonal mate by putting one new symbol on each part.

**Theorem 1.** Assume $n$ is odd or $p=2$. If the block size satisfies

```math
q\ge 128p n^3,
```

the extension has an orthogonal mate. There is also a smaller threshold for a base of prime power order in matching characteristic. When $`n=p^s`$ with $`s\ge1`$, it suffices to have $`d\ge 3s`$.

**Theorem 2.** For $`k=p^s`$, $`s\ge 1`$, suppose $L$ has a $k$-plex, a set of cells meeting every line exactly $k$ times. If $`d\ge 3s`$, the blocks over that set partition into $kq$ full transversals of the extension. For instance any 2-plex suffices for $2q$ disjoint full transversals in characteristic two when $`q\ge8`$. A partition of the base into 2-plexes then gives an orthogonal mate.

The parity condition in Theorem 1 cannot be dropped for general bases. For even $n$ take the cyclic addition table. A full transversal would project to nonnegative multiplicities of constant line sum $q$. Summing the row-plus-column rule modulo $n$ would give $`q\sum_{i=0}^{n-1}i=0`$ modulo $n$, which fails for odd $q$. A near-transversal is a separate question.

## From a partition of the base multiplicities to full transversals

Let $D$ be a set of cells with $h$ cells on every line. We will take $D$ to be a $k$-plex or the whole square. Suppose there are $h$ nonnegative integer arrays $`M_1,\ldots,M_h`$ supported on $D$, each with line sums $k$, and satisfying

```math
\sum_{j=1}^h M_j=k\,\mathbf 1_D.
```

Here and below, replicas of the same cell in a multiset are distinguished. For a $k$-plex we can take $h=k$ copies of its indicator. We will give sufficient conditions on $q$ to partition the blocks over $D$ into $hq$ full transversals.

### Splitting each line into labels

Give each line $k$ labels from $`U=\mathbb F_p^s`$. Replace every cell in $D$ by the $k^3$ triples of labels on its three lines. These triples can be partitioned into $`hk^2`$ classes, each meeting every labeled line once.

Here is the detachment argument, a special case of the method in [Bahmanian, Theorem 3.1](https://arxiv.org/abs/1710.03847). Start with $k^2$ differently colored copies of each $M_j$, one color per copy. Each base cell in $D$ has multiplicity $k^3$. Each line has $k$ occurrences per color. Split the lines into labels one at a time. Maintain the rule that a given cell with labels already specified on $b$ of its lines occurs $`k^{3-b}`$ times for each choice of those labels, across all colors.

At a line to be split, group its occurrences by base cell and already assigned labels. Every group has size divisible by $k$, since $`b\le2`$. Divide each group into packets of size $k$. Form a bipartite multigraph with colors on the left and packets on the right, one edge per occurrence. Both sides have degree $k$. Split its edges into $k$ perfect matchings by repeated applications of Hall's theorem. Use those matchings as the labels at this line. Each color sees each label once, and so does each packet. This maintains the rule, and after the last line every triple occurs exactly once.

### Linear maps on the fibers

Assign to each line a surjective linear map $`V\to U`$. We use its values as the $k$ labels above. At a cell of $D$, normalize the coordinates by $`X=A_v x`$, $`Y=B_v y`$, $`Z=z-t_v`$, so $Z=X+Y$. In these coordinates write $R,C,S$ for the three resulting linear maps, using the linear part for the symbol label. Thus the symbol label is $`SZ+S t_v`$.

We require the three $s$-dimensional row spaces in $`V^*`$ to be pairwise disjoint except for zero. It suffices that

```math
d\ge 2s,\qquad p^d\ge 2h\,p^{2s-1}.
```

Choose one covector at a time, finishing each line before the next. A new covector must avoid the span of the previously chosen covectors on its line together with those of each single other line at each incident cell. Take these spans in the normalized coordinates, pulling each forbidden space back by the invertible change of coordinates at that cell. There are at most $2h$ such subspaces, each of dimension at most $`2s-1`$. Their union is proper even at equality in the size bound, since all contain zero. This proves the assertion.

In characteristic two with $`d=2s+1`$ we will use only $`s=1,h=2`$. In that case choose the three covectors at each incident cell linearly independent. Each choice avoids at most two subspaces of dimension at most two in dimension three, which is possible by the same argument.

### A transversal inside each triple of labels

We claim that there is a linear map $P$ on $V$ with $P$ and $I+P$ invertible, satisfying

```math
C P=R,\qquad S(I+P)=R.
```

For the dual map on the span $W$ of the rows of $C,S$, prescribe

```math
C_i\longmapsto R_i,\qquad S_i\longmapsto R_i-S_i
\quad (1\le i\le s).
```

This partial map $F$ is injective by disjointness of the row spaces of $R,S$. Also $I+F$ is injective there by disjointness for $R,C$. We give the extension argument to account for the small fields.

If $F(W)=W$, extend by a scalar different from zero and $-1$ on a complement in odd characteristic. In characteristic two use multiplication by an element other than zero and one in a field of the complement's dimension over $`\mathbb F_2`$ when that dimension is at least two. A zero-dimensional complement requires no extension. The remaining case of a one-dimensional complement in characteristic two has been excluded by the stronger independence choice above.

If $`F(W)\ne W`$ and $W$ has codimension at least two, take $`y\in F(W)\setminus W`$, then choose $`x\notin W+\langle y\rangle`$. Give $F(x)$ any value outside

```math
F(W)\ \cup\ \bigl(-x+(I+F)(W)\bigr).
```

These two proper affine subspaces leave room by the dimension bound. The two injectivity conditions persist, and $y$ witnesses that the new space is still not invariant. Continue up to codimension one. For that last step take any $`x\notin W`$. The two forbidden hyperplanes have distinct directions, since equality $`F(W)=(I+F)(W)`$ would imply $`W\subseteq F(W)`$. Thus their union is still proper. The completed dual map gives the required $P$.

Now fix labels $`\alpha,\beta,\gamma`$ on a base cell. Put $`\gamma'=\gamma-S t_v`$. For each solution $u$ of

```math
C u=\beta-\alpha,\qquad S u=\gamma'-\alpha
```

take all points with $`R X=\alpha`$, $`Y=P X+u`$ and $`Z=X+Y`$. There are $`q/k^2`$ choices of $u$ by independence of the rows of $C,S$. Each choice gives a matching of size $`q/k`$ covering each of the three labeled fibers exactly once. Indeed the equations give the desired labels, and invertibility gives distinct entries in each coordinate. Every point with these labels occurs once, since it determines $`u=Y-PX`$.

For each class from the detachment, number these local matchings in each labeled triple in any order. Take their unions over the class at each fixed number. They give $`q/k^2`$ full transversals. Across all $`hk^2`$ classes they partition the required blocks. With $h=k$ the dimension bounds hold for $`d\ge3s`$, including the special case $`p=2,s=1,d=3`$. This proves Theorem 2. Taking the entire square when $n=k$ proves the prime power assertion in Theorem 1.

## Constructing the multiplicities for an arbitrary base

Suppose $`k\ge 8n`$ and $`\gcd(2,n)\mid k`$. Choose $`0\le t\lt n`$ such that $`k=bn-2t`$ for an integer $b$. If $t=0$, take $n$ copies of the constant array $b$. Otherwise $`b\ge9`$.

Select any $t$ rows. Split their cells into $n$ sets $D_j$ such that each set contains one cell of each selected row and at most four of each column and each symbol. To do this, assign the rows successively. At the next row, match its cells to the sets. Forbid an assignment if the set already has four cells of that column or four of that symbol. After $i$ rows each set excludes at most $`2\lfloor i/4\rfloor`$ cells. Each cell is forbidden in at most that many sets, since each column and symbol has occurred exactly $i$ times. The allowed bipartite graph has minimum degree at least $n/2$, hence a perfect matching by Hall's theorem.

Use the signed 2-weight of [Pula, Theorem 3](https://arxiv.org/pdf/1008.0176#page=4). For a base cell $v$, put

```math
W_v=\sum_{e\ni v}\mathbf 1_e-n\mathbf 1_{\{v\}}.
```

Every line sum of $W_v$ is two. Indeed, a line through $v$ gets $n+2-n$, and any other line meets exactly two of the three lines at $v$ once each. Summing $W_v$ over any entire row gives the constant array two.

Define $`M_j=b\mathbf 1-\sum_{v\in D_j} W_v`$. Its entries are nonnegative since at any cell the three positive incidence counts being subtracted total at most $`1+4+4=9`$. Its line sums are $`bn-2t=k`$. Summing over $j$ gives the constant array $`nb-2t=k`$ as required.

Finally take $`k=p^s`$ to be the first power at least $8n$. Then $`k\lt 8pn`$, and the parity assumption ensures $`\gcd(2,n)\mid k`$. If $`q\ge 128p n^3`$, then $`q\gt 2nk^2/p`$. In particular $`q\gt p^{2s-1}`$, so $`d\ge2s`$. For $p=2$ the strict inequality $`q\gt nk^2`$ gives $`d\ge2s+2`$. Thus the construction with $h=n$ applies.
