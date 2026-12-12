# Automatic completion of a 75-row strip

*Conway 99, 12 December 2026. Computer-assisted reduction. No independent or Lean verification.*

Fix a root $r$, its 14 neighbors and their seven mate pairs. Prescribe the 84 outer labels, one for each unordered pair of nonmates. The star rows specify incidence with these labels, the root edges and the seven mate edges. Select mates $p,q$ and let $C$ be the twelve other neighbors.

- Let $W$ consist of the 60 labels contained in $C$.
- Hide the twelve $`X_i=\{p,i\}`$ and the twelve $`Y_i=\{q,i\}`$ for $`i\in C`$.

Put $`K=\{r,p,q\}\cup C\cup W`$. Ask for just the 75 rows $`[A\ B]`$ on $K$, with columns in $K$ and in the hidden set, respectively. Require the prescribed star rows, binary entries, $A$ symmetric with zero diagonal, row sums 14, and

```math
A^2+A+BB^\top=12I+2J,\qquad
(A+I)B\le 2J,\qquad
B^\top B\le 12I+2J.
```

The inequalities are entrywise. They allow a common-neighbor count of two on a hidden pair without deciding adjacency there.

**Theorem.** Every such strip extends to exactly one full Conway graph on these labels. The missing block $D$ consists of one perfect matching inside each half and one across the halves. Its formula is

```math
D=\bigl(2J-B^\top(A+I)\bigr)B(B^\top B)^{-1}.
```

A full graph supplies a strip. The labels at a root are forced because every neighbor has one mate, every outer vertex sees two nonmates, and each pair of nonmates has exactly one common neighbor other than the root. The substantive direction is **existence** of a binary completion from the strip constraints alone. The proof has a finite classification step independent of the unknown strip. I do not know whether a strip exists.

## Forcing the rational completion

The equation at $p$ and a vertex of $W$ forces two contacts in $X$, and likewise two in $Y$. Each $C$ row of $B$ has one in each half with the same index. Put $`d=B\mathbf1`$. Its values at $r$, the two mates, $C$ and $W$ are respectively $0,12,2,4$. Counting the known neighbors of each kind gives $`Ad=48\mathbf1-3d`$. In particular each $W$ row sees two $C$ and eight $W$ vertices in $A$.

Multiplying the known equation by $\mathbf1$ gives $`Bv=0`$ for $`v=B^\top\mathbf1-12\mathbf1`$. Also $`\mathbf1^\top v=0`$ by the sum of $d$, and $`B^\top d=4B^\top\mathbf1+6\mathbf1`$ by the star contacts. Taking the inner product with $v$ gives $`4v^\top v=0`$. Hence every hidden vertex sees ten vertices of $W$.

Two distinct $X$ columns already meet at $p$, so by the cap they meet in $W$ at most once. The 60 pairs in $X$ supplied by $W$ form a simple 10-regular graph, hence omit a perfect matching $M$. Similarly $Y$ omits $N$. Reorder the halves independently so that both matchings pair consecutive positions. The $C$ rows then give some bijection between the halves. Write

```math
G=B^\top B,\qquad L=12I+2J-G=
\begin{pmatrix}2I+M&H\\ H^\top&2I+N\end{pmatrix}.
```

$L$ is nonnegative with row sums six. Thus $H$ has row and column sums three and $G$ is positive definite.

Write $`F=2J-B^\top(A+I)`$. The matrix $BF$ is symmetric. Indeed $`[A,BB^\top]=2(\mathbf1d^\top-d\mathbf1^\top)`$ by the known equation with $`[P,Q]=PQ-QP`$. Symmetry and full column rank of $B$ imply $`F\ker B^\top=0`$. Thus $`DB^\top=F`$ for the unique rational matrix in the theorem. Since $`BDB^\top`$ is symmetric, so is $D$. The columns of $F$ at $p,q$ are both all ones. Hence $D$ sums to one on each half in each row.

The full symmetric matrix $T$ with bottom block $D$ has row sums 14. Therefore $`T^2+T-12I-2J`$ commutes with $T$. Its known and mixed blocks vanish, so $`B(D^2+D-L)=0`$. Consequently

```math
D^2+D=L,\qquad 4L+I=(2D+I)^2.
```

The last matrix is positive definite since its determinant is odd. No binary assumption about $D$ has been used.

## Tests for the hidden contacts

For any row of $B$, regard its transpose $y$ as a contact and let $`z=Dy`$. Then $z$ is integral with $`0\le z\le2\mathbf1-y`$ by the mixed cap and the formula for $F$. Its weight on each side equals the total weight of $y$. For any two contacts with images $`(y,z),(u,v)`$ and integers $`j\ge0`$, symmetry, commutation with $L$ and the quadratic give

```math
y^\top L^j v=z^\top L^j u,\qquad
(z+y)^\top L^j v=y^\top L^{j+1}u.
```

We use only necessary conditions. A $C$ contact uses one position per half where the corresponding entry of $H$ is at most one. A $W$ contact uses two positions in each half, never mates under $M,N$. Every allowed unordered pair on either side occurs exactly once among the $W$ contacts.

### Cross blocks

Let $`K_0=4L+I`$. Taking the Schur complement of $`9I+4N`$ and multiplying by 65 yields

```math
Z=65(9I+4M)-16H(9I-4N)H^\top.
```

Its row sums are 125, so $`12Z-125J`$ is positive semidefinite. The program [blocks.cpp](blocks.cpp) enumerates $H$ by rows from nonnegative compositions of three with nonnegative $Z$ diagonal. No row with a three qualifies. It enforces column capacities and the following ordering necessary for a row-major lexicographic maximum under permutations of pairs and swaps within pairs, independently on both sides.

- Rows decrease weakly within each mate pair, and row pairs decrease weakly as concatenations.
- Columns within each pair decrease weakly as strings read down the selected rows. Column pairs decrease weakly as **interleaved** strings, reading both digits of row one, then both digits of row two, and so on.

These are necessary because each individual swap could otherwise increase the full row-major string. Column prefix comparisons are decisive only once the prefixes differ.

The elimination uses only signed integers. Begin with $`65536(12Z-125J)`$. For each pivot use the ordinary Schur update with every quotient truncated toward zero and add $12I$ to the new trailing matrix. The entrywise errors have absolute value below one. Their symmetric matrix on at most eleven sites has operator norm below twelve. Thus a semidefinite input with positive first pivot always gives strictly positive subsequent pivots. The first diagonal, if nonnegative, is positive by the residue of 125 modulo 12. The code evaluates these updates lazily when each row becomes available. It can stop on a nonpositive running diagonal or an off-diagonal of magnitude above 300 million. Indeed the diagonal of $Z$ is at most 281, and each step increases a running diagonal by at most twelve. Cauchy–Schwarz gives the same bound on off-diagonals. Products are bounded by $`(3\cdot10^8)^2`$ and at most eleven such quotients enter a running value, safely within signed 64 bits.

The program [rows.py](rows.py) stores the full $L$ after a color-preserving permutation chosen by nauty, allowing also interchange of the two halves. This can discard a matrix only for an explicit permutation equivalence. The determinant of $`K_0`$ must be a square since $`2D+I`$ is rational. Moreover, if an irreducible factor $f$ of the characteristic polynomial of $`K_0`$ occurs with odd multiplicity, $`f(t^2)`$ must be reducible over the rationals. Indeed $`\det(t^2I-K_0)`$ is the product of the characteristic polynomials of $`2D+I`$ and its negative. Any irreducible even factor occurs equally often in the two. Also $`f(t^2)`$ is separable because $`f(0)\ne0`$.

This leaves 131 matrices from 108,336 generated blocks and 3,714 classes.

### Contacts at the twelve letters

For each remaining $H$, [contacts.cpp](contacts.cpp) enumerates $C$ contacts and their possible images using the entry bounds and the self identities above with $`0\le j\le19`$. It lists each half-image as a multiset with multiplicities at most two. Grouping the two halves by their scores for $`j=0`$ uses $`z^\top z+z^\top y=y^\top Ly`$. The same code treats $W$ contacts below. The row sums of $L$ bound each power entry by $`6^j`$. Even $`16\cdot6^{20}`$ and $`96\cdot6^{19}`$ are below signed 64-bit range.

Require two different $C$ contacts to use disjoint positions and pass the mixed identities through $`j=14`$. Repeatedly discard a candidate if some other position has no compatible surviving candidate covering it. An actual collection of twelve can lose no member. This eliminates 109 matrices.

For the remaining 22 try to realize $H$ by a permutation $P$ as $`H=MP+PN+P`$. On each two-by-two block, a necessary formula is $`P_{ij}=s/3-H_{\bar i\bar j}`$, where $s$ is the block sum and bars denote mates. It also suffices if it gives a nonnegative integral matrix, by the sums. Eleven of the 22 succeed. Their associated matrix is

```math
D_0=\begin{pmatrix}M&P\\ P^\top&N\end{pmatrix},
\qquad D_0^2+D_0=L.
```

The next two sections eliminate the other eleven and show $`D=D_0`$ in the successful cases.

## Eliminating cross blocks without a matching realization

Use the components of the support of $L$. They are balanced between halves by the sums of $H$, and are unions of mate pairs on either side. In each component where the permutation formula fails, the finite check verifies that **no surviving $C$ contact crosses the boundary**. It enumerates all mutually compatible $C$ contacts within that component by taking the next uncovered $X$ position in order. Their images are also supported there, as checked for each assignment. Reindex the component to put its $C$ contacts in the rows of $`Y_*=[I\ I]`$, their images in the rows of $`Z_*`$, and denote its block by $`L_*`$.

### Twelve-site components

Nine cross blocks have such a failing component on six positions of each kind. For a $W$ contact restrict $`(u,v)`$ to these twelve positions. Each half of $u$ is a subset of size at most two avoiding mates. Enumerate the possible $v$ with entries between zero and $`2-u_i`$ by $`Y_*v=Z_*u`$, which specifies its sums on pairs. Keep the mixed identities against these six $C$ contacts for $`0\le j\le9`$ with $`L_*`$ in place of $L$. These are valid even if $D$ mixes different components, since the $C$ contacts, their images and all their iterates under $L$ stay inside.

Let $`P_*`$ have the two half-indicators as rows. The required sum of outer products of the sixty restrictions is

```math
Q=\sum_{u} uu^\top=12I+2J-L_*-P_*^\top P_*-Y_*^\top Y_*.
```

Write $`k=\mathbf1^\top u`$. Call an unordered pair scarce if no retained restriction of size two uses it. Write $s(u)$ for the number of scarce pairs contained in $u$ and $b$ for the sum of $Q$ on these unordered pairs, counted once. Then

```math
\sum_u k(k-2)=\mathbf1^\top Q\mathbf1-2\mathop{\mathrm{tr}} Q=24,\qquad
\sum_u s(u)=b.
```

There are eighteen distinct labelled inputs $`(L_*,Z_*)`$ to this step. The exhaustive restriction test gives the following inequalities for every retained $u$.

| $b$ | Inputs | Lower bound on $`k(k-2)`$ |
| ---: | ---: | ---: |
| 12 | 1 | $3s(u)$ |
| 30 | 12 | $s(u)$ |
| 42 | 4 | $s(u)$ |
| 54 | 1 | $s(u)$ |

In each case summation exceeds 24.

### Paired eight-site components

The two remaining cross blocks each have two failing components with four positions of each kind. For every permissible $C$ assignment, each of these two components takes the following form with $M_4$ pairing consecutive sites.

```math
L_*=\begin{pmatrix}2I+M_4&J-I\\ J-I&2I+M_4\end{pmatrix},
\qquad Z_*=[J-I-M_4\ \ J-I-M_4].
```

Put $`g=(1,1,-1,-1,-1,-1,1,1)^\top`$. Its two zero-extensions $`g_1,g_2`$ give the entire 4-eigenspace of $L$, by multiplication and the checked rank 22 of $`L-4I`$. On this space the rational symmetric operator $`2D+I`$ squares to $17I$. In the indicated orthogonal basis of equal norms its matrix is therefore

```math
\begin{pmatrix}a&b\\ b&-a\end{pmatrix},\qquad a^2+b^2=17.
```

Indeed $`\sqrt{17}`$ is irrational. Both $a,b$ are dyadic because $`DG=FB`$ is integral and $`Gg_i=8g_i`$. Clearing a common power of two and reducing modulo four shows that they are integers. Their absolute values are 1 and 4 in some order.

For every contact $y$ with image $z$, both $`g_i^\top z`$ are even. Modulo two this just sums the entries of $z$ on the component. The pair sums given by $`Y_*z_*=Z_*y_*`$ are equal within each consecutive pair of rows. If $a$ is odd, at the diagonal entry $-1$ of the displayed matrix the corresponding row of $D$ has diagonal $-1$ and off-diagonal $`\pm2`$ in this basis. Thus one fixed $`g_i^\top y`$ is always even. If $a$ is even then $b$ is odd, and the displayed matrix gives $`(g_1+g_2)^\top y`$ even. In the latter case use the complement of the two components, since $W$ contacts have weight four.

In either case we have a set $S$ of four positions per side, closed under mates and under the $C$ pairing, meeting each $W$ contact evenly. Fix $`x\in S\cap X`$. Its eight pairs with outside $X$ positions all occur in $W$, and each of these contacts must contain one $Y$ position in $S$. Yet $x$ has at most seven such incidences in $W$ by the cross cap, since its $C$ contact already uses one. This is impossible.

## Eliminating alternative square roots for the matching blocks

Fix one of the eleven $H$ with a matching realization $D_0$. Its graph is a union of cycles of lengths $4m$, with positions repeating $XXYY$ in cyclic order. Thus the values of $m$ partition six. We must exclude other rational solutions that could act on the actual contacts. Write

```math
\Delta=D-D_0,\qquad R_*=(L-2I)\Delta.
```

Both are symmetric, commute with $L$ and have image invariant under $D_0$, since $`D_0\Delta=-\Delta(D+I)`$. Both annihilate the two half-indicators.

### No deviation outside the 2-eigenspace

For all surviving $C$ contacts the code checks $`(L-2I)(z-D_0y)=0`$. Thus $`R_*`$ annihilates every actual $C$ contact. We now exclude a $W$ contact $u$ with image $v$ and nonzero

```math
a=(L-2I)(v-D_0u)=R_*u.
```

Start from the self tests of [contacts.cpp](contacts.cpp). Given each possible $`(u,v)`$ with $`a\ne0`$, its $a$ and every $`D_0^j a`$ must sum to zero on each actual $C$ pair by invariance of the image and symmetry. When all surviving $C$ images agree with $D_0$, apply this stronger test to $`v-D_0u`$ itself and restrict to the surviving $C$ pairs. Use $`0\le j\le9`$ to mark possible pairings in a twelve-by-twelve array and demand a perfect matching there.

There is a useful second bound. We must have

```math
a^\top G a=\sum_{w\text{ at }W}(a^\top w)^2,
```

since all the other contacts are orthogonal to $a$. A nonzero term can only come from another surviving choice, possibly the original one, since $`a^\top w=u^\top R_*w`$. Restrict to those choices giving this equality. Unless identical, they must use a different unordered pair on each side from $u$. The two arrays of possible $C$ pairings must have an intersection without empty row or column. Also require the mixed identities with $u$ through $`j=7`$. For each possible unordered pair in $X$ take the largest remaining squared term or zero if none. Their sum is an upper bound on the right. Repeat for $Y$ and use the smaller upper bound.

Only three types have any candidates after the perfect matching test. In all of them the upper bound is too small.

| Cycle lengths divided by four | Candidates | Minimum of demand minus bound |
| --- | ---: | ---: |
| 1, 5 | 20 | 56 |
| 2, 2, 2 | 768 | 88 |
| 3, 3 | 3,168 | 104 |

Now $`R_*`$ kills all the contacts, which span by positive definiteness of $G$. Hence $`R_*=0`$.

### The remaining eigenspace

Write $`E=\ker(L-2I)`$. On a cycle the equation is

```math
x_{i-2}+x_{i-1}+x_{i+1}+x_{i+2}=0.
```

Thus $`x_i+x_{i+3}`$ alternates and is orthogonal to the alternating sequence, so vanishes. On a cycle of length $4m$ this gives one alternating column if $`3\nmid m`$, and three columns if $`3\mid m`$ obtained by separately restricting the alternating signs to each residue modulo three. Collect these columns as $U$. Their supports are disjoint, with sizes $`s_i\ge4`$ on the diagonal of $`S=U^\top U`$. We have $`D_0U=UB_0`$ with blocks $-2$ on single columns and $`I-J`$ on triples.

On $E$, both $D$ and $D_0$ have eigenvalues in $`\{1,-2\}`$. Off $E$ they coincide. The trace difference is a multiple of three with absolute value at most 18, since $`\dim E\le6`$. It is also a multiple of seven. Indeed $T$ has eigenvalue 14 on constants and only $3,-4$ on the other 98 dimensions by its quadratic. Its trace is $`\mathop{\mathrm{tr}}D`$ and $D_0$ has trace zero. Thus the trace difference vanishes. If there is no triple then both operators on $E$ must be $-2I$.

Since $`G\Delta=10\Delta`$ and $DG$ is integral, we can write

```math
10\Delta=URU^\top,\qquad
R=R^\top\in\mathbb Z^{\dim E\times\dim E}.
```

Indeed the column and row spaces are in $E$, and one nonzero site of each column of $U$ suffices to read off each signed entry of $R$. The symmetric difference has operator norm at most three by the common interval on $E$. Normalizing those columns gives $`|R_{ij}|\le30/\sqrt{s_i s_j}\le7.5`$. Expanding the trace and the quadratic gives

```math
\mathop{\mathrm{tr}}(SR)=0,\qquad
RSR+10(B_0R+RB_0+R)=0.
```

The function `roots` lists each possible row in $`[-7,7]^{\dim E}`$ satisfying its diagonal equation. A remaining term $`s_j x^2+d_j x`$ is at least $`-\lfloor d_j^2/(4s_j)\rfloor`$ for integral $x$. Then it combines the rows, enforcing symmetry, the off-diagonal equations and the trace. Only the four partitions with a multiple of three need checking.

For every contact $y$, $`RU^\top y`$ must vanish modulo ten by integrality of $Dy$. If a row of $`RU^\top`$ modulo two has support of size two on each side, all $W$ contacts must meet this support evenly. A fixed supported $X$ position has at least nine pairs with outside $X$ positions in $W$ and at most four incidences with supported $Y$ positions, impossible.

For the remaining $R$ enumerate each of the 144 possible $C$ contacts and 3,600 possible $W$ contacts. Keep the $C$ cap on $H$, require $`RU^\top y=0\bmod 10`$ and $`0\le Dy\le2\mathbf1-y`$. On each side all twelve singleton and sixty pair labels must occur. At each cross coordinate $`(i,j)`$ we also need $`2-H_{ij}`$ contacts using both positions. Counting every surviving contact once gives an upper bound because a singleton or pair cannot repeat on its side.

| Partition | Roots | Parity exclusion | Missing label | Cross deficit | Zero correction |
| --- | ---: | ---: | ---: | ---: | ---: |
| 3, 1, 1, 1 | 628 | 183 | 444 | 0 | 1 |
| 3, 2, 1 | 52 | 39 | 12 | 0 | 1 |
| 3, 3 | 2,320 | 1,203 | 936 | 180 | 1 |
| 6 | 1 | 0 | 0 | 0 | 1 |

Thus $`D=D_0`$ in every case. The completed $T$ is a symmetric binary loopless matrix of order 99, has degree 14 and satisfies the full equation. This proves the extension theorem.

## Replay

Run the following command from this directory with Python 3.12 and a C++17 compiler. The author run used g++ 13.3, NumPy 2.5.5, SciPy 1.18.1, python-flint 0.9.0 and pynauty 2.8.8.1. Do not disable Python assertions.

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 rows.py
```

The script compiles both helpers in a temporary directory, generates the blocks from scratch and runs the exact exclusions. It uses SciPy for integer graph connectivity and matching, FLINT for integer rank, determinant and polynomial factorization, and signed 64-bit integers for the small array calculations. The [source comparison](SOURCES.md#structured-row-completion) distinguishes this extension question from reconstruction given an existing graph.
