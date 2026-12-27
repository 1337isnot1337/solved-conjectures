# Periodic tilings below the conjectured Erdős–Rogers star number

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. How many tiles must one tile meet?

For a covering $`\mathcal C`$ of $`\mathbb R^n`$ by nonempty sets, put

```math
s(C)=\#\{D\in\mathcal C:C\cap D\ne\varnothing\},
\qquad S(\mathcal C)=\sup_{C\in\mathcal C}s(C).
```

The **star number** $`S`$ counts the member itself. A single common boundary point suffices. The different intersections contributing to $`s(C)`$ can occur at different points of $`C`$.

Erdős and Rogers observed that the brick construction gives $`S=2^{n+1}-1`$. They conjectured that every covering by closed sets of uniformly bounded diameter satisfies

```math
S\ge 2^{n+1}-1.
\tag{1}
```

See P. Erdős and C. A. Rogers, *The star number of coverings of space with convex bodies*, Acta Arithmetica 9 (1964), 41–45, opening paragraph, <https://users.renyi.hu/~p_erdos/1964-31.pdf#page=1>, <https://doi.org/10.4064/aa-9-1-41-45>. They credit the planar case to Boltyanskii. The proof on p. 42 explicitly counts the body itself and witnesses intersections by points, <https://users.renyi.hu/~p_erdos/1964-31.pdf#page=2>.

We work with **locally finite tilings**. Every compact set meets only finitely many tiles, the closed tiles cover space, and distinct tiles have disjoint interiors. We require no face-to-face condition. A tiling is periodic here if translations by a full-rank lattice preserve the family. The opening conjecture has no explicit local finiteness clause. Allowing arbitrary families of closed sets would admit the cover by all singletons.

**Theorem.** There are periodic, locally finite tilings by full-dimensional closed convex polytopes with the following bounds.

**(i)** For every integer $`n\ge64`$ there is such a tiling of $`\mathbb R^n`$ with $`S\lt 2^{n+1}-1`$.

**(ii)** For integers $`r\ge1`$ and $`0\le t\lt8`$ there is such a tiling of $`\mathbb R^{8r+t}`$ with

```math
S+1\le \frac{169}{12}\,2^t\,204^r.
\tag{2}
```

In both assertions each tile is centrally symmetric about its own center. For each tiling the diameters are uniformly bounded, the inradii are bounded away from zero, and there are finitely many translation classes, including at least two noncongruent tiles. The two assertions may use different tilings. In particular (2) gives $`S=O(204^{n/8})=o(2^n)`$ since $`204\lt 2^8`$.

Theorem 1 of Erdős and Rogers proves (1) for a lattice covering by translates of **one** centrally symmetric convex body. Our tilings use several prototiles. We do not determine the least dimension of failure or settle the question for arbitrary translates of a common body.

**Plan of proof.** We assign each point of space to the sites of least cost, retaining all ties. A contact gives two sites of equal minimum cost. Exchanging blocks between them can disprove such a tie without knowing the contact point. An interval penalty forces the changes of block type to alternate. A final quadratic term makes one choice of sign control all the blocks at once.

Section 3 gives an elementary counterexample using only integer sites. Sections 4–6 use the same comparison principle with eight-dimensional blocks to prove (2) for $`t=0`$. Section 7 varies which sites are kept in those blocks to reach dimension 64. Section 8 passes to higher dimensions. Section 9 applies the construction to Lichtenbaum's earlier assertion about finite covers of a cube.

## 2. Closed cells and a test for contact

Write a site as $`z=(z_1,\ldots,z_r)`$. In each block there are two types, labeled by $`p_i(z)\in\{0,1\}`$, depending only on $`z_i`$. Put

```math
P(z)=\sum_{i=1}^r p_i(z),\qquad
F(z)=\sum_{1\le a\le b\le r}
\left(\sum_{i=a}^b p_i(z)\right)^2.
```

For a real linear form $`L`$ and small $`\epsilon\gt0`$, define

```math
\begin{aligned}
Q_\epsilon(y)&=\|y\|^2-\epsilon^3L(y)^2,
\\ E_x(z)&=Q_\epsilon(z-x)+\lambda_\epsilon P(z)+\epsilon^2F(z),
\\ C_z&=\{x:E_x(z)\le E_x(w)\text{ for every site }w\}.
\end{aligned}
\tag{3}
```

We use $`\lambda_\epsilon=\epsilon`$ or $`1-\epsilon`$. The dimension and the sites are fixed before choosing $`\epsilon`$.

### Geometry of the cells

Both site sets below are Cartesian products over the blocks. Each is a finite union of cosets of a full-rank period lattice $`\Gamma`$, with labels periodic under $`\Gamma`$. Each contains $`(2\mathbb Z)^n`$ with all labels zero. For sufficiently small $`\epsilon\ge0`$ we have

```math
\tfrac12\|y\|^2\le Q_\epsilon(y)\le\|y\|^2.
```

Rounding $`x`$ to the even grid costs at most $`n`$. All weights in (3) are nonnegative. Hence the minimum is attained among finitely many sites within $`R=\sqrt{2n}`$ of $`x`$. The cells cover, have diameter at most $`2R`$, and form a locally finite family invariant under the periods.

Differences of the costs of distinct sites are nonconstant affine functions of $`x`$ by positive definiteness of $`Q_\epsilon`$. Each cell lies in the closed cube of radius $`R`$ in the maximum norm about its site. Within this cube it suffices to compare with the finitely many sites at Euclidean distance at most $`R`$ from the cube, since these include every possible minimizer there. Thus the cells are bounded intersections of finitely many closed half-spaces, and distinct cells have disjoint interiors. We check strict minimality at each site separately in the two constructions. By local finiteness of the comparisons this puts the site in the interior of its cell.

In both constructions negation preserves all labels and $`2z\in\Gamma`$ for every site $`z`$. Thus reflection $`w\mapsto2z-w`$ preserves the labeled sites. Reflecting $`x`$ as well preserves the costs. Hence reflection about any site $`z`$ permutes the whole family of cells and takes $`C_z`$ to itself. Once all sites are interior points, periodicity gives a positive uniform lower bound for the inradii by taking a minimum over the finitely many site orbits.

### Comparing sites with the same mean

Suppose $`x\in C_u\cap C_v`$. Give $`u,v`$ equal probability and put $`m=(u+v)/2`$. No finitely supported distribution of sites $`Z`$ of mean $`m`$ can have lower expected cost. For any such distribution,

```math
\mathbb E E_x(Z)
=Q_\epsilon(m-x)+\mathbb E\!\left[
\|Z-m\|^2+\lambda_\epsilon P(Z)+\epsilon^2 F(Z)
-\epsilon^3 L(Z-m)^2\right].
\tag{4}
```

The first term cancels in the comparison. In the remaining polynomial the first unequal coefficient decides which cost is smaller for sufficiently small positive $`\epsilon`$.

One parameter suffices for all the comparisons used below. Translate both sites together by a period to put $`u`$ in a bounded fundamental region. Since $`\|u-v\|\le2R`$, only finitely many pairs remain. Each comparison below specifies finitely many alternatives for each such pair and translates with the pair. Take $`\epsilon`$ small enough for all the resulting nonzero polynomials to have the sign of their first nonzero coefficient. This argument imposes no restriction on where in the cells the meeting point lies.

### Alternation and a common sign

Swapping entire blocks between the two endpoints preserves their sum, the sum of squared distances and the sum of $`P`$. Write $`\delta_i=p_i(v)-p_i(u)`$. Swaps can reverse any chosen nonzero signs in this sequence. For an interval $`I`$, the two type totals $`a,b`$ have fixed sum and

```math
a^2+b^2=\tfrac12\big((a+b)^2+(a-b)^2\big),
\qquad b-a=\sum_{i\in I}\delta_i.
```

Alternating the nonzero signs in block order gives absolute difference at most one on every interval, the minimum possible for each fixed integer sum. Two consecutive equal signs in the sequence with zeros removed would give absolute difference two on the interval they delimit. Alternating would then strictly lower the sum of $`F`$ at order $`\epsilon^2`$. Thus **the nonzero changes of type alternate**.

For two equally likely sites we have $`\mathbb E L(Z-m)^2=L(v-u)^2/4`$. Choose $`\sigma\in\{-1,1\}`$ with $`\sigma L(v-u)\ge0`$. In a replacement by another pair of the same sum that ties through order $`\epsilon^2`$, no increase of $`\sigma L(v-u)`$ is possible. It would increase the square and lower the cost. This **one sign** applies to every block of the pair.

## 3. An elementary example on the integer grid

Take $`n=9r`$, sites $`\mathbb Z^n`$, and blocks of nine coordinates. Let $`p_i`$ be the parity of the sum of the coordinates in block $`i`$, with zero for even. In (3) set

```math
\Gamma=2\mathbb Z^n,\qquad
\lambda_\epsilon=\epsilon,\qquad
L(y)=\sum_{i=1}^r\sum_{j=1}^9 j\,y_{ij}.
```

The reflection conditions of Section 2 hold. Make the weights $`\epsilon P+\epsilon^2 F`$ smaller than $`1/4`$ everywhere. At $`x=z`$ any other site costs at least $`1/2`$, so every cell has interior. The cells already vary up to translation. For a coordinate unit vector $`e`$, the only nearest sites to $`e/2`$ at $`\epsilon=0`$ are $`0,e`$. For small positive $`\epsilon`$ the even site wins strictly. Thus $`e/2\in C_0`$ and $`e/2\notin C_e`$. If the two cells were translates, their unique centers of symmetry would force $`C_e=e+C_0`$, contrary to $`-e/2\in C_0`$. A bounded nonempty set has at most one such center since two different reflections would give a nonzero translation preserving it.

**Claim.** The star number satisfies

```math
S\le58\left(512-\tfrac13\right)^r.
\tag{5}
```

Fix any $`u`$ and consider every $`v`$ with $`C_v\cap C_u\ne\varnothing`$.

**Coordinate differences.** If two corresponding coordinates differ by at least two in absolute value, replace them by the floor and ceiling of their mean, leaving the other coordinates alone. This preserves the vector mean and strictly reduces the first squared-distance term in (4). Thus each difference is $`0,\pm1`$.

**Parity.** Suppose a block has $`k\ge2`$ changed coordinates. Keep its unchanged coordinates fixed. In the changed coordinates choose uniformly among the corners of the unit box that make the block even. Each coordinate is balanced, since flipping that coordinate and a second changed coordinate preserves parity and exchanges its two values. Make this choice independently of the remaining blocks, retaining their joint law. The vector mean and the expected squared distance are preserved. If either endpoint block had been odd, the expected $`P`$ would decrease. Hence both are even.

A type change therefore consists of one unit step, with at most 18 choices. An odd block staying odd cannot move. An even block staying even can have any even number of changed coordinates, subject to a further restriction.

**Signs.** Fix the common $`\sigma`$ of Section 2. In an even block staying even, let $`J`$ be the nonempty set of changed coordinates. Swapping any even subset of them between the two endpoints preserves both parity vectors and all costs in (4) through order two. The expression

```math
\sum_{j\in J}j\,\sigma(v_{ij}-u_{ij})
```

must therefore be maximal among sign assignments reachable by such swaps. These are all assignments with a fixed parity of the number of negative signs. The weights are positive and distinct, so the maximum has either no negative sign or just one at the smallest index of $`J`$. For fixed $`u,\sigma`$ this leaves at most

```math
1+2\sum_{\substack{2\le k\le9\\ k\ {\rm even}}}\binom9k
=1+2(2^8-1)=511
```

choices, including the unchanged block.

**Counting.** Use two states indicating whether the next change must be $`0\to1`$ or $`1\to0`$. Changing type switches the state. Keeping the same type leaves the state unchanged. Either state may come first. With the row giving the old state and the column the new one, bounds for the numbers of choices are

```math
M_0=\begin{pmatrix}511&18\\0&511\end{pmatrix},\qquad
M_1=\begin{pmatrix}1&0\\18&1\end{pmatrix},
```

according to $`p_i(u)`$. Summing the entries of $`M_{p_1(u)}\cdots M_{p_r(u)}`$ counts all allowed state paths with their choice bounds. This upper bound includes $`v=u`$ and may count some choices more than once.

For $`w=(28,1)^{\mathsf T}`$ and $`q=512-1/3`$ both matrices satisfy $`M_jw\le qw`$ entrywise, since $`511+18/28\lt q`$ and $`18\cdot28+1=505\lt q`$. The vector $`w`$ dominates the all-ones column. Applying the bounds from right to left and allowing two signs gives $`2(28+1)q^r`$, proving (5).

As $`2^9=512`$, the ratio to $`2^{9r}`$ is at most $`58(1-1/1536)^r`$. By the binomial theorem $`(1+1/1535)^{1536}\gt2`$, so $`(1-1/1536)^{1536}\lt1/2`$. Taking $`r=5\cdot1536=7680`$ gives a ratio below $`58/32`$. This leaves more than one unit of slack below $`2^{9r+1}`$, disproving (1) by the elementary construction.

## 4. Eight-dimensional blocks

We now replace the integer block by a lattice together with selected centers of cross-polytopes. The lattice data are classical. See G. Dartois and A. Grigis, *Separating Maps of the Lattice* $`E_8`$ *and Triangulations of the Eight-Dimensional Torus*, Discrete & Computational Geometry 23 (2000), 555–567, §§1.1–1.4 and the start of §2 through §2.1, pp. 557–559, <https://link.springer.com/content/pdf/10.1007/s004540010012.pdf#page=5>, <https://doi.org/10.1007/s004540010012>. They describe the Delaunay tiling attributed there to Coxeter and use diagonals in the cross-polytopes. We use the centers as additional sites. We derive all the counts needed here.

### The two shells of the lattice

Let $`A=E_8`$ consist of the integer vectors and the all-half-integer vectors in $`\mathbb R^8`$ whose coordinate sum is even. More explicitly, with $`D=\{k\in\mathbb Z^8:\sum_j k_j\in2\mathbb Z\}`$ and $`b_0=(1/2,\ldots,1/2)`$,

```math
A=D\cup(b_0+D).
```

This is a full-rank lattice since $`2b_0\in D`$ and $`D`$ contains $`(2\mathbb Z)^8`$. Squared lengths in $`D`$ are even by parity, and $`\|b_0+k\|^2=2+\sum_j k_j(k_j+1)`$. Thus all squared lengths in $`A`$ are even and inner products are integral by polarization. Write $`U_j=\{a\in A:\|a\|^2=j\}`$. Then

```math
|U_2|=4\binom82+128=240,\qquad
|U_4|=16+16\binom84+8\cdot128=2160.
```

In the integer case one has two signed ones for squared length two, and either one signed two or four signed ones for squared length four. In the half-integer case the absolute coordinates are all $`1/2`$, or one $`3/2`$ and seven $`1/2`$, respectively. Flipping one sign changes the parity of the sum, so exactly half the sign assignments work.

There are $`2^8`$ classes in $`A/2A`$. Within a class the squared length is constant modulo four, by expanding $`\|a+2c\|^2`$. The 240 roots in $`U_2`$ occupy 120 classes. Opposites are congruent, and distinct nonopposite roots in one class would have a nonzero half-difference of squared length less than two in $`A`$.

Vectors in $`U_4`$ avoid the root classes and also the zero class, since halving one would give squared length one. For two distinct nonopposite such vectors in the same class, the half-sum and half-difference are nonzero lattice vectors. Their squared lengths sum to four, so both equal two. The original vectors are orthogonal. This leaves at most eight opposite pairs in each remaining class. Since $`2160=135\cdot16`$ and $`256-120-1=135`$, each remaining class contains exactly sixteen vectors of $`U_4`$. In particular every class has shortest squared length zero, two or four.

### The extra sites

Each of the 135 classes represented by $`d\in U_4`$ gives a distinct coset $`d/2+A`$ disjoint from $`A`$. For each block $`i`$ choose any $`s_i`$ of those cosets, $`1\le s_i\le135`$, and let $`B_i`$ be their union. Call their points centers. All translates in a chosen coset are kept.

For $`b\in B_i`$ the set $`2(b-A)`$ is the corresponding class modulo $`2A`$. Its shortest vectors show that $`b`$ has exactly sixteen nearest lattice points at distance one. Relative to $`b`$ they are the eight opposite pairs of an orthonormal basis. Conversely a fixed lattice point $`a`$ has $`16s_i`$ centers at distance one, given by $`a+d/2`$ for all sixteen shortest vectors in each chosen class. Both sets of steps are closed under negation.

Take $`n=8r`$ and in (3) use

```math
z\in\prod_{i=1}^r(A\cup B_i),\qquad
p_i(z)=\mathbf 1_{\{z_i\in B_i\}},\qquad
\Gamma=A^r,\qquad \lambda_\epsilon=1-\epsilon.
\tag{6}
```

Choose the coefficients of $`L`$ linearly independent over $`\mathbb Q`$, so it is nonzero on every nonzero rational vector. Such a finite list can be chosen one coefficient at a time outside the countable rational span of the preceding ones. Each retained coset is invariant under negation, and twice each site is a period. Section 2 therefore gives the reflection symmetry even if different blocks keep different numbers of cosets.

### The limiting cells

At $`\epsilon=0`$ minimization separates by blocks. The cost $`\|x_i-b\|^2+1`$ of a center is the average squared distance from $`x_i`$ to the sixteen lattice points just described. If the center minimizes, all sixteen costs must agree. Equality within each opposite pair forces $`x_i-b`$ perpendicular to that direction, hence $`x_i=b`$. At $`b`$ precisely the center and those sixteen lattice points minimize. A lattice point uniquely minimizes at itself.

At $`x=z`$, among the leading minimizers the choice of $`z`$ maximizes $`P`$ uniquely. In every center block it takes the center and in every other block there is only one choice. Thus $`-\epsilon P`$ selects $`z`$ strictly for small positive $`\epsilon`$. The finite candidate bound and periodicity make this simultaneous for all sites. This completes the cell construction.

For all sufficiently small positive $`\epsilon`$, any pair of sites whose cells meet also has a common minimizing point at $`\epsilon=0`$, possibly elsewhere. Otherwise take a sequence tending to zero of counterexamples, translate each pair and its witness by a period, and pass to a fixed pair by the bound of Section 2. The witnesses lie in a compact ball, so a subsequence converges. Passing the minimizing inequalities against each fixed competitor to the limit gives a common minimizing point at zero, a contradiction.

Consequently a center block staying a center is fixed, and a block changing type must take one of the unit steps counted above. The same compactness argument distinguishes tile shapes. The cell of the origin contains a fixed small ball for all sufficiently small $`\epsilon`$, by strictness at the origin at zero and the finite local comparisons. For a fixed site with a center block, the projection of its cell onto that block lies in an arbitrarily small ball about the center as $`\epsilon\downarrow0`$. Otherwise a limiting point of that cell would contradict the center condition $`x_i=b`$. The latter cell thus has arbitrarily small inradius. Choose $`\epsilon`$ so the two inradii differ and the smaller is below $`1/2`$. These tiles cannot be congruent.

## 5. Counting contacts in the eight-dimensional construction

Fix $`u`$, let $`C_v`$ meet $`C_u`$, and choose the sign $`\sigma`$ from Section 2. Write $`L_i`$ for the restriction of $`L`$ to block $`i`$.

### A block with both endpoints in the lattice

Write $`d=v_i-u_i`$ and $`m_i=(u_i+v_i)/2`$. For each of the finitely many shortest vectors $`d'\in d+2A`$ replace those two blocks by

```math
m_i-d'/2,\qquad m_i+d'/2.
```

Both are in $`A`$ since $`(d'-d)/2\in A`$. The other blocks are unchanged. In (4) the contribution of this block to the first expectation changes from $`\|d\|^2/4`$ to $`\|d'\|^2/4`$, with both type vectors unchanged. Thus $`d`$ must be shortest in its class. Section 4 gives all possibilities.

* Squared length zero gives one choice.
* For a root, swapping the block reverses $`d`$. Hence $`\sigma L_i(d)`$ must be positive, since it cannot vanish. This allows at most 120 roots.
* For squared length four, $`m_i`$ belongs to the center coset of $`d`$. If retained, replacing both endpoint blocks by $`m_i`$ lowers the squared-distance expectation by one and raises the expected $`P`$ by one. This ties at order zero and wins at order one because the weight is $`1-\epsilon`$. If the coset was omitted, all sixteen shortest differences in the class can replace $`d`$ about the same midpoint, tying through order two. Thus $`d`$ must maximize $`\sigma L_i`$ among these sixteen. Their values are distinct because their differences are nonzero rational vectors. There is at most one choice per omitted class.

The last choice is determined by the class and the sign, even as the midpoint varies. For fixed $`u,\sigma`$ a lattice block staying in the lattice has at most $`1+120+135-s_i=256-s_i`$ choices.

### A nonempty set of changes

Let $`I=\{i:p_i(u)\ne p_i(v)\}`$ and suppose $`I\ne\varnothing`$. Swapping **all** those blocks between the endpoints interchanges the two full type vectors, preserving the sum of the interval penalties. The common sign test therefore gives

```math
\sigma\sum_{i\in I} L_i(v_i-u_i)\gt0.
\tag{7}
```

Indeed, a negative value would increase the signed total upon swapping, and zero is excluded since the vector supported on the changing blocks is nonzero and rational.

Fix the pattern $`I`$ and the starting site $`u`$. Before imposing (7) the step tuples have $`16s_i`$ choices in each lattice-to-center block and 16 in each center-to-lattice block. Simultaneous negation of these steps about their starting sites pairs the tuples without fixed points, by the unit-step description in Section 4. Exactly one tuple in each pair satisfies (7) for the chosen sign. The restriction is on the **sum** over $`I`$. We halve the product just once. The bounds on the unchanged-type blocks hold for either sign independently of this tuple. Summing over the two signs cancels the factor $`1/2`$.

### The two-state bound

As in Section 3, use states for the next allowed direction of change, now lattice to center or center to lattice. Set

```math
H_s=\begin{pmatrix}256-s&16s\\0&256-s\end{pmatrix},
\qquad D_*=\begin{pmatrix}1&0\\16&1\end{pmatrix},
\qquad \mathbf 1=(1,1)^{\mathsf T}.
```

Use $`M_i=H_{s_i}`$ when $`u_i\in A`$ and $`M_i=D_*`$ when $`u_i\in B_i`$. Then

```math
s(C_u)+1\le \mathbf 1^{\mathsf T} M_1\cdots M_r\mathbf 1.
\tag{8}
```

To see the one-unit adjustment, expand the product over state paths. A nonempty alternating change pattern fixes its initial state by the first change. Its single path gives the product of the step counts and the unchanged-type bounds, enough for both signs by (7). The empty pattern occurs in both states. It contributes twice the product of the unchanged-type bounds, enough for one copy per sign. The unchanged site $`u`$ is allowed in **both** copies and needs counting only once. This proves (8), retaining the self contact. All the conditions used are necessary for any common minimizing point. No assertion that a candidate pair actually meets is needed.

## 6. An exponential saving

First keep all 135 cosets in every block. Write

```math
H=H_{135}=\begin{pmatrix}121&2160\\0&121\end{pmatrix},
\qquad w=(1,1/12)^{\mathsf T}.
```

For every integer $`k\ge0`$ we claim the entrywise bounds

```math
H^k D_* w\le204^{k+1}w,\qquad
H^k\mathbf 1\le13\cdot204^k w.
\tag{9}
```

Indeed the two left sides are

```math
121^k\begin{pmatrix}1+34740k/121\\16+1/12\end{pmatrix},
\qquad
121^k\begin{pmatrix}1+2160k/121\\1\end{pmatrix}.
```

The second coordinates follow from $`193\le204`$ and $`12\le13`$. For $`c=34740`$ or $`2160`$, the sequence $`(121/204)^k(1+ck/121)`$ has successive ratio

```math
\frac{121}{204}\left(1+\frac{c}{121+ck}\right).
```

This ratio decreases with $`k`$, exceeds one at $`k=1`$, and is at most $`3\cdot121/(2\cdot204)\lt1`$ for $`k\ge2`$. The sequence is therefore largest at two. The two first-coordinate checks reduce to

```math
\begin{aligned}
121^2+2\cdot121\cdot34740&=8\,421\,721\lt 204^3=8\,489\,664,
\\ 121^2+2\cdot121\cdot2160&=537\,361\lt13\cdot204^2=541\,008.
\end{aligned}
```

Factor any word in (8) into runs $`H^kD_*`$ followed by one terminal $`H^k`$, allowing zero lengths. Apply (9) from right to left. All matrices are nonnegative, so (8) yields

```math
S+1\le13\,\mathbf 1^{\mathsf T} w\,204^r
=\frac{169}{12}\,204^r.
\tag{10}
```

This proves (2) for $`t=0`$. Already $`r=9`$ gives $`(169/12)(204/256)^9\lt (169/12)(4/5)^9\lt2`$, so (1) fails in dimension 72.

## 7. Eight blocks suffice for dimension 64

Choose the numbers of center cosets in order as

```math
(s_1,\ldots,s_8)=(88,88,135,135,135,135,128,128).
```

To estimate (8) divide each matrix by 256 and conjugate by $`T=\mathop{\mathrm{diag}}(1,1/16)`$, taking $`M`$ to $`T^{-1}MT/256`$. The resulting choices at position $`i`$ are

```math
X(x_i)=\begin{pmatrix}x_i&1-x_i\\0&x_i\end{pmatrix},
\qquad Y=\begin{pmatrix}d&0\\1&d\end{pmatrix},
\qquad x_i=1-s_i/256,\quad d=1/256.
```

Thus $`(S+1)/256^8`$ is bounded above by the maximum of

```math
(1,1/16)\,N_1\cdots N_8\,(1,16)^{\mathsf T},
\qquad N_i\in\{X(x_i),Y\}.
\tag{11}
```

The parameters are $`a,a,h,h,h,h,e,e`$ with $`a=21/32`$, $`h=121/256`$ and $`e=1/2`$. We will bound every scalar in (11) strictly below two.

### Reducing a word to a product of numbers

Replace each $`Y`$ by the entrywise upper bound $`(d,1)^{\mathsf T}(1,d)`$, which adds only $`d^2`$ in the upper right. An uninterrupted run of $`X`$ matrices has product

```math
R=\begin{pmatrix}U&V\\0&U\end{pmatrix},
\qquad U=\prod x_i,\qquad V=U\sum\frac{1-x_i}{x_i},
```

where the indices range over the run. For an empty run $`U=1,V=0`$. Write $`J_c=V+cU`$. If at least one $`Y`$ occurs, the new scalar is 16 times a product of run factors. The parameter is $`c=17/256`$ at each end and $`c=2d`$ for every run between successive occurrences of $`Y`$. Indeed,

```math
\begin{aligned}
(1,1/16)R(d,1)^{\mathsf T}&=J_{17/256},
\\ (1,d)R(d,1)^{\mathsf T}&=J_{2d},
\\ (1,d)R(1,16)^{\mathsf T}&=16J_{17/256}.
\end{aligned}
```

With no $`Y`$ the scalar is $`16J_{1/8}`$.

### Run bounds

All decimals below are exact terminating rationals used as strict upper bounds. The end factors $`J_{17/256}`$ are bounded as follows, reading the left end from the beginning and the right end from the end.

| Run length | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| Left | .067 | .388 | .480 | .4545 | .323 | .204 | .121 |
| Right | .067 | .534 | .517 | .377 | .241 | .144 | .083 |

Here are formulas to check all the entries. Use $`b=a`$ on the left and $`b=e`$ on the right. Lengths zero and one give $`c`$ and $`1-b+cb`$. For $`2\le k\le6`$ the factor is

```math
b^2h^{k-2}\left(c+2\frac{1-b}{b}+(k-2)\frac{1-h}{h}\right).
\tag{12}
```

For example, the left factor at length three is $`2a(1-a)h+a^2(1-h+17h/256)\lt .4545`$. Appending a parameter $`x`$ replaces $`J_c`$ by $`xJ_c+(1-x)U`$ and $`U`$ by $`xU`$. Once the run has length at least two, $`V/U\ge2(1-a)/a=22/21\gt1`$, so every $`J_c`$ with $`c\ge0`$ decreases upon extension. For the word without $`Y`$, denote the factor on its first $`k`$ positions by $`J_c(k)`$. Then

```math
J_{1/8}(8)\le J_{1/8}(6)=J_{17/256}(6)+(15/256)a^2h^4
\lt .121+.06\cdot .022\lt1/8,
```

since $`1/8-17/256\lt .06`$ and $`a^2h^4\lt .022`$.

For an interior run of length one we have $`1-x+2dx\le1-h+2dh\lt .5311`$. At length two the factor is

```math
x+y-2xy+2dxy.
```

This is affine in each variable separately, so its maximum on $`[h,a]^2`$ is attained at a corner. Substitution of $`(h,h),(h,a),(a,a)`$ gives bounds $`.501,.512,.456`$, respectively. Thus every run factor is below $`.535`$, including longer runs by monotonicity. If there are exactly two $`Y`$'s and both end runs are positive in length, the interior run lies in positions 3 through 6 and uses only $`h`$. At length two use $`.501`$, and at length at least three use $`3(1-h)h^2+2dh^3\lt .36`$.

### The remaining products

We need a product strictly below $`1/8`$. Any empty run has factor below $`.067`$, which suffices since all others are below one. At least three occurrences of $`Y`$ give at least four factors and $`.535^4\lt1/8`$. It remains to treat positive run lengths with one or two occurrences.

With one $`Y`$ the end lengths sum to seven. For shorter length one, two or three, respectively, the bounds allowing both orders are

```math
.534\cdot .121,\qquad .517\cdot .204,\qquad
\max\{.4545\cdot .241,\ .323\cdot .377\}.
```

All are below $`1/8`$. With two $`Y`$'s the three lengths sum to six. For interior length one, two or at least three the respective bounds are

```math
\begin{aligned}
&.5311\max\{.388\cdot .241,\ .480\cdot .377,\ .4545\cdot .517,\ .323\cdot .534\},
\\ &.501\max\{.388\cdot .377,\ .480\cdot .517,\ .4545\cdot .534\},
\\ &.36\cdot .534^2.
\end{aligned}
```

The first two are $`.12479601915`$ and $`.12432816`$, and the third is below $`.103`$. In fact all the bounds for the scalar divided by 16, including the case without $`Y`$, are below $`.1248=78/625`$. Thus (11) is below $`16\cdot78/625`$, giving

```math
S+1\lt \frac{624}{625}\cdot2\cdot256^8
=\frac{624}{625}\,2^{65}.
\tag{13}
```

## 8. Adding one dimension

Let a locally finite periodic tiling of $`\mathbb R^n`$ have diameter bound $`D_0`$ and star number $`S`$. Take an integer multiple $`\Gamma'`$ of its full-rank period lattice whose shortest nonzero vector has length greater than $`D_0`$. There are only finitely many tile orbits under $`\Gamma'`$, since every orbit has a tile meeting a fixed compact fundamental region. Two distinct tiles in the same orbit cannot meet. Otherwise the period between them would be the difference of two points of one tile.

Assign distinct phases in $`[0,1)`$ to the orbits, writing $`f(C)`$ for the phase of the tile $`C`$. Over each tile use the prisms

```math
C\times[j+f(C),\,j+1+f(C)],\qquad j\in\mathbb Z.
```

These tile $`\mathbb R^{n+1}`$ with disjoint interiors and periods $`\Gamma'\times\mathbb Z`$. Local finiteness follows by projecting a compact set onto the base and the last coordinate. Each prism over a centrally symmetric polytope is a centrally symmetric polytope, with center at the old center and the interval midpoint. The diameter is at most $`\sqrt{D_0^2+1}`$. A base tile of inradius $`\rho`$ gives a prism of inradius exactly $`\min(\rho,1/2)`$, by projecting an inscribed ball and, conversely, centering one at the middle height. Thus the two distinct inradii chosen in Section 4 stay distinct. The construction only needs symmetry of the individual prisms. The shifted columns need not form a face-to-face tiling.

Consider a prism over $`C`$ with vertical interval $`[q,q+1]`$. In its own column it meets exactly three prisms, including itself and both endpoint contacts. For any other tile $`D`$ meeting $`C`$, the phases differ modulo one. A prism over $`D`$ meets the chosen prism precisely when its starting height belongs to $`[q-1,q+1]`$. Exactly two heights in $`f(D)+\mathbb Z`$ do so. This applies even when $`C\cap D`$ is a single point. No other column contributes. Thus the local count is $`3+2(s(C)-1)`$ and the new star number satisfies

```math
S'+1=2(S+1).
\tag{14}
```

Iterating (14) from (13) gives $`S+1\lt2^{n+1}`$ for every $`n\ge64`$. Iterating it $`t`$ times from (10) gives (2). This proves both assertions of the theorem.

## 9. Fine finite covers of the cube

**Corollary.** For every $`n\ge64`$ and every $`\eta\gt0`$, the cube $`[0,1]^n`$ has a finite cover by closed convex sets of diameter less than $`\eta`$ in which every member meets fewer than $`2^{n+1}-2`$ members, including itself.

Indeed, (13) and (14) give $`S+1\lt (624/625)2^{n+1}`$, so $`S\lt2^{n+1}-2`$ since $`2^{n+1}/625\gt1`$. Scale the tiling until its uniform diameter bound is less than $`\eta`$. Intersect with the cube, discarding empty intersections and repeats. Local finiteness makes the resulting cover finite. Choose one original tile for each remaining piece. Meeting pieces have meeting representatives, so this restriction cannot increase the star number.

Lucien Lichtenbaum, *Sur un invariant topologique*, C. R. Acad. Sci. Paris 193 (1931), 1307–1308, considered arbitrarily fine finite closed covers of a compact metric space. On p. 1307 he distinguishes the other neighbors $`O_i`$ from the entire star $`F_i`$ of a cover member. His lower condition at $`p`$ requires some positive mesh threshold below which every such cover has a member with $`|F_i|\ge p`$. See <https://fr.wikisource.org/w/index.php?title=Fichier:Comptes_rendus_hebdomadaires_des_s%C3%A9ances_de_l%E2%80%99Acad%C3%A9mie_des_sciences,_tome_193,_1931.djvu&page=1311>.

On p. 1308 he uses $`O_i`$ for the upper condition and announces the value $`2^{n+1}-2`$ for the integral order of the Euclidean $`n`$-interval, <https://fr.wikisource.org/w/index.php?title=Fichier:Comptes_rendus_hebdomadaires_des_s%C3%A9ances_de_l%E2%80%99Acad%C3%A9mie_des_sciences,_tome_193,_1931.djvu&page=1312>. The note gives no proof of this value. The corollary contradicts the lower condition at that value for $`n\ge64`$, even with the larger count $`|F_i|`$. No reconciliation of the two counting conventions is needed.
