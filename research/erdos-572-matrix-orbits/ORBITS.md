# Eight-cycles in incidence graphs of nilpotent matrix orbits

OpenAI Codex and Cinna Davis

## Abstract

How small can a transitive point set be if the orbits of specified one-parameter subgroups are to serve as lines of a $`C_8`$-free graph? We study determinant-one matrices congruent to the identity over a truncated polynomial ring. With $`q`$ directions over a sufficiently large odd field and $`q`$ points per line, the minimum over all finite depths and point stabilizers is exactly $`q^5`$ points. Even with short lines, the graph has $`O(n^{6/5})`$ edges on $`n`$ vertices. In characteristic two we prove the same edge bound at depth two for every choice of directions, with the exact minimum for sufficiently many directions and full lines. With $`q`$ directions and scalar first coefficients in characteristic two the lower bound of order $`q^5`$ holds at every depth. The order is attained at each depth at least two. We allow both four-cycles and six-cycles.

## 1. The construction and the bounds

Write $`F=\mathbb F_q`$ of characteristic $`p`$ and fix an integer $`D\ge1`$. Put

```math
 G=\{g\in\mathrm{SL}_2(F[t]/(t^{D+1}))\mid g\equiv I\bmod t\},
 \qquad G_i=\{g\in G\mid g\equiv I\bmod t^i\}.
```

Thus $`G_1=G`$ and $`G_{D+1}=1`$. Choose any subgroup $`H\le G`$. The points are the cosets $`Hg`$ and $`N=[G:H]`$. For $`y\in F`$ and for the additional direction $`\infty`$ put

```math
 N_y=\begin{pmatrix}1\\y\end{pmatrix}(-y,1),\qquad N_\infty=-E_{21},
 \qquad U_y=\{I+tbN_y\mid b\in F\}.
```

Here $`E_{ij}`$ is a matrix unit. The nonzero square-zero matrices are exactly the nonzero multiples of the $`N_y`$, as their image and kernel coincide in a line. Let $`\mathcal D\subseteq\mathbb P^1(F)`$ have size $`m`$. For each $`y\in\mathcal D`$ take the orbits of $`U_y`$ acting on the right as lines of direction $`y`$. Different tags give different line vertices even if their sets of points coincide. A point and a line are joined once if the line contains the point.

Each point has degree $`m`$. If $`\ell`$ is the number of lines then

```math
 e=mN,\qquad n=N+\ell,\qquad
 |L_y(Hg)|=\frac{q}{|U_y\cap g^{-1}Hg|}.
```

We call the lines **full** if every retained orbit has size $`q`$. Then $`n=N(1+m/q)`$. Allowing every parameter $`b`$ in the definition of $`U_y`$ alone gives no lower bound on $`N`$. For $`H=G`$ the graph is a star. No normality or field-linearity assumption is imposed on $`H`$.

Write $`L_i`$ for the image of $`H\cap G_i`$ under extraction of the coefficient of $`t^i`$. The subscript on $`L_i`$ indexes a matrix layer. We write $`L_y(P)`$ with a point argument for an incidence line.

**Theorem 1 (odd characteristic).** There are absolute constants $`C,q_0`$ such that, if $`q\ge q_0`$ is odd and $`m\ge 3q/4+C\sqrt q`$, then at every finite depth a $`C_8`$-free graph as above satisfies

```math
 N\le3\quad\text{or}\quad N\ge q^5 .
```

The small alternative forces $`N=1`$ for $`p\ge5`$. In particular the conclusion holds for $`m\ge(3/4+\varepsilon)q`$ and $`q`$ sufficiently large in terms of $`\varepsilon>0`$.

**Theorem 2 (characteristic two at depth two).** If $`q`$ is even and $`D=2`$, every $`C_8`$-free graph in this construction satisfies $`e=O(n^{6/5})`$, uniformly in $`H`$ and $`\mathcal D`$. With full lines, $`N\ge q^5`$ whenever

```math
 m\ge q/2+7\qquad\text{or}\qquad
 \binom{m-1}{2}\ge q(\sqrt q+6)\quad (m\ge3).
```

These assertions apply unchanged to inverse images of depth-two subgroups at greater depths.

**Theorem 3 (scalar first coefficients in characteristic two).** Suppose that $`q`$ is even, $`m\ge q`$ and $`D`$ is arbitrary. In a $`C_8`$-free graph we have

```math
 \begin{aligned}
 H\subseteq G_2 &\quad\Longrightarrow\quad N\ge q^5/1024,
 \\ L_1\subseteq F I &\quad\Longrightarrow\quad N\ge q^5/2^{20}.
 \end{aligned}
```

In both cases the lines are automatically full.

**Consequences.** Under the direction hypotheses of Theorem 1 or the stabilizer and direction hypotheses of Theorem 3 we again have $`e=O(n^{6/5})`$. Indeed $`m\le q+1`$, and $`N\gg q^5`$ gives $`mN=O(N^{6/5})`$. When $`N\le3`$, each line contributes at most three edges. Bounded field sizes give a linear bound by point degrees.

Full lines imply $`N\ge q>3`$ in the range of Theorem 1. With full lines the minimum in Theorem 1 and in the stated direction ranges of Theorem 2 is exactly $`q^5`$ points. The minimum is taken over the indicated family, with the directions fixed. It is attained at depth two and every allowed greater depth by taking the full inverse image of the example below. There is no assertion of attainment at depth one, where $`|G|=q^3`$. For $`m=q`$ the example has $`2q^5`$ vertices and $`q^6`$ edges. It also shows that the exponent in the edge bounds and the order in Theorem 3 are sharp.

**Example and proof of attainment.** Take $`D=2`$ and $`H=\{I+ct^2E_{12}\mid c\in F\}`$. This central subgroup has order $`q`$, the group has order $`q^6`$, and every line is full. A simple eight-cycle would give a product

```math
 W=\prod_{i=1}^4(I+tX_i),\qquad X_i=b_iN_{y_i},\qquad b_i\ne0,
```

with cyclically adjacent directions different. Use the polynomial product before truncation. Its fourth trace coefficient is nonzero. Indeed writing $`X_i=b_i v_i\ell_i`$ as a column times a row gives

```math
 [t^4]\mathop{\mathrm{tr}}W
 =\Big(\prod_i b_i\Big)\prod_i\ell_i v_{i+1}\ne0
 \qquad(v_5=v_1),
```

since $`\ker\ell_i=Fv_i`$. But return requires $`W\bmod t^3\in H`$, so $`W-I`$ starts in degree at least two with singular second coefficient. This contradicts $`\det(W-I)=2-\mathop{\mathrm{tr}}W`$ in degree four. Pulling $`H`$ back under reduction from any larger depth gives the same coset action and the same graph.

### Relation to the even-cycle problem

Erdős problem 572 asks for $`\Omega_k(n^{1+1/k})`$ edges in an $`n`$-vertex graph avoiding $`C_{2k}`$ for each fixed $`k\ge3`$ [1]. Bondy and Simonovits proved the corresponding upper order and recorded the matching examples for $`k=2,3,5`$ [2]. The first missing case asks for exponent $`5/4`$. A family with $`q`$ lines per point, $`q`$ points per line and $`O(q^4)`$ points would be a natural way to reach that exponent along a sequence of field sizes. The theorems above rule this out in their stated ranges. They give no upper bound of exponent $`6/5`$ for general $`C_8`$-free graphs.

The model and the polynomial trace test come from Samuel Korsky's construction [3]. His Theorem 1.1 treats $`k\ge7`$ in characteristic two. The example above specializes the construction and determinant argument to four steps, with the signed nilpotents for odd fields. We make no priority claim for that example or its edge exponent. The converse problem here is to force an actual simple cycle in a coset action. For example, at depth $`D\ge4`$ it suffices by conjugacy invariance to exclude the traces through degree four of all admissible four-step words from those of $`H`$. Even the cycle-free star with $`H=G`$ and $`m\ge2`$ fails this sufficient condition.

Bernardo Quintero [4] gives connectedness and spectral results for Korsky graphs with even $`q>4`$ and $`k\ge7`$ in Corollary 10. For sufficiently large fields he also counts alternating factorizations at a prescribed truncation. He uses interpolation on an irreducible curve to study returning words. These are precedents for the finite-field word arguments below. Our odd-field count prescribes the first matrix coefficient and the whole degree-four trace at once. It also controls the losses from excluding words that identify vertices after taking cosets.

Conlon, Mulrenin and Pohoata [5] study $`C_8`$-free subgraphs in a different incidence model with affine parallel classes in dimension five. Tyler B. Hughes [7] forces eight-cycles in specified last-coordinate lifts of $`W(p)`$ for primes $`p\ge5`$. Here the lines are entire tagged orbits. We do not treat arbitrary edge deletions, other choices of generators or general stabilizers at depths greater than two in characteristic two. The action is transitive on the point set, but we do not assume that it preserves the incidence graph.

## 2. Returns, coefficient layers and conjugation

**Recognizing simple cycles.** A word $`W`$ returns at $`Hg`$ precisely when $`gWg^{-1}\in H`$ in $`G`$. An internal conjugation locates a starting point. It leaves the chosen steps of the walk unchanged. By contrast, a constant change of basis in $`\mathrm{GL}_2(F)`$ permutes the projective directions and rescales the parameters. Applied to the graph it transports $`H`$ too. Applied just to a word it must respect the matrix data being prescribed.

All point stabilizers have the same first-coefficient image $`L_1`$. If four different tags occur and no single step coefficient or cyclically adjacent pair sum lies in $`L_1`$, a returning word gives four distinct points and four distinct lines. Indeed every point collision would give a return of one or two steps, taking the complementary interval if needed.

With $`L_1=0`$ it suffices that adjacent tags differ cyclically and all steps are nonzero. Two distinct nilpotent directions have invertible sum for any nonzero parameters, as one sees in the basis of their image lines. Opposite lines of a repeated tag cannot coincide, since the intervening step would join two points on a line of a different direction. This would equate two nonzero first coefficients in different directions. The same reasoning works when $`p=2`$ and $`L_1\subseteq FI`$, using off-diagonal pairs in place of first coefficients. Their directions have slopes $`y^2`$ and $`\infty`$ and hence remain distinct.

**Counting layers.** Put $`V=\mathfrak{sl}_2(F)`$ and $`h_i=q^3/|L_i|`$. The upper left entry of a group element is a unit, so three entries determine the fourth by the determinant equation. Reduction is surjective at every depth, $`G_i/G_{i+1}`$ is additively $`V`$, and

```math
 |G|=q^{3D},\qquad N=\prod_{i=1}^D h_i,\qquad
 [L_i,L_j]\subseteq L_{i+j}\quad(i+j\le D).
```

The last inclusion follows by taking the leading term of a group commutator. The $`L_i`$ are vector spaces over $`\mathbb F_p`$. Everywhere below additive characters and annihilators use the absolute field trace $`\mathop{\mathrm{Tr}}`$ and $`\psi(x)=\exp(2\pi i\mathop{\mathrm{Tr}}(x)/p)`$. For a perfect pairing, a subgroup of index $`h`$ has $`h`$ annihilator characters. Its indicator is their average. We also use that a nonzero polynomial of total degree $`d`$ vanishes on at most a fraction $`d/s`$ of a product of copies of an $`s`$-element set, by induction on the number of variables and the one-variable root bound.

A full tail of coefficient layers gives containment of the corresponding congruence subgroup, by counting backwards from $`G_{D+1}`$. We may then pass to smaller depth. Conversely, taking a full inverse image raises the depth without changing $`N`$ or the graph.

**A useful singular count.** If $`S\subseteq V`$ is additive and $`J`$ counts its nonzero singular elements, then

```math
 J^2\le(q+1)|S|.
```

Count ordered sums of two such elements. A zero sum has at most $`|S|`$ representations. A nonzero singular sum requires both terms on its own nilpotent line, giving at most $`q`$ choices. For invertible sum $`M`$, the affine equation $`\det(M-bN_y)=0`$ has nonzero constant term and at most one solution per direction. This proves the bound.

**Local matching.** Use determinant-one formal lifts, available by the three free entries. Suppose $`h=zI+t^sB`$ with $`z(0)=1`$ and $`s\le D`$. For fixed $`z`$ the identity

```math
 \det(h-zI)=1-z\mathop{\mathrm{tr}}h+z^2
```

determines the trace through degree $`D+s`$ from the matrix through degree $`D`$. Indeed a lift change of order $`D+1`$ affects the determinant on the left only from order $`D+s+1`$. If $`W=zI+t^sR`$ has matching trace through $`D+s`$, the traces and determinants of $`B,R`$ agree modulo $`t^{D-s+1}`$.

If $`B(0)=R(0)`$ is nonscalar, choose a vector $`v`$ independent of $`R(0)v`$. The bases $`(v,Bv)`$ and $`(v,Rv)`$ reduce both matrices to the same companion matrix by Cayley–Hamilton. The resulting conjugator is $`I`$ modulo $`t`$, and is $`I`$ modulo $`t^2`$ if $`B,R`$ already agree to that precision. Multiplication back by $`t^s`$ gives the required conjugacy at depth $`D`$, initially in the general linear group. In odd characteristic a scalar rescaling corrects its determinant, since every principal unit has a square root congruent to $`1`$ by successive lifting. We give the separate corrections needed in characteristic two below.

Finally, for a nonscalar two by two matrix the centralizer in $`\mathrm{GL}_2(F)`$ acts transitively on rational lines other than its eigenlines. In a split eigenbasis use diagonal ratios, in the irreducible case use multiplication by the quadratic extension field, and in the single Jordan block case use translations. There are at least $`q-1`$ such lines. For any four directions among them, a uniform centralizer element therefore puts all four in $`\mathcal D`$ with probability at least

```math
 1-\frac{4(q+1-m)}{q-1}=\frac{4m-3q-5}{q-1}. \tag{1}
```

## 3. Odd characteristic

We prove Theorem 1. Assume $`N<q^5`$. Since $`G`$ is a $`p`$-group, $`N\le q^5/p`$.

### Reducing the depth

The pairing $`\mathop{\mathrm{tr}}(XY)`$ on $`V`$ is nondegenerate for odd $`p`$. If $`h_j>1`$, choose $`0\ne Z\in V`$ annihilating $`L_j`$ under $`\mathop{\mathrm{Tr}}\mathop{\mathrm{tr}}(ZX)`$. The alternating form

```math
 (X,Y)\longmapsto\mathop{\mathrm{Tr}}\mathop{\mathrm{tr}}(Z[X,Y])
```

has radical $`FZ`$. Indeed cyclicity identifies the radical with the traceless centralizer of $`Z`$, and the full matrix centralizer is spanned by $`I,Z`$. For $`1\le i<j`$ the two layers $`L_i,L_{j-i}`$ are orthogonal. For any additive subspace $`U`$ we have $`|U||U^\perp|=q^3|U\cap FZ|\le q^4`$. Consequently

```math
 h_i h_{j-i}\ge q^2,\qquad \prod_{i\lt j}h_i\ge q^{j-1}. \tag{2}
```

This includes the middle index when $`j`$ is even. Every layer from six on is full. We work at depth five, increasing depth by inverse image if necessary.

If $`|L_1|>q^2`$, (2) at $`j=2`$ forces $`L_2=V`$. Inductively, if $`L_{j-1}=V`$ a missing layer $`j`$ would force $`L_1\subseteq FZ`$. Hence $`G_2\subseteq H`$. Points now form the additive quotient $`V/L_1`$. The images of the direction spaces $`FN_y`$ must be totally ordered by inclusion. Incomparable images would give elements $`x,w`$, each outside the other image, yielding the four corners $`0,x,x+w,w`$ on four distinct lines. Four images of size at least four would all contain the smallest of them, giving a $`K_{4,4}`$ on the lines through zero. Thus when $`m\ge6`$ we can choose three images of size at most three. Their original direction spaces span $`V`$ by the Vandermonde determinant, also if one label is infinite. In a chain their sum equals the largest of the three, so $`N\le3`$. This is sharp in characteristic three by any quotient of the additive group of order three. For $`p\ge5`$ the index must be one.

### The case $`L_1=0`$

Put $`P=\prod_{j=3}^5 h_j`$. The index bound gives $`|L_2|\ge pqP`$. At least $`|L_2|/3`$ of its elements are invertible. Indeed determinant cannot vanish throughout $`L_2`$, since by polarization the $`F`$-span would then be totally isotropic for a nondegenerate ternary form and have dimension at most one. Some output coordinate of the determinant in prime-field coordinates is a nonzero quadratic, giving the fraction $`1-2/p`$.

Failure of $`\mathop{\mathrm{tr}}(YL_j)=F`$ for $`Y\ne0`$ puts a nonzero scalar multiple of $`Y`$ in the absolute annihilator of $`L_j`$. Thus fewer than $`|L_2|/3`$ choices are lost, since

```math
 (q-1)\sum_{j=3}^5(h_j-1)\le(q-1)(P-1)<|L_2|/3 .
```

Fix an invertible survivor $`Y`$ and set $`\delta=\det Y`$. We construct a word with first coefficient zero and second coefficient $`Y`$. For $`z\ne0,1`$ the directions $`\infty,0,1,z`$ with respective parameters $`z-z^2,z-1,-z,1`$ give zero sum and second coefficient

```math
 Y_0=z(z-1)\begin{pmatrix}1&-1\\z&-1\end{pmatrix},
 \qquad \det Y_0=z^2(z-1)^3 .
```

None of the four lines is an eigenline of $`Y_0`$, by direct substitution. Choose $`x,y\in F`$ with $`y\ne0`$ on $`y^2=x+x^3/\delta`$. Such a point exists for large $`q`$ by the bounded-degree Lang–Weil estimate [6], since the cubic has simple roots and is not a square even over the algebraic closure. For $`z=1+x^2/\delta`$ we have $`xz=y^2`$, so $`\det Y_0/\delta=(x^3z/\delta^2)^2`$ is a fourth power. Rescaling all parameters by a common factor brings the determinant to $`\delta`$. The resulting second coefficient is similar to $`Y`$, since both are nonscalar of trace zero and determinant $`\delta`$. A constant similarity followed by (1) realizes $`Y`$ with retained tags.

Starting at $`j=3`$, suppose a conjugated word agrees with some $`h\in H`$ through degree $`j-1`$. The degree-$`j`$ discrepancy is traceless. Right multiplication of $`h`$ by $`H\cap G_j`$ can make it orthogonal to $`Y`$ by our choice of $`Y`$. Every such error lies in $`[V,Y]=Y^\perp`$, by trace duality and the centralizer dimension. Conjugation by an element of $`G_{j-2}`$ removes it without changing earlier coefficients. Iterating through degree five gives a return, which is simple by Section 2. This rules out $`L_1=0`$ under the contrary index bound.

### Finding the trace when $`1<|L_1|\le q^2`$

Take $`h`$ uniformly in $`H`$, write $`A=[t]h`$, $`B=[t^2]h`$ and $`T_i=[t^i]\mathop{\mathrm{tr}}h`$. The coefficient $`T_6`$ is intrinsic by Section 2 with $`z=1,s=1`$. We show that some $`h`$ satisfies

```math
 A\ne0,\qquad T_4\ne0,\qquad T_5=T_6=0. \tag{3}
```

First, $`\Pr(A\ne0,T_4\ne0)\ge2/9`$. When $`|L_2|>q`$, right multiplication by $`H\cap G_2`$ supplies uniform additive second and third coefficients $`U,V'`$ and changes $`T_4`$ by

```math
 -\det U+\mathop{\mathrm{tr}}(BU+AV').
```

The quadratic part survives on this space, by the same polarization argument as above. Thus the probability is at least $`(1-1/|L_1|)(1-2/p)`$. When $`|L_2|\le q`$, the index bound gives $`|L_1||L_3|\ge pq^3`$. At most a fraction $`1/p`$ of $`A`$ annihilate $`L_3`$ under the matrix trace, by the absolute annihilator count. On the remaining fibers the third layer changes $`T_4`$ by a nonzero additive map, giving probability at least $`(1-1/p)^2`$.

For $`\lambda_i\in F`$ consider

```math
 \mathbb E\,\mathbf{1}_{A\ne0}\,\psi(\lambda_4T_4+\lambda_5T_5+\lambda_6T_6).
```

The pairs $`(A,B)`$ are uniform on $`|L_1||L_2|`$ possibilities. Since $`\mathop{\mathrm{tr}}B=-\det A`$, the traceless part $`B_0`$ together with $`A`$ determines $`B`$.

If $`\lambda_6=0`$ and $`\lambda_5\ne0`$, average on right cosets of $`H\cap G_3`$. The third and fourth coefficients of a multiplier are additive. Their dual test is $`(\lambda_5B_0+\lambda_4A,\lambda_5A)`$, injective in $`(A,B)`$. At most $`h_3h_4`$ pairs pass, so the absolute mean is at most $`N/(q^6h_5)`$.

If $`\lambda_6\ne0`$, averaging first on $`H\cap G_4`$ gives the test $`(\lambda_6B_0+\lambda_5 A,\lambda_6 A)`$ and at most $`h_4h_5`$ surviving pairs. On each remaining fiber use the degree-three to degree-five coefficients $`U,V',W'`$ of $`H\cap G_3`$, which form an additive space. The change of phase is $`-\lambda_6\det U`$ plus a linear form, because the multiplier's own trace in degree six is $`-\det U`$. The character of the linear part is trivial on $`U=0`$ by the first test, and therefore descends to $`L_3`$. Extend that character to $`V`$ and expand the indicator of $`L_3`$ by its annihilator. Each complete twisted quadratic sum has absolute value $`q^{3/2}`$. Indeed on squaring its absolute value and differencing, every nonzero shift vanishes by nondegeneracy of the polar form. The absolute mean is consequently at most

```math
 \frac{h_4h_5 q^{3/2}}{|L_1||L_2||L_3|}=\frac N{q^{15/2}} .
```

If $`h_5>1`$, then $`h_2h_3\ge q^2`$ by (2), whence $`|L_1|\ge ph_4h_5\ge9`$. The first probability bound improves to $`8/27`$. Expand the two zero tests in (3) by character orthogonality and multiply the desired probability by $`q^2`$. The term at $`\lambda_5=\lambda_6=0`$ is at least $`8/27`$. Since the Fourier coefficients of $`\mathbf{1}_{T_4\ne0}`$ have absolute sum $`2(1-1/q)`$, the total error is at most

```math
 \frac{2qN}{q^6h_5}+\frac{2q^2 N}{q^{15/2}}
 \le\frac29+\frac{2}{3\sqrt q}.
```

This proves (3) for large $`q`$.

If $`h_5=1`$, the free fifth layer can adjust $`T_6`$ arbitrarily by pairing with $`A\ne0`$, preserving $`T_4,T_5`$. For fixed $`(A,B)`$ write $`M,L`$ for the additive changes of $`T_4,T_5`$ on $`H\cap G_3`$. The first dual test above bounds the fraction of pairs with $`\psi(\lambda L+\mu M)`$ trivial by $`1/(pq)`$ for each $`\lambda\ne0`$ and each $`\mu`$. If $`L`$ is not onto, at least $`p-1`$ nonzero $`\lambda`$ work with $`\mu=0`$. This loses a fraction at most $`(q-1)/(p(p-1)q)<1/6`$.

If $`M`$ always vanishes, the event $`A\ne0,T_4\ne0`$ is constant on each pair fiber and has probability at least $`2/9`$, so some good pair has $`L`$ onto. Otherwise $`M\ne0`$ on at least $`1-1/p`$ of the pairs, since $`M(U)=\mathop{\mathrm{tr}}(AU)`$ on their third coefficients. If $`L`$ is onto and $`M\ne0`$ kills $`\ker L`$, then at least $`q(1-1/p)`$ choices of $`\mu`$ give a nontrivial $`\psi(\mu M)`$ factoring through $`L`$. Each has a cancelling $`\lambda\ne0`$. Counting nonzero frequency pairs bounds the fraction of these obstructions by $`(q-1)^2/((p-1)q^2)<1/2`$. The two strict losses sum to less than $`2/3`$. Some pair therefore allows $`T_5=0`$ and a further change of $`T_4`$ on $`\ker L`$ to make it nonzero. Here $`M\ne0`$ forces $`A\ne0`$. This proves (3), including in characteristic three.

### Completing the argument from a word count

The next section proves the following count uniformly for odd $`q`$ sufficiently large. Given $`0\ne A\in V`$, $`f\in F`$, $`d\in F^\times`$, there are $`\gg q^3`$ ordered four-step words with first coefficient $`A`$, all directions avoiding the eigenlines of $`A`$, and

```math
 \mathop{\mathrm{tr}}W=2-\det(A)t^2+ft^3+dt^4. \tag{4}
```

For any additive $`S\subseteq V`$ of size at most $`q^2`$, at most $`O(q^{5/2})`$ such words have a repeated direction, a step coefficient in $`S`$ or a cyclically adjacent pair sum in $`S`$.

Apply this with $`A`$ from (3), $`f=T_3`$, $`d=T_4`$ and $`S=L_1`$. Conjugation by the constant centralizer of $`A`$ permutes the whole set counted before the exclusions. By (1), a fraction at least $`(4m-3q-5)/(q-1)`$ has all tags retained. Only now subtract the global $`O(q^{5/2})`$ exclusions. This order avoids any assumption that the centralizer preserves $`L_1`$. For $`m\ge3q/4+C\sqrt q`$ and sufficiently large absolute $`C`$, some word remains.

Its trace agrees with that of $`h`$ through degree six. Section 2 with $`z=1,s=1`$ conjugates it into $`H`$ by an element of $`G`$, since the common first coefficient $`A`$ is nonscalar. Its tags and the exclusions give a simple cycle. This completes Theorem 1 subject to the count.

## 4. Counting four-step words of prescribed trace

We prove the count used in Section 3. All constants in this section are absolute, and $`q`$ is sufficiently large and odd.

### Interpolation on a quadratic curve

Let $`P`$ be the polynomial on the right of (4). Introduce $`x=1+tw`$ with $`x^2-Px+1=0`$ and use the free rank-two $`F[t]`$-algebra

```math
 \mathcal A=F[t,w]/(w^2+B w+C),\qquad
 B=(2-P)/t,\qquad C=(2-P)/t^2 .
```

The quadratic is irreducible even over $`\overline F(t)`$. A rational root $`x`$ and its inverse would be integral over $`\overline F[t]`$, hence polynomial, and therefore constant, contrary to $`\deg P=4`$. Separability follows as $`P`$ is nonconstant. By Lang–Weil [6] this absolutely irreducible affine curve has $`q+O(\sqrt q)`$ rational points. We may omit the finitely many coordinates over which the quadratic in $`w`$ has a repeated root, and also $`t=0`$.

There are two Laurent expansions at infinity. In the first, $`w`$ has pole order three and in the second $`w=O(t^{-1})`$. Indeed replacing $`w`$ by $`t^3v`$ and dividing by $`t^6`$ gives two simple roots at $`t^{-1}=0`$, and the product of the expansions of $`w`$ is $`C`$. Thus $`x`$ has pole order four on the first branch and zero order four on the second, since its norm is one.

For $`a,b\ge3`$ let $`\mathcal V(a,b)`$ consist of elements of $`\mathcal A`$ with pole orders at most $`a,b`$ at these branches. Its dimension is $`a+b-1`$. For $`a\ge b`$, subtract the two expansions of $`u+vw`$ to see that $`\deg v\le a-3`$, and then $`\deg u\le a`$. The bound at the second branch determines exactly the coefficients of $`u`$ above degree $`b`$. For $`a<b`$ use the involution $`w\mapsto-B-w`$.

Set $`a_i=20+i,\ b_i=20-i`$ for $`0\le i\le4`$. Choose an ordered tuple $`E`$ of 37 rational points with distinct allowed $`t`$-coordinates. Impose the following conditions on vanishing at $`E`$.

1. On the kernel of reduction modulo $`t`$ in each $`\mathcal V(a_i,b_i)`$, evaluation on $`E`$ is injective.
2. For $`i<4`$ and each geometric point over $`t=0`$, evaluation on $`E`$ is injective on the kernel of evaluation at that point in $`\mathcal V(a_i,b_i-1)`$, over $`\overline F`$.
3. On each of $`\mathcal V(19,20)`$ and $`\mathcal V(20,19)`$ the 37 evaluations have rank 37.

The kernels in the first two requirements have dimension 37, since $`1,w`$ give both reduction coordinates and the constant function gives point evaluation. The two spaces in the last requirement have dimension 38. At each stage take a nonzero element of each space still required to lose dimension. Its norm is a nonzero polynomial of bounded degree in $`t`$, even for coefficients in $`\overline F`$. A zero excludes only a coordinate among its roots. Thus at every stage there are $`q+O(\sqrt q)`$ choices that lower all the required dimensions at once. This gives $`\gg q^{37}`$ tuples. The use of reduction modulo $`t`$ in the first condition retains both coordinates even for a double point over zero.

Let $`\mathcal U_i`$ consist of functions in $`\mathcal V(a_i,b_i)`$ vanishing on $`E`$. It has dimension two and reduces isomorphically to $`\mathcal A/t\mathcal A`$ by the first condition. Let $`F_i`$ be the row of its two basis functions reducing to $`(1,w)`$. The determinant of their coefficient matrix in the basis $`1,w`$ has degree at most $`a_i+b_i-3=37`$. Indeed the determinant of the two rows of branch evaluations is this polynomial times the difference of the expansions of $`w`$. It vanishes at the 37 coordinates of $`E`$ and equals one at zero, so for every $`i`$ it is

```math
 D_E=\prod_{(a,w_a)\in E}(1-t/a).
```

The vanishing subspace of $`\mathcal V(a_{i+1}+1,b_{i+1}+1)`$ has dimension four, since $`E`$ already imposes 37 conditions on the smaller space $`\mathcal V(a_{i+1},b_{i+1})`$. It contains the direct sum $`\mathcal U_{i+1}+t\mathcal U_{i+1}`$, direct by reduction, and also $`\mathcal U_i`$. Hence

```math
 F_i=F_{i+1}(I+tX_i),\qquad 0\le i<4,
```

with constant matrices $`X_i`$. Equality of determinants gives $`\det(I+tX_i)=1`$, so $`X_i^2=0`$. Multiplication by the unit $`x`$ shifts the two pole bounds by $`4,-4`$ and preserves the normalization at zero. Thus $`F_4=xF_0`$. For the reversed product $`W=(I+tX_3)\cdots(I+tX_0)`$ we get $`F_0W=x^{-1}F_0`$. This represents multiplication by $`x^{-1}`$ in a basis over $`F(t)`$, so $`\mathop{\mathrm{tr}}W=P`$. The coefficient $`d\ne0`$ forces nonzero factors and cyclically distinct adjacent tags.

Since $`x^{-1}=P-1-tw`$, the first coefficient of $`W`$ represents multiplication by $`-w`$ in the fiber algebra at zero. It is nonscalar of trace zero and determinant $`\det A`$. One fixed constant similarity identifies it with $`A`$ for every tuple. If $`v\ne0`$ belongs to the image of $`X_i`$, then $`F_i v=F_{i+1}v`$ belongs to $`\mathcal V(a_i,b_i-1)`$ and vanishes on $`E`$. The second condition implies that its reduction is a unit, as it vanishes at no geometric point of the fiber. A unit cannot be an eigenvector of multiplication by a nonscalar. Thus every image line avoids the eigenlines as required.

### Bounding the multiplicity

Suppose another tuple produces the same matrix $`W`$ before the fixed similarity. Its normalized row is $`gF_0`$ for a function $`g`$ in the fraction field, since the left eigenvalue $`x^{-1}`$ is simple there. At each infinity some entry of $`F_0`$ has pole order exactly 20 by condition 3. Hence $`g`$ has no pole at either infinity.

The adjugate of the coefficient matrix expresses $`D_E`$ as an $`F[t]`$-linear combination of the two entries of $`F_0`$. Applying that combination to $`gF_0`$ gives $`D_Eg\in\mathcal A`$, and the normalization gives $`D_Eg\equiv1\bmod t`$. At the conjugate points $`E^*`$ above the coordinates of $`E`$, the two entries of $`F_0`$ cannot both vanish. Otherwise the invertible evaluation matrix on the two sheets forces all four coefficients to vanish there, producing a double root of $`D_E`$. Thus $`g`$ is regular at these points and $`D_Eg`$ vanishes on $`E^*`$.

Now $`D_Eg\in\mathcal V(37,37)`$, of dimension 73. The 37 vanishing conditions and two reduction coordinates are independent already on $`\mathcal V(20,20)`$, by transporting condition 1 at $`i=0`$ under the sheet involution. At most $`q^{34}`$ choices remain. Each fixes the row $`gF_0`$, whose coefficient determinant determines the 37 coordinates of the other tuple. At most $`2^{37}37!`$ ordered tuples have those coordinates. Dividing the tuple count by this multiplicity gives $`\gg q^3`$ distinct products and hence at least as many ordered words.

### Single steps

Write the four step coefficients in order as $`X,Y,Z,J`$. For each fixed $`X`$ avoiding the eigenlines of $`A`$, there are $`O(q)`$ completions. Choose the image line of $`Y`$ and coordinates with $`X=E_{12}`$ and $`Y=uE_{21}`$. Write

```math
 A=\begin{pmatrix}a&b\\c&-a\end{pmatrix},\quad
 C=Z+J=A-X-Y,\quad e=-\det C,\quad
 ZJ=\frac e2 I+\begin{pmatrix}w&s\\r&-w\end{pmatrix}.
```

Here $`c\ne0`$ by the eigenline condition, $`u\ne0`$ and $`C`$ is invertible. The product $`ZJ`$ determines $`Z=(ZJ)C^{-1}`$ and $`J=C-Z`$. From the two prescribed trace coefficients, $`\mathop{\mathrm{tr}}(CZJ)=0`$ and $`\det(ZJ)=0`$, we get

```math
 \begin{aligned}
 w&=d/u-e/2,\qquad r+us=f-ua,
 \\ (c-bu)s&=-2ad/u+a(a^2+(b-1)c)-(b-1)f,
 \\ w^2+sr&=e^2/4 .
 \end{aligned}
```

Except for at most one $`u`$ the first equations determine everything rationally. At $`u=0`$ the term $`w^2`$ has a double pole with coefficient $`d^2`$, while $`sr`$ has at most a simple pole. Thus the last equation gives a nonzero polynomial of bounded degree after clearing denominators. At the exceptional $`u`$ the last equation is quadratic in $`s`$ with leading coefficient $`-u`$. This gives $`O(1)`$ choices for each image line of $`Y`$.

By Section 2 at most $`O(q^{3/2})`$ nonzero nilpotents belong to $`S`$. Rotating the four factors preserves their first sum and trace. Thus all excluded single steps together cost $`O(q^{5/2})`$ words.

### Adjacent pair sums

Fix $`B=X+Y`$ and put $`C=A-B`$, $`u=-\det B`$, $`e=-\det C`$. Both sums are invertible. Write $`XY=uI/2+P_1`$ and $`ZJ=eI/2+P_2`$. Recovery works as above and

```math
 \begin{aligned}
 \mathop{\mathrm{tr}}(BP_1)&=\mathop{\mathrm{tr}}(CP_2)=0,
 \\ -\det P_1&=u^2/4,\qquad -\det P_2=e^2/4,
 \\ \mathop{\mathrm{tr}}(CP_1+BP_2)&=f,\qquad
 \mathop{\mathrm{tr}}(P_1P_2)=d-ue/2 .
 \end{aligned}
```

If $`B,C`$ are independent, diagonalize $`B`$ over $`\overline F`$ as $`\mathop{\mathrm{diag}}(b,-b)`$. Order the eigenvectors to write

```math
 C=\begin{pmatrix}c&l\\m&-c\end{pmatrix},\quad m\ne0,\quad
 P_1=\begin{pmatrix}0&z\\K/z&0\end{pmatrix},\quad K=u^2/4,\quad
 P_2=\begin{pmatrix}v&s\\r&-v\end{pmatrix}.
```

The linear constraints give

```math
 2bv=f-mz-lK/z,\quad lr+ms=-2cv,\quad zr+(K/z)s=d-ue/2 .
```

Except for boundedly many $`z`$ these determine $`v,s,r`$. At infinity $`v`$ has a simple pole, $`s=O(z)`$ and $`r=O(1)`$. Thus $`v^2+sr=e^2/4`$ gives a genuine bounded-degree constraint. At exceptional $`z`$ the last linear equation has both coefficients nonzero and restriction of $`sr`$ to that line is quadratic with nonzero leading term. This leaves $`O(1)`$ choices per $`B`$.

If $`B,C`$ are proportional then $`B`$ is proportional to $`A\ne0`$, giving $`O(q)`$ choices. For each, the two prescribed norms define nonsingular conics in the same plane $`B^\perp`$, where the form is nondegenerate because $`\mathop{\mathrm{tr}}(B^2)=2u\ne0`$. There are $`O(q)`$ choices for $`P_1`$, each cutting the second conic by a line via the last pairing, with at most two intersections. As $`|S|\le q^2`$, the total adjacent loss is $`O(q^2)`$ including rotations.

### Repeated directions

Only opposite positions remain. If $`X,Z`$ have the same direction, fix that line and the line of $`Y`$ and write $`X=xE_{12}`$, $`Z=(R-x)E_{12}`$ and $`Y=uE_{21}`$ in the corresponding basis. Again write $`A`$ with rows $`(a,b),(c,-a)`$ and $`c\ne0`$. If $`J`$ uses neither line, then $`a\ne0`$, $`c-u\ne0`$ and

```math
 R=b+\frac{a^2}{c-u},\qquad f=au(2x-R),\qquad d=x(R-x)u(c-u).
```

Eliminating $`x`$ gives $`4d=(R^2-f^2/(a^2u^2))u(c-u)`$, a nonconstant rational expression in $`u`$ because of the pole at $`u=c`$. Thus only $`O(1)`$ choices remain per line pair. If $`J`$ shares the direction of $`Y`$, then $`a=0`$ and $`R=b`$. The first line $`Fv`$ determines the second as $`FAv`$, so only $`O(q)`$ line pairs occur. For each $`u`$ the equation $`x(b-x)u(c-u)=d`$ leaves at most two choices. Both opposite positions together therefore cost $`O(q^2)`$. This finishes the count and the proof of Theorem 1.

## 5. Characteristic two at depth two

Throughout this section $`p=2`$ and $`D=2`$. Assume the graph contains no $`C_8`$. Write $`Z_0=\{I+t^2aI\mid a\in F\}`$.

### A central scalar and short lines

Suppose first that $`H\cap Z_0`$ contains $`I+t^2aI`$ with $`a\ne0`$. For any pair of distinct directions $`y,z`$, the commutator of steps with parameters $`b,c`$ has scalar coefficient $`bc(y+z)^2`$ in degree two, or $`bc`$ if one direction is infinite. Choose $`b`$ uniformly nonzero and solve for $`c`$ to get $`a`$. Both parameters are marginally uniform nonzero. The steps $`x,w`$ commute as permutations of the points since their commutator belongs to every conjugate of $`H`$.

At a point $`P`$, join two tags if their lines through $`P`$ meet in at least four points. This auxiliary graph has no four-cycle. On such a cycle one could choose distinct common points greedily from the four consecutive intersections, producing a simple eight-cycle. Thus two tags have at most one common neighbor. Summing the binomial coefficients $`\binom{\deg y}{2}`$ gives at most $`\binom m2`$, so there are $`O(m^{3/2})`$ exceptional ordered pairs.

For a uniformly chosen point and ordered pair of distinct tags, consider

```math
 P,\quad Px,\quad Pxw,\quad Pw .
```

If $`Px\notin L_z(P)`$ and $`Pw\notin L_y(P)`$, commutation gives four distinct corners and four distinct lines. For instance $`Pxw=P`$ would put $`Px=Pw^{-1}`$ on $`L_z(P)`$, and coincidence of opposite lines violates one of the same exclusions. Away from exceptional pairs the first failure has probability at most $`3r_y(P)/(q-1)`$, where $`r_y(P)`$ is the number of parameters fixing $`P`$, since every point of $`L_y(P)`$ has that many preimages. Summing $`r_y(P)`$ over a line gives $`q`$. Thus the combined failure probability is bounded by

```math
 O(m^{-1/2})+\frac{6q(n-N)}{(q-1)Nm}.
```

The absence of a cycle forces $`e=Nm=O(n)`$, with bounded $`m`$ immediate. If every line is full and $`q\ge 16`$, $`m\ge4`$, then either four tags already yield a cycle by the intersection argument, or a nonexceptional pair at a point has failure probability at most $`6/(q-1)<1`$. This excludes the central scalar case in both exact ranges of Theorem 2, each of which implies $`q\ge16`$ and $`m\ge4`$.

### Two swaps

Assume henceforth $`H\cap Z_0=1`$. Squaring $`I+tX+t^2R`$ gives $`I+t^2\det(X)I`$ since $`X`$ is traceless. Hence $`L_1`$ is singular throughout and lies in one nilpotent direction. Move that direction to infinity by a constant basis change, choosing any direction if $`L_1=0`$. Use only the $`s\ge m-1`$ retained finite labels. Single nonzero steps and adjacent pairs in distinct finite directions cannot return, as their first coefficients are respectively outside the possible nilpotent line and invertible. In particular four distinct finite tags with nonzero steps suffice for simplicity on return.

Write $`K=L_2`$ and $`k_0=|K|`$. Projection away from scalars is injective on $`K`$, so $`k_0\le q^2`$ and $`|H|=|L_1|k_0\le q^3`$. An invertible $`M=\begin{pmatrix}a&b\\c&a\end{pmatrix}\in K`$ is nonscalar and gives a projective involution. It swaps two different finite labels $`y,z`$ exactly when

```math
 a(y+z)+byz+c=0. \tag{5}
```

No such $`M`$ can swap two retained pairs. To see this, order the pairs as $`(y_1,y_3),(y_2,y_4)`$, and let $`b_i`$ be the Vandermonde product on the three labels other than $`y_i`$. The Vandermonde minor identities give $`\sum_i b_iN_{y_i}=0`$. Let $`V_0`$ be the product of all six differences. For complementary indices $`k,l`$ we have $`b_i b_j(y_i+y_j)/V_0=y_k+y_l`$. Expanding the second coefficient of the product with these steps and dividing by $`V_0`$ therefore gives

```math
 \sum_{i\lt j}(y_k+y_l)\begin{pmatrix}1\\y_i\end{pmatrix}(y_j,1)
 =
 \begin{pmatrix}
 y_1y_3+y_2y_4&\sum_i y_i
 \\ \sum_{i\lt j\lt l} y_i y_j y_l&y_1y_3+y_2y_4
 \end{pmatrix}.
```

This is a nonzero solution of (5) for both pairs. Indeed the sum and product determine a pair, so the two equations are independent and the upper row cannot vanish. Their common solution line contains $`M`$. Rescaling the four parameters by a common square root realizes $`M`$ exactly in degree two, giving the forbidden return.

We use two consequences. First, if $`s>q/2+2`$, every invertible $`M`$ would swap two retained pairs. It has exactly one fixed point on the projective line, since its characteristic polynomial has a repeated rational root and $`M`$ is nonscalar. Among the remaining $`q/2`$ pairs, at most one complete pair would allow at most $`q/2+2`$ selected points including the fixed point. Thus all nonzero members of $`K`$ are singular and share a direction, so $`k_0\le q`$.

Second, even for smaller sets we have

```math
 s(s-2)\ge16q\quad\Longrightarrow\quad k_0\le q. \tag{6}
```

Suppose $`k_0>q`$. Color a finite label according as it occurs or does not occur as the kernel of a nonzero singular element of $`K`$. For any pair the solution subspace of (5) has size at least $`k_0/q>1`$. Its nonzero singular members have kernel one of the two labels, by substituting a multiple of $`N_r`$ or $`N_\infty`$. For a pair of the same color either only zero is singular, or the singular elements form the union of two proper binary subspaces. In the second case each subspace is proper because the other contains a nonzero member with a different kernel. Two proper binary subspaces cover at most three quarters of a vector space, by enlarging to hyperplanes. Thus each same-color pair has at least $`k_0/(4q)`$ invertible solutions. There are at least $`s(s-2)/4`$ such pairs and each invertible solution accounts for at most one. Since zero is also in $`K`$, this gives $`s(s-2)<16q`$, proving (6).

### Moment coordinates and the edge bound

Write $`X=\begin{pmatrix}\lambda&x\\ z&\lambda\end{pmatrix}`$. The map

```math
 \Phi(I+tX+t^2R)=
 \big(x,\sqrt{R_{12}+\lambda x},\lambda,
            \sqrt{R_{21}+\lambda z},z\big)
```

is a homomorphism into the additive group of $`F^5`$. The cross terms from matrix multiplication cancel those of $`\lambda x,\lambda z`$, and square root is additive. Its kernel is $`Z_0`$ by the determinant equation. Thus $`\Phi`$ is injective on $`H`$. Write its image there as $`(0,u,0,v,w)`$ with $`(u,v,w)`$ in an additive subgroup $`J`$. Exactly $`k_0`$ vectors have $`w=0`$. For $`w\ne0`$ every lift of an image vector is conjugate into $`H`$. The only discrepancy is scalar in degree two, and commuting the first coefficient $`wE_{21}`$ with $`\alpha E_{12}`$ gives all scalars.

Let $`\mathcal R`$ be the $`s`$ square roots of the retained finite labels. A finite step of parameter $`b`$ goes to $`b(1,r,r^2,r^3,r^4)`$ for $`r=\sqrt y`$. For four distinct roots, the four columns are independent by Vandermonde. By the monic quartic with those roots, their span contains $`(0,u,0,v,w)`$ precisely when

```math
 w+e_1v+e_3u=0, \tag{7}
```

where $`e_i`$ are the elementary symmetric functions. A vector of $`J`$ with $`w\ne0`$ in this span must have at least one zero coefficient, since four nonzero steps would return somewhere. Thus it belongs to a triple span.

For three distinct roots with elementary symmetric functions $`E_i`$, applying their cubic recurrence to the five coordinates gives

```math
 v=E_2u,\qquad w=(E_1E_2+E_3)u .
```

If $`w\ne0`$ this requires $`u\ne0`$. Fixing one root $`r`$, the other two $`j,l`$ satisfy

```math
 (r+j)(r+l)=r^2+v/u\ne0,\qquad
 (r+j)(r+l)(j+l)=w/u .
```

These determine $`j+l`$ and then $`jl=E_2+r(j+l)`$. Each root therefore occurs in at most one unordered triple spanning the vector.

Now average over ordered distinct quadruples. Equation (7) has at least $`|H|/q`$ solutions in $`J`$ for each quadruple by additivity. A nonzero vector with $`w=0`$ satisfies a nonzero polynomial equation of degree at most three, so the probability is $`O(1/s)`$. For $`w\ne0`$ the triple count just proved gives probability $`O(1/s^2)`$, including all four choices of triple. Thus for $`s\ge4`$

```math
 |H|/q\le 1+O(k_0/s)+O(|H|/s^2).
```

When $`s^2>C_0q`$ for a sufficiently large absolute $`C_0`$, (6) gives $`k_0\le q`$ and absorption gives $`|H|=O(q^2/s)`$. Hence $`N=q^6/|H|\gg q^4s\ge s^5`$. For $`s^2\le C_0q`$ use $`N\ge q^3\gg s^5`$. Bounded $`m`$ needs no estimate. Otherwise $`m\le s+1\le2s`$ gives $`mN=O(N^{6/5})`$. This proves the edge bound for the original graph, including any omitted tag at infinity.

### Exact minimum with more than half the directions

Suppose $`m\ge q/2+7`$, so $`s\ge q/2+6`$ and $`k_0\le q`$. We show that every vector with $`w\ne0`$ and $`(u,v)\ne(0,0)`$ admits a representation on four distinct retained roots with all coefficients nonzero. Fix two roots $`a,b`$ and put

```math
 \alpha=v+uab,\qquad \beta=u(a+b),\qquad \gamma=w+v(a+b).
```

For the other two roots $`c,d`$, (7) becomes $`\gamma+\alpha(c+d)+\beta cd=0`$. Choose $`a\ne b`$ with $`\Delta=\alpha^2+\beta\gamma\ne0`$ and $`(\beta,\gamma)\ne(0,0)`$. If $`u\ne0`$, then for fixed $`a`$ the polynomial $`\Delta`$ in $`b`$ has degree at most two with linear coefficient $`uw\ne0`$. Avoid its roots and $`a`$. If $`u=0`$, then $`\Delta=v^2\ne0`$ and one extra exclusion gives $`\gamma\ne0`$.

The map $`c\mapsto d=(\alpha c+\gamma)/(\beta c+\alpha)`$ is a nonidentity projective involution. At least $`2s-q-1`$ choices have $`c,d\in\mathcal R`$. Removing its possible fixed point and four incidences with $`a,b`$ leaves at least $`2s-q-6\ge6`$ choices. For each of $`a,b`$ at most one spanning triple contains it. If that triple contains the other fixed root, at most two choices of $`c`$ supply its third root. Otherwise the two variable roots must be its other two members, again costing at most two choices. Every triple contains $`a`$ or $`b`$. Thus at most four more choices are lost and the desired representation exists.

Consequently $`J`$ is contained in the union of $`w=0`$ and the axis $`u=v=0`$. An additive group lying in the union of two subgroups lies in one of them, by adding a member exclusive to each if both exist. Its size is therefore at most $`k_0`$ or at most $`q`$, giving $`N\ge q^5`$.

### A second threshold from point-line incidences

Set $`L=\binom{s}{2}`$ and suppose $`L\ge q(\sqrt q+6)`$. Feasibility with $`s\le q`$ gives $`q\ge16`$ and $`s(s-2)=2L-s>16q`$, so (6) applies. This threshold allows $`m`$ of order $`q^{3/4}`$ as $`q`$ grows.

Suppose $`J`$ contains a vector with $`uw\ne0`$. Translate all roots by $`\sqrt{v/u}`$. In four variables this preserves $`e_1`$ and replaces $`e_3`$ by $`e_3+(v/u)e_1`$. Thus we seek $`e_3=h=w/u\ne0`$ on the translated set. The triple tests continue to refer to the original roots.

Use the $`L`$ points $`P=(a+b,ab)`$ from unordered pairs of distinct translated roots. These are distinct and nonzero. For $`Q=(c+d,cd)`$ put $`\omega(P,Q)=P_1Q_2+P_2Q_1`$. The equation $`\omega(P,Q)=h`$ is exactly $`e_3=h`$ and defines $`L`$ distinct affine lines indexed by $`P`$. If $`n_l`$ counts the selected points on an affine line $`l`$, then summing over all $`q(q+1)`$ lines gives

```math
 \sum_l n_l=(q+1)L,\qquad \sum_l n_l(n_l-1)=L(L-1),\qquad
 \sum_l(n_l-L/q)^2=qL-L^2/q .
```

Cauchy–Schwarz on the selected lines gives at least $`L^2/q-\sqrt q L\ge6L`$ ordered incidences. A shared root cannot be zero since $`h\ne0`$. A common root costs at most $`2L`$, since $`e_3(a,b,a,d)=a^2(b+d)=h`$ determines at most one $`d`$ for each choice of common root. Spanning triples on the original set are disjoint, so at most $`s/3`$ occur. Adding a fourth root and partitioning into an ordered pair of unordered pairs costs at most $`6(s/3)(s-3)<4L`$ incidences. A surviving quadruple gives a forbidden return.

Thus $`J`$ lies in $`w=0`$ or in $`u=0`$. In the former case $`|J|=|J\cap\{w=0\}|=k_0\le q`$. In the latter choose four original roots with $`e_1\ne0`$ by fixing three and avoiding one further value. If $`|J|>q`$, the equation $`w=e_1v`$ has a nonzero solution in $`J`$. It has $`w\ne0`$, and $`u=0`$ precludes every triple span. Again there is a cycle. This proves the second threshold and completes Theorem 2.

## 6. Characteristic two with the first layer retained

By taking the full inverse image as in Section 2 we may start both Sections 6 and 7 at depth at least seven. This preserves the graph, the index and the first coefficient image.

We prove the first bound of Theorem 3. By a constant change of basis and restriction to $`q`$ tags we can work with all finite directions. Write

```math
 \pi X=(X_{12},X_{21})^\mathsf{T},\quad
 \omega(v,x)=v_1x_2+v_2x_1,\quad B_i=\pi L_i,\quad b_i=q^2/|B_i|,
 \quad P_i=\prod_{j=i}^D h_j .
```

Here $`b_i\le h_i`$. Put $`S_2=\{a\in F\mid aI\in L_2\}`$, so $`b_2=h_2|S_2|/q`$. In this and the next section all additive subspaces are binary and $`\psi(z)=(-1)^{\mathop{\mathrm{Tr}}(z)}`$.

Assume $`H\subseteq G_2`$ and $`N<q^5/1024`$. Then $`N=q^3h_2P_3`$, so

```math
 h_2P_3\lt q^2/1024. \tag{8}
```

This forces $`q\ge64`$. We shall construct a four-step return with cyclically different adjacent tags. Section 2 then gives a simple eight-cycle.

### Why only depths five and six remain

For $`j\ge5`$, commutators between layers $`2`$ and $`j-2`$ give the scalars with coefficients $`\omega(B_2,B_{j-2})`$ in $`L_j`$. If their additive span were proper, some nonzero trace multiple of $`\omega`$ would make those two projected layers orthogonal, requiring $`b_2b_{j-2}\ge q^2`$. This contradicts (8), since the layers are different. Thus $`L_j`$ contains all scalars.

Take $`j\ge6`$ and $`i=j-4`$. Let $`h\in H\cap G_2`$, $`g\in H\cap G_i`$ have leading coefficients $`Y,X`$ in degrees $`2,i`$, and write $`v=\pi Y`$, $`x=\pi X`$, with $`v',x'`$ the next projections. The coefficients of $`hgh^{-1}g^{-1}`$ in degrees $`j-2,j-1`$ are scalar with values $`\omega(v,x)`$ and $`\omega(v,x')+\omega(v',x)`$. Its degree-$`j`$ projection is

```math
 M(Y)x+\mathbf{1}_{i=2}M(X)v,\qquad
 M\left(\begin{pmatrix}a&b\\c&a\end{pmatrix}\right)
   =\begin{pmatrix}a^2&b^2\\c^2&a^2\end{pmatrix}. \tag{9}
```

Indeed the off-diagonal pair of a matrix commutator is the sum of each trace times the other pair in this characteristic. In $`hg-gh`$ the first relevant traces are $`[t^4]\mathop{\mathrm{tr}}h=\det Y`$ and $`[t^{i+2}]\mathop{\mathrm{tr}}g=\mathbf{1}_{i=2}\det X`$. Multiplication on the right by $`h^{-1}g^{-1}`$ adds $`\omega(v,x)(v+\mathbf{1}_{i=2}x)`$. Now $`(\det Y)x+\omega(v,x)v=M(Y)x`$.

If $`B_j`$ is proper choose a nonzero row $`\alpha`$ annihilating it under $`\mathop{\mathrm{Tr}}`$. On elements of $`H\cap G_{j-2}`$ with the first two coefficients scalar, the triple of their two scalar values and the degree-$`j`$ projection is additive since $`2(j-2)>j`$. The functional given by $`\alpha`$ on the last coordinate vanishes on the kernel of the first two. Extend the resulting binary functional on the two scalar coordinates. For some $`\beta,\gamma\in F`$ every commutator above then satisfies

```math
 \mathop{\mathrm{Tr}}\big(
 \alpha(M(Y)x+\mathbf{1}_{i=2}M(X)v)
 +\beta\omega(v,x)+\gamma(\omega(v,x')+\omega(v',x))\big)=0.
```

Taking $`g\in H\cap G_{i+1}`$ gives $`X=0`$ and arbitrary $`x'\in B_{i+1}`$, forcing $`\gamma=0`$ by (8). For $`i\ge3`$ the additive map $`Y\mapsto\alpha M(Y)+\beta(v_2,v_1)`$ therefore maps $`L_2`$ into the annihilator of $`B_i`$, of size $`b_i`$. Its image on $`V`$ has size at least $`q^2/2`$. For $`\alpha_1\ne0`$ set $`c=0`$, vary $`a`$ to fix the first coordinate arbitrarily and vary $`b`$ via $`\alpha_1b^2+\beta b`$ in the second. Interchange the two coordinates when necessary. This forces $`h_2b_i\ge q^2/2`$, contrary to (8). For $`i=2`$, taking $`Y=aI`$ gives $`\alpha S_2^2`$ in the annihilator of $`B_2`$, impossible if $`h_2<q`$ since then $`b_2<|S_2|`$.

Thus every layer from seven on is full, as is layer six when $`h_2<q`$. We may take $`D=5`$ in that case and $`D=6`$ otherwise.

### Two words and their determinant corrections

For a nonscalar $`Y\in V`$ with $`v=\pi Y\ne0`$, $`\delta=\det Y\ne0`$, let $`\rho\ne0`$ satisfy $`\mathop{\mathrm{Tr}}(\rho^4/\delta)=0`$. We can realize first coefficient zero, second coefficient $`Y`$, third projection $`\rho v`$ and trace $`\delta t^4`$. Choose $`\zeta`$ with $`\zeta^2/(1+\zeta)=\delta/\rho^4`$. Substitution $`\zeta=(\delta/\rho^4)u`$ reduces this to $`u^2+u=\rho^4/\delta`$, soluble since the image of $`u^2+u`$ is exactly the trace-zero subspace. The parameters at $`\infty,0,1,\zeta`$ are

```math
 \zeta(1+\zeta),\quad 1+\zeta,\quad \zeta,\quad 1
```

before common rescaling by $`\rho/(1+\zeta)`$. To verify this, put $`c=\zeta(1+\zeta)`$. Before scaling the first coefficient vanishes and the next two are

```math
 c\begin{pmatrix}1&1\\\zeta&1\end{pmatrix},
 \qquad \begin{pmatrix}c^2&c(1+\zeta)\\c^2&c^2\end{pmatrix}.
```

The second determinant is $`\zeta^2(1+\zeta)^3`$ and the third matrix differs from $`1+\zeta`$ times the second by a scalar. The eigenline of the second matrix has slope $`\sqrt\zeta`$ and avoids all four tags. After scaling, a constant similarity realizes $`Y`$ and its centralizer can avoid infinity. A scalar discrepancy in degree three can be removed by conjugation with first coefficient $`U\in V`$, since $`[U,Y]=\omega(\pi U,v)I`$. Such a first coefficient lifts to determinant one.

For the other word take $`a\ne0`$ and $`M\in V`$ with $`\det M=a^3`$ and $`\pi M\ne0`$. Put $`U=M/a`$ and write $`U=X+Y'`$ with both summands square-zero. We choose the decomposition below. Since $`\det U=a`$, the two-factor product has trace $`at^2`$ and determinant one. Cayley–Hamilton gives

```math
 W=((I+tX)(I+tY'))^2=I+at^2I+t^3M+t^4aXU .
```

Its trace is $`a^2t^4`$. The two words respectively have $`W=zI+t^s R`$ with

```math
 \begin{array}{c|c|c|c}
 z&s&\mathop{\mathrm{tr}}R&\det R\\ \hline
 1&2&\delta t^2&\delta
 \\ 1+at^2&3&a^2t&a^3
 \end{array}
```

by the determinant identity in Section 2.

In both cases we first arrange agreement with a target through degree $`s+1`$ by a determinant-one conjugation congruent to $`I`$. With trace agreement through $`D+s`$, Section 2 then gives a conjugator whose determinant $`d`$ is $`1`$ modulo $`t^2`$. We may lift the conjugator to formal series. The same determinant condition holds if, after the initial agreement, we use successive general linear corrections starting in degree at least two.

To correct $`d`$, multiply on the word side by the commuting matrix $`I+uR`$. Its determinant is $`1+u\mathop{\mathrm{tr}}R+u^2\det R`$. In the first case let $`u`$ have only odd powers starting at degree one, and in the second only even powers starting at degree two. At odd degree $`k\ge3`$ in the product with $`d`$, the new coefficient of $`u`$ in degree $`k-2`$ or $`k-1`$ enters with multiplier $`\delta`$ or $`a^2`$. Its square can first affect an odd degree at least $`2(k-2)+3>k`$, since $`d`$ has no linear term. Kill all odd coefficients successively. The resulting principal unit is a square over the perfect field $`F`$, so a scalar rescaling finishes. This explains the need for the initial extra order of agreement.

### The case $`h_2<q`$

At depth five seek the first word with a lift $`h\in H`$ having the prescribed $`Y,\rho v`$ and trace coefficients $`T_6=T_7=0`$. Already $`T_4=\delta`$ and $`T_5=\omega(v,\rho v)=0`$. The additive image of $`H`$ in its second coefficient and third projection has index $`J=h_2b_3`$ in $`V\times F^2`$. For each $`\rho\ne0`$ let $`K_\rho`$ consist of $`Y`$ for which $`(Y,\rho\pi Y)`$ belongs to that image. Then

```math
 |K_\rho|\ge q^3/J>1024q,\qquad M_0=\sum_{\rho\ne0}|K_\rho|.
```

We show that more than $`M_0/3`$ pairs are nonscalar, invertible and satisfy the required binary trace condition. Expand the image indicator in its $`J`$ annihilator characters. The signed count on invertible matrices is an average of sums of the form

```math
 \sum_{\det Y\ne0}\psi(l(Y))\sum_{\rho\ne0}
 \psi\big(\rho^4/\det Y+\rho c(\pi Y)\big)
```

for $`F`$-linear forms $`l,c`$. Moving the fourth power through the absolute trace shows the inner sum is $`q\mathbf{1}_{\det Y\cdot c(\pi Y)^4=1}-1`$. If $`c=0`$, the magnitude is at most $`q^2`$ for $`l\ne0`$ by removing the $`q^2`$ singular matrices, and at most $`q^3`$ for $`l=0`$.

For $`c\ne0`$ choose plane coordinates $`b=c(\pi Y),d`$ with determinant-one coordinate change. Absorb a linear form into the diagonal coordinate $`a`$ to write $`\det Y=a^2+bd`$, since the two plane quadratics have the same polar form and differ by the square of a linear form. Write $`l=\alpha a+\beta b+\gamma d`$. On the indicated locus $`a=b^{-2}+\sqrt{bd}`$, $`b\ne0`$. Summing over $`d`$ vanishes unless $`\gamma=\alpha^2 b`$. For $`\alpha\ne0`$ at most one $`b`$ remains. When only $`\beta`$ is nonzero the sum over $`b\ne0`$ is $`-1`$. Thus for $`l\ne0`$ the indicator contribution including the factor $`q`$ has magnitude at most $`q^2`$. For $`l=0`$ it cancels the other contribution exactly, since there are $`q(q-1)`$ points on the locus and $`q^3-q^2`$ invertible matrices.

The absolute signed imbalance is therefore at most $`q^3/J+2q^2`$. Dividing by $`M_0\ge(q-1)q^3/J`$ bounds the ratio by $`1/(q-1)+2q/(1024(q-1))<1/50`$. In each $`K_\rho`$ at most $`1+\sqrt{(q+1)|K_\rho|}`$ are singular by Section 2 and at most $`q`$ scalar. Together these are less than $`|K_\rho|/25`$ for $`q\ge64`$. Taking half the unsigned invertible count plus half the signed count, then discarding scalars, proves the assertion.

Fix a lift for any such pair. Multiply on the right by $`g\in H\cap G_3`$ with third coefficient $`zI`$ and fourth and fifth projections $`x,y`$. The additive triples $`(z,x,y)`$ have index at most

```math
 R_0=(h_3/b_3)h_4h_5,\qquad JR_0=h_2P_3\lt q^2/1024,
```

by counting the scalar kernel in layer three and the two subsequent projections. The changes in $`T_6,T_7`$ are

```math
 z^2+\omega(v,x),\qquad \delta z+\omega(v,y)+\rho\omega(v,x).
```

Indeed the multiplier contributes $`z^2,0`$ in those degrees from its own trace. A failed surjection onto $`F^2`$ puts a nonzero witness

```math
 \big(\sqrt\lambda+\mu\delta,(\lambda+\rho\mu)v,\mu v\big)
```

in the annihilator of the triples, using $`\omega`$ on the vector coordinates, for $`(\lambda,\mu)\ne(0,0)`$. For fixed $`\rho`$ and witness there are at most $`q`$ possible $`Y`$. A zero final pair implies $`\mu=0`$, fixing $`\lambda`$ and $`v`$ and leaving at most $`q`$ diagonals. Otherwise each choice of $`\mu\ne0`$ fixes $`v`$, then $`\lambda,\delta`$ and the unique diagonal. The bad count is at most $`(q-1)qR_0<M_0/1024`$. Thus we can impose both trace conditions. The first word and the determinant correction give a simple return.

### The case $`h_2\ge q`$

We now have depth six and $`P_3<q/1024`$. After matching a word through degree $`s+1`$, we can match each later layer $`j`$ provided

```math
 \omega(\pi R(0),B_j)=F. \tag{10}
```

Indeed the error is traceless by equality of determinants. Vary the target by $`H\cap G_j`$ to make the error trace-orthogonal to $`R(0)`$. These two conditions describe exactly $`[\mathop{\mathrm{Mat}}_2(F),R(0)]`$, by trace duality on all matrices and the two-dimensional centralizer. A general linear conjugation starting in degree $`j-s\ge2`$ removes the error. After all corrections use the determinant adjustment above. For each $`j`$, failure of (10) excludes at most $`(q-1)(b_j-1)`$ nonzero projected vectors by binary trace duality.

If $`S_2=0`$, the $`Y\in L_2`$ admitting third projection zero form an additive space of size at least $`|L_2|/b_3>1024qP_4`$. This follows by mapping $`L_2`$ to the third projection modulo $`B_3`$. Projection on this space is injective. Section 2 bounds the singular loss by $`1+\sqrt{(q+1)|L|}`$ for this space $`L`$, and the failures of (10) for $`j\ge4`$ cost at most $`q(P_4-1)`$. Choose an invertible survivor $`Y`$. With $`v=\pi Y`$, at least $`q/b_3>1024`$ scalars $`\rho`$ have $`\rho v\in B_3`$. The condition $`\mathop{\mathrm{Tr}}(\rho^4/\det Y)=0`$ costs at most one binary dimension. Choose a nonzero such $`\rho`$, adjust the third projection and use the first word.

If $`0\ne a\in S_2`$, the third coefficient $`M`$ of lifts of $`aI`$ runs over a coset of $`L_3`$. At least $`q^2/h_3-q`$ of these have $`\det M=a^3`$. To see this expand the coset indicator over its $`h_3`$ annihilator characters and the determinant test over $`q`$ frequencies. Frequency zero gives $`q^2/h_3`$. For each annihilator character, summation in the diagonal $`z`$ allows at most one nonzero frequency $`\lambda`$, since $`\mathop{\mathrm{Tr}}(\lambda z^2)=\mathop{\mathrm{Tr}}(\sqrt\lambda z)`$. The off-diagonal bilinear sum has magnitude $`q`$, by first summing in one coordinate. With the diagonal factor $`q`$ and the normalization $`1/(qh_3)`$ the total error is at most $`q`$. These solutions have distinct projections $`w=\pi M`$, since the determinant fixes the diagonal. Discard $`w=0`$.

Put $`U=M/a`$ as in the alternating word. The equations $`\det X=0`$, $`\mathop{\mathrm{tr}}(XU)=a`$ on $`X\in V`$ give precisely the decompositions $`U=X+Y'`$ into square-zero summands. There are $`q`$ choices, since the second condition gives an affine line of projections and the first fixes the diagonal. Both summands are nonzero and their directions differ. Relative to one solution $`X_0`$, all choices are

```math
 X=X_0+p'I+\tau U,\qquad (p')^2=a(\tau^2+\tau).
```

Indeed the pairing condition makes the difference of projections a multiple of $`\pi U`$, and taking determinants gives the scalar equation. The fourth projection of $`aXU`$ varies by $`p'w`$, covering $`\sqrt a\,w\ker\mathop{\mathrm{Tr}}`$ twice. The target fourth projection ranges over a coset of $`B_4`$. Unless $`B_4+\sqrt a\,w\ker\mathop{\mathrm{Tr}}=F^2`$, a nonzero annihilator row $`\alpha`$ of $`B_4`$ satisfies $`\sqrt a\,\alpha w\in\{0,1\}`$. This excludes at most $`2q(b_4-1)`$ vectors $`w`$.

Together with failures of (10) for $`j\ge5`$ at most $`2q(P_4-1)`$ nonzero vectors are lost. Including zero this is less than $`q^2/h_3-q`$, because $`h_3P_4<q/1024`$. Choose a survivor. There are $`q/b_4>1024`$ decompositions matching the desired coset. At most two use infinity, since specifying the direction of either summand determines at most one parameter. The remaining fourth discrepancy is scalar by the determinant equation and can be removed by a conjugation with first coefficient in $`V`$, since $`[V,M]`$ fills the scalars. Apply (10) and the determinant correction. The alternating word gives a simple return by Section 2. This proves $`N\ge q^5/1024`$.

## 7. Allowing scalar first coefficients in characteristic two

Continue with all finite directions and suppose $`L_1\subseteq FI`$. Put

```math
 r=|L_1|,\qquad t_0=|S_2|,\qquad B=|B_2|,\qquad C=2^{20}.
```

Squaring lifts of $`aI\in L_1`$ gives $`a^2I\in L_2`$, so $`t_0\ge r`$. If $`r\le1024`$, apply Section 6 to $`H\cap G_2`$, of index $`rN`$. A simple eight-cycle there would give a returning word with nonzero steps in cyclically different adjacent directions for $`H`$ too, still simple by Section 2. Hence $`rN\ge q^5/1024`$, as required.

Assume $`r>1024`$, so $`q\ge2048`$. If $`N<q^5/C`$, then by counting layers

```math
 N=\frac{q^6P_3}{rt_0B},\qquad P_3<\frac{rt_0B}{qC}. \tag{11}
```

We shall obtain $`h\in H`$ with first coefficient $`aI\ne0`$ and

```math
 T_4\ne0,\qquad T_5=\cdots=T_{D+2}=0,\qquad T_j=[t^j]\mathop{\mathrm{tr}}h .
 \tag{12}
```

These traces through $`D+2`$ are intrinsic because $`h-(1+at)I`$ is divisible by $`t^2`$. The same determinant identity gives $`T_2=a^2`$ and $`T_3=a^3`$.

### Choosing the first two coefficients

Write $`V_2=[t^2]h`$, $`u=\pi V_2`$. For each allowed $`a\ne0`$ the vectors $`u`$ range over a coset of $`B_2`$. For $`U\in V`$ with diagonal $`z`$ and projection $`x`$ put

```math
 \theta(U)=\mathop{\mathrm{tr}}(V_2U)=a^2 z+\omega(u,x),
 \qquad e_j=[F:\theta(L_j)],\qquad k_j=e_j-1\quad(j\ge3).
```

Here the index is additive. For each fixed $`a`$, the sum of $`k_j`$ over the $`B`$ choices of $`u`$ is at most $`h_j-1`$. Indeed $`k_j`$ counts the nonzero $`\mu`$ for which $`\mathop{\mathrm{Tr}}(\mu\theta)`$ kills $`L_j`$. The coefficient $`\mu a^2`$ specifies $`\mu`$ and the other two coordinates recover $`u`$. Define

```math
 K=k_3+h_3k_4+h_3\sum_{j=5}^D h_{j-1}k_j .
```

The weight of each $`k_j`$ is at most $`\prod_{3\le i<j}h_i`$, so telescoping gives mean at most $`(P_3-1)/B`$. At most one eighth of the pairs have $`K>8P_3/B`$.

For $`z\in S_2`$ take lifts $`g\in H\cap G_2`$ with second coefficient $`zI`$ and third coefficient having diagonal $`l(z)`$ and projection $`v(z)`$ additive in $`z`$. Such a binary linear section exists modulo $`G_4`$, since products of the increments start in degree four. Right multiplication changes $`T_4,T_5`$ by

```math
 z^2+a^2 z,\qquad az^2+a^3z+a^2l(z)+\omega(u,v(z)).
```

Indeed the multiplier's own trace contributes $`z^2,0`$ in these degrees. The third layer adds $`\theta(L_3)`$ to $`T_5`$ without changing $`T_4`$. Failure to fill $`F`$ in degree five gives a nonzero annihilator row $`(\alpha,w)=(\mu a^2,\mu u)`$ for $`L_3`$ with

```math
 \mathop{\mathrm{Tr}}\big((\sqrt{\alpha/a}+\alpha a)z+\alpha l(z)
                  +\omega(w,v(z))\big)=0
 \qquad(z\in S_2).
```

For a fixed row the coefficient $`\sqrt{\alpha/a}+\alpha a`$ lies in one coset of the annihilator of $`S_2`$, of size $`q/t_0`$. Each value $`c`$ allows at most three $`a`$, since $`\alpha+\alpha^2a^3=c^2a`$ and $`\alpha\ne0`$. Then $`u`$ is determined. Thus at most $`3h_3q/t_0`$ of the $`(r-1)B`$ pairs fail, a fraction below $`6/C`$ by (11).

Choose a pair giving full adjustment in degree five and

```math
 K\le8P_3/B<8rt_0/(qC).
```

In particular $`e_3=1+k_3<t_0/2`$. There are $`t_0/e_3>2`$ choices of $`z`$ permitting $`T_5=0`$ after using layer three, since the change modulo $`\theta(L_3)`$ is onto. The quadratic change of $`T_4`$ excludes at most two choices. Obtain $`T_4\ne0,T_5=0`$ and fix the resulting first two coefficients. The scalar change of the second leaves $`\theta`$ and $`K`$ unchanged.

### Prescribing the remaining trace

To preserve $`T_5=0`$ multiply by $`g\in H\cap G_3`$ with third coefficient $`U\in L_3\cap\ker\theta`$. The admissible $`U`$ project injectively to $`x=\pi U`$ since $`a\ne0`$, giving at least $`q^2/h_3`$ choices. The change in $`T_6`$ modulo $`\theta(L_4)`$ is $`\det U`$ plus an additive function of $`U`$. Indeed its cross terms are

```math
 \mathop{\mathrm{tr}}\big(([t^3]h)U\big)+\mathop{\mathrm{tr}}\big(V_2[t^4]g\big).
```

The fifth coefficient of $`g`$ is traceless and its fourth can be selected additively in $`U`$ modulo the free choice in $`L_4`$. The diagonal $`z`$ of $`U`$ is determined linearly by $`x`$, so $`\det U=z^2+x_1x_2`$ has only the product term outside the additive part. For any nontrivial character of $`F/\theta(L_4)`$ the resulting sum on the allowed subspace has magnitude at most $`q`$. Extend the additive part to the whole plane and expand the subspace indicator by its annihilator. Every complete sum has magnitude $`q`$ by summing first in one variable. Orthogonality therefore leaves at least

```math
 \frac{q^2/h_3-k_4 q}{e_4}\ \ge\ \frac{q^2}{2h_3e_4} \tag{13}
```

distinct third projections with $`T_5=T_6=0`$, since $`h_3k_4\le K<8q/C`$. Adjusting layer four does not change the third coefficient.

For each $`5\le j\le D`$ a multiplier in $`H\cap G_{j-1}`$ leaves all $`T_i`$ through $`j`$ unchanged. With $`X,Y`$ its coefficients in orders $`j-1,j`$ and $`V_3=[t^3]h`$, the changes of $`T_{j+1},T_{j+2}`$ are

```math
 \theta(X),\qquad \theta(Y)+\mathop{\mathrm{tr}}(V_3 X).
```

Here $`2(j-1)>j+2`$ and $`aI`$ pairs to zero with the relevant traceless coefficient. The pairs $`(X,Y)`$ form an additive space of index $`h_{j-1}h_j`$. If the second change fails to be onto on the kernel of the first, some $`\mu\ne0`$ detects that failure. Extend the induced binary functional on the first image to obtain $`\lambda\in F`$ for which

```math
 \mathop{\mathrm{Tr}}\big(\lambda\theta(X)+\mu\theta(Y)+
           \mu\mathop{\mathrm{tr}}(V_3X)\big)=0
```

on the pair space. There are $`k_j`$ possible nonzero rows $`\mu\theta`$ on $`Y`$, each with at most $`h_{j-1}`$ extensions since two extensions differ by an annihilator of $`L_{j-1}`$. On scalar $`X`$ the coefficient is $`\lambda a^2+\mu a^3`$, fixing $`\lambda`$. The remaining coordinates force $`\pi V_3`$. Hence at most $`h_{j-1}k_j`$ third projections fail at this $`j`$.

The total loss for $`j\ge5`$ is at most $`K/h_3<q^2/(2h_3e_4)`$ since $`e_4\le q`$. Choose a surviving projection from (13), once for all $`j`$. Set $`T_{j+2}=0`$ successively while preserving $`T_{j+1}`$. These changes preserve $`V_3`$. Even at $`j=D`$ only coefficients through degree $`D`$ are selected, with the higher traces fixed by the determinant identity. This proves (12).

### An elementary realization for nonzero scalar first coefficient

Here is a direct construction in the field sizes needed above. Write $`\xi=T_4/a^4\ne0`$. We first show that for $`q\ge128`$ more than four nonzero $`x\in F`$ satisfy

```math
 \mathop{\mathrm{Tr}}(x)=\mathop{\mathrm{Tr}}(\xi/x)=0.
```

Otherwise let $`E`$ be the monic polynomial with precisely those roots, each once, and let $`e=\deg E\le4`$. With $`n=q/2`$ put

```math
 T(X)=\sum_{j=1,2,4,\ldots,n}X^j,\qquad
 P_0(X)=X^n+\sum_{j=1,2,4,\ldots,n}\xi^j X^{n-j},
```

where both sums use powers of two. All nonzero roots of $`T`$ are simple and in $`F`$. At those outside $`E`$ we have $`\mathop{\mathrm{Tr}}(\xi/x)=1`$, so $`T/X`$ divides $`EP_0`$ with quotient of degree $`e+1`$. In degree $`n+e-16`$ the left product $`EP_0`$ has coefficient $`\xi^{16}`$, since the only power of two in $`[16-e,16]`$ is $`16`$. The product of $`T/X`$ and the quotient has zero there, since $`n/2+e<n+e-16<n-1`$. This contradiction proves the claim.

Each $`x`$ supplies two choices each of $`\lambda,b`$ satisfying $`\lambda(1+\lambda)=x`$ and $`b(1+b)=\xi/x`$. Hence more than 16 ordered pairs satisfy

```math
 \lambda(1+\lambda)b(1+b)=\xi .
```

For columns $`v=(r,s)^T`$ and $`w=(u,z)^T`$ put $`[v,w]=rz+su`$ and $`X(v)=(r,s)^T(s,r)`$. Choose columns $`v_1,v_2`$ with $`[v_1,v_2]=a\lambda`$, and set

```math
 v_3=(b/\lambda)v_1+((\lambda+1+b)/\lambda)v_2,\qquad
 v_4=v_1+v_2+v_3.
```

The four consecutive brackets divided by $`a`$ are $`\lambda,b,1+\lambda,1+b`$. The nonzero consecutive brackets give nonzero steps with cyclically distinct adjacent directions. Opposite directions may coincide. In $`W=\prod_{i=1}^4(I+tX(v_i))`$ the first coefficient has zero off-diagonals since the vectors sum to zero. Its diagonal equals the sum of the three pairwise brackets among $`v_1,v_2,v_3`$, namely $`a`$. The fourth trace coefficient is the product of the four consecutive brackets, equal to $`a^4\xi`$. The determinant forces the other trace coefficients as in (12).

Let $`V_0=[t^2]W`$. We need the four directions to avoid its eigenlines. Expanding $`V_0=\sum_{i<j}X(v_i)X(v_j)`$ gives

```math
 \begin{aligned}
 [v_1,V_0v_1]/a^3
 &=\lambda b(\lambda+1+b)+\lambda(1+b)(\lambda+b)
   +(\lambda+1+b)(1+b)(1+\lambda)
 \\ &=(1+b)^2+\xi/(1+b)+b^2\lambda .
 \end{aligned}
```

If this vanishes, $`\lambda=A/B'`$ with $`A=(1+b)^3+\xi`$ and $`B'=b^2(1+b)`$. Substitution gives

```math
 A(A+B')+\xi b^3(1+b)=0.
```

Since $`A+B'=1+b+\xi`$, this has degree at most four and takes the nonzero value $`\xi^2`$ at $`b=1`$. At most four pairs fail for $`v_1`$. Cyclic rotation acts by $`(\lambda,b)\mapsto(b,1+\lambda)`$, a permutation of the parameter pairs. It preserves $`V_0`$ because cycling a factor is conjugation by a matrix congruent to $`I`$ and the first coefficient is scalar. Thus at most 16 pairs fail in all. Choose a survivor.

For $`z=1+at`$, $`s=2`$, the matrices $`R=(W-zI)/t^2`$ and $`(h-zI)/t^2`$ have matching characteristic polynomials modulo $`t^{D-1}`$ by (12) and Section 2. Their reductions have trace $`a^2\ne0`$ and determinant $`T_4+a^4`$, so both have distinct geometric eigenvalues. A constant similarity realizes $`V_2`$, and the centralizer can keep the four directions finite. The companion bases of Section 2 now give a conjugator congruent to $`I`$. Because $`\mathop{\mathrm{tr}}R`$ is a unit, $`1+u\mathop{\mathrm{tr}}R+u^2\det R`$ ranges over every principal unit as $`u`$ ranges over $`tF[[t]]`$, by successive solution for its coefficients. Multiplication on the word side by $`I+uR`$ corrects the determinant. The resulting return is simple by the scalar first-coefficient test of Section 2. This proves Theorem 3.

## References and credits

OpenAI Codex developed and checked the arguments and prepared this manuscript with Cinna Davis. The construction, related factorization methods and classical estimates used here are credited below. The bounds are restricted to the stated orbit graphs. The unrestricted problem at $`k=4`$ remains open in this work.

[1] Erdős Problems, problem 572. https://www.erdosproblems.com/572

The corresponding formal statement is at https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/572.lean

For the distinction between asymptotic and finite cases see https://www.erdosproblemaday.com/report/572

[2] J. A. Bondy and M. Simonovits, *Cycles of Even Length in Graphs*, Journal of Combinatorial Theory B 16 (1974), 97–105. Theorem 1 and Remark 1 on page 98. https://www.renyi.hu/~miki/BondySimEven.pdf#page=2

[3] Samuel Korsky, *Bounds for the Turán Number of an Even Cycle*, Theorem 1.1 and Section 2. https://hexagonmath.org/pdf/2612.02113v1#page=2 and https://hexagonmath.org/pdf/2612.02113v1#page=3

[4] Bernardo Quintero, *Diameters and eigenvalues of the Lazebnik–Ustimenko graphs*, Corollary 10, Theorem 11 and Proposition 14. https://certxiv.org/abs/certxiv%3A2612.00161/diameters-and-eigenvalues-of-the-lazebnik-ustimenko-graphs

[5] David Conlon, Eion Mulrenin and Cosmin Pohoata, *Two counterexamples to a conjecture about even cycles*, Theorem 3.1. https://arxiv.org/pdf/2603.24515#page=4

[6] Serge Lang and André Weil, *Number of Points of Varieties in Finite Fields*, American Journal of Mathematics 76 (1954), 819–827. https://doi.org/10.2307/2372655

For a formulation uniform in bounded complexity see Terence Tao, *The Lang-Weil bound*. https://terrytao.wordpress.com/2012/08/31/the-lang-weil-bound/

[7] Tyler B. Hughes, Eight-Cycles in $`(p_1,l_1)`$-Lifts of $`W(p)`$ for Primes $`p\ge5`$ and $`C_8`$-Free $`B\Gamma_4`$ Graphs up to $`q=27`$. https://mathdiscoveries.org/static/papers/generalized-quadrangle-c8-lift/2026-12-13-v8/generalized-quadrangle-c8-lift-2026-12-13-v8-paper-ams.pdf#page=1
