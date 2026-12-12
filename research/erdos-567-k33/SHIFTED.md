# Independent sets in sections of a shifted norm graph

**Partial result for [Erdős 567(ii)](https://www.erdosproblems.com/567) and [issue 1574](https://github.com/1337isnot1337/solved-conjectures/issues/1574), 12 December 2026.** This is a structural result about a possible red graph. It does not establish the Ramsey bound or give a counterexample.

## 1. Statement

Let $`q\ge5`$ be an odd prime power and write $`F=\mathbb F_q`$, $`E=\mathbb F_{q^2}`$. Write $`N`$ and $`\mathrm{Tr}`$ for norm and trace from $`E`$ to $`F`$. On the vertices

```math
 (x,a)\in E\times(F^\times\setminus\{1,-1\})
```

join distinct vertices when

```math
 N(x-y)=ab-1. \tag{1}
```

**Theorem.** This graph has $`q^2(q-3)`$ vertices, is $`K_{3,3}`$-free, and is regular of degree $`(q-3)(q+1)-q`$. Let $`I`$ be an independent set. With absolute implied constants, for every $`F`$-linear functional $`L:E\to F`$ and every $`s,t\in F`$,

```math
 \begin{aligned}
 \#\{(x,a)\in I:a=sN(x)+L(x)+t\}&\ll q^{15/8},
 \\ \#\{(x,a)\in I:0=sN(x)+L(x)+t\}&\ll q^{7/4}
 \quad\text{if }(s,L,t)\ne(0,0,0).
 \end{aligned} \tag{2}
```

In particular the graph cannot be covered by $`O(q)`$ sets each independent and lying in one such section. Even if every set in the cover only has bounded induced maximum degree, the cover needs $`\Omega(q^{9/8})`$ sets, by greedy coloring within each set. An independent set of size $`cq^2`$ for fixed $`c>0`$, if it exists, must have all but a vanishing fraction of its vertices outside any union of $`o(q^{1/8})`$ such sections.

The distinction matters for the Ramsey problem. For the [unshifted projective norm graph](NORM.md), a cover of order $`q`$ by sections of induced maximum degree at most one yields large independent sets after arbitrary deletions. It gives the linear Ramsey embedding bound for an entire family of subgraphs. The shift and the two deleted layers in (1) defeat that approach even allowing an arbitrary choice of the displayed sections. The theorem gives no upper bound of order $`o(q^2)`$ on the unrestricted independence number.

### Why this shift?

Consider $`N(x-y)=ab+c`$ for nonzero $`c`$. Rescaling both coordinates reduces the case $`-c`$ square to (1), prior to removing the exceptional layers. Indeed take $`d^2=-c`$ and divide both coordinates by $`d`$. Each layer $`a=\pm1`$ in that normalization is itself independent of size $`q^2`$.

If $`-c`$ is a nonsquare, one instead gets large independent sets on circles, even after arbitrary vertex deletions.

Take $`R=c/4`$. Choose a center $`z\in E`$ and $`h\in E`$ with $`N(h)=R`$. Write $`x=z+hu`$ and $`y=z+hv`$ with $`u,v`$ on the norm-one circle $`U`$. Let $`\chi`$ and $`\tau`$ be the quadratic characters of $`F^\times`$ and $`U`$ respectively. Then

```math
 N(x-y)-c=-R\,(u+v)^2/(uv).
```

For $`u+v\ne0`$ the element $`(u+v)^2/(uv)`$ of $`F`$ has character $`\tau(u)\tau(v)`$, by taking its $`(q-1)/2`$ power and using $`u^q=1/u`$. Thus choosing either fixed sign for $`\chi(a)/\tau(u)`$ gives an independent set on this circle. Opposite points cannot be adjacent since $`ab\ne0`$.

As the center ranges over all $`q^2`$ choices, every point occurs on exactly $`q+1`$ circles. Including both sign choices, every vertex belongs to exactly $`q+1`$ independent sets in a family of size $`2q^2`$. Hence every subset has an independent subset of relative size at least $`(q+1)/(2q^2)`$. This is a fractional cover of weight less than $`2q`$.

## 2. The cone model

On the four-dimensional $`F`$-space $`V=E\oplus F\oplus F`$ put

```math
 \begin{aligned}
 A((z,r,h),(z',r',h'))&=rh'+hr'-\mathrm{Tr}(z^q z'),
 \\ Q(X)&=A(X,X),\qquad \ell(X)=r,
 \\ B(X,Y)&=A(X,Y)+\ell(X)\ell(Y).
 \end{aligned}
```

The form $`A`$ is nondegenerate. The $`A`$-dual $`v`$ of $`\ell`$ is $`(0,0,1)`$, which has $`Q(v)=0`$, so $`B`$ is nondegenerate as well. The projective quadric $`\mathcal Q:Q=0`$ has the $`q^2`$ representatives $`P(x)=(x,1,N(x))`$ and the additional representative $`v`$. Distinct projective points on it are never $`A`$-orthogonal, by $`A(P(x),P(y))=N(x-y)`$ and $`A(P(x),v)=1`$. In particular it contains no line over $`F`$. Every projective line therefore meets it in at most two points.

Send $`(x,a)`$ to $`X=P(x)/a`$. Equation (1) becomes $`B(X,Y)=1`$. Distinct scalar multiples cannot have a common neighbor. For three other vertices their directions on $`\mathcal Q`$ are distinct, hence the three vectors are linearly independent. The common neighbor equations cut out an affine line. It meets the cone in at most two points, since an affine line on this cone would have to lie on a single generator, and the equations exclude the origin. This proves the forbidden-subgraph claim. For fixed $`(x,a)`$, every available $`b`$ gives $`q+1`$ solutions except $`b=1/a`$, which gives one. There is no loop because $`a^2\ne1`$. This proves the degree formula.

The two types in (2) are exactly the affine hyperplanes $`D(X)=1`$ and $`D(X)=0`$ for linear forms $`D`$ on $`V`$, with the vacuous case of zero $`D`$ excluded for the latter. We use the following elementary facts. A plane in projective three-space with isotropic $`A`$-normal meets $`\mathcal Q`$ in just that normal direction. A plane with nonisotropic normal cuts a nonsingular conic of $`q+1`$ points. Indeed the form on the three-dimensional subspace is then nondegenerate. A nondegenerate ternary form over $`F`$ represents zero nontrivially, by diagonalizing and intersecting two sets of size $`(q+1)/2`$ in $`F`$. Splitting off a hyperbolic plane gives coordinates in which the form is a nonzero multiple of $`uz-w^2`$. The conic has representatives $`(1,t,t^2)`$ and $`(0,0,1)`$.

## 3. Character estimates

We use the [multiplicative Weil bound, Theorem 5](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf#page=35) (Lidl and Niederreiter, Theorem 5.41). Characters are extended by zero at zero. For a nontrivial character $`\psi`$ of order $`m`$ and polynomials $`f,g`$ of bounded degree, the sum

```math
 \sum_{t\in F}\psi(f(t))\overline{\psi(g(t))}
```

is $`O(\sqrt q)`$ when $`f/g`$ is not an $`m`$-th power over $`\overline F`$. Apply the bound to $`fg^{m-1}`$, extracting the leading coefficient. The number of distinct roots is bounded independently of $`m`$.

We also need the following version in two variables. If a polynomial $`H`$ of total degree at most eight is not a square over $`\overline F`$, then

```math
 \left|\sum_{x\in F^2}\chi(H(x))\right|\ll q^{3/2}. \tag{3}
```

To verify it, factor $`H=c_0 S^2 R`$ with $`R`$ squarefree and nonconstant. One can take the factors over $`F`$ up to constants by grouping Galois conjugates. Replacing $`H`$ by $`c_0R`$ costs $`O(q)`$ from the zeros of $`S`$, by the polynomial zero bound. For sufficiently large $`q`$ choose an $`F`$-direction on which the highest homogeneous part of $`R`$ is nonzero, and in which no absolutely irreducible factor has identically zero directional derivative. Only boundedly many directions are excluded. Each such factor has a nonzero partial derivative since otherwise it is a power in the characteristic. Take this direction as the second variable. The resultant of $`R`$ and its derivative in that variable is a nonzero polynomial of bounded degree in the first variable. Except for boundedly many first coordinates, the resulting univariate polynomial is squarefree of positive degree. Apply the Weil bound on these lines and sum. Bounded $`q`$ can be included by increasing the constant.

## 4. Sections away from the origin

Consider $`D(X)=1`$. Each projective point $`[X]\in\mathcal Q`$ with $`D(X)\ne0`$ contributes at most one vertex, namely $`X/D(X)`$. In projective coordinates adjacency becomes

```math
 B(X,Y)-D(X)D(Y)=A(TX,Y)=0,
 \qquad T=1+v\ell-wD ,
```

where $`w`$ is the $`A`$-dual of $`D`$. Here 1 in the expression for $`T`$ denotes the identity. In this section we use the full incidence matrix on $`\mathcal Q`$, including loops if present. Its entries on pairs of distinct selected vertices agree with the original graph. The map $`T`$ is self-adjoint for $`A`$ and has rank at least three since $`B`$ is nondegenerate.

### Tangencies

Put $`F_0(X)=Q(TX)`$. Unless $`D=\pm\ell`$, this form is not identically zero on the algebraic quadric. Otherwise $`Q(TX)`$ is proportional to $`Q(X)`$ since the nondegenerate quadratic polynomial $`Q`$ is irreducible over the algebraic closure. By polarization $`T^2`$ is a scalar, necessarily one since $`T`$ fixes $`\ker D\cap\ker\ell`$ pointwise. If $`v,w`$ are independent, the coefficient of $`v\ell`$ in $`T^2-1`$ is two because $`\ell(v)=0`$, and the maps $`v\ell,vD,w\ell,wD`$ are linearly independent. If $`D=d\ell`$, the square is $`1+2(1-d^2)v\ell`$, giving just the two asserted exceptions. Both exceptional sections were deleted.

Consequently only $`O(q)`$ projective points have $`F_0=0`$, by the polynomial zero bound on the dense chart $`P(x)`$ of degree two. All remaining rows have $`q+1`$ ones. We freely discard $`O(q)`$ points from the independent set below but keep the **full** set of columns.

Suppose first that $`T`$ has rank three with isotropic kernel direction $`u`$. Then $`T(V)=u^\perp`$ with respect to $`A`$. For distinct directions $`X,Y`$ on $`\mathcal Q`$ other than $`u`$ the images $`TX,TY`$ are not proportional, since a line through $`X,Y`$ cannot contain a third quadric point $`u`$. Their neighborhood planes meet in a line through $`u`$. Remove that column. For the remaining good rows each row has $`q`$ ones and each pair has at most one common one.

Let $`m`$ good rows come from an independent set, and let $`h`$ be the sum of these rows after removing that column. Then

```math
 \sum h=qm,\qquad
 \sum h^2\le qm+m(m-1),\qquad
 \sum (h-m/q)^2\le qm
```

since there are $`q^2`$ columns. On the $`m`$ selected columns, $`h\le1`$ by independence. This gives $`m=O(q^{3/2})`$.

### A nonsquare in the codegree calculation

For the remaining maps $`T`$, we will restrict to good rows $`[X]`$ for which $`F_0(X)\ne0`$ and the restriction of $`F_0`$ to $`X^\perp`$ is nondegenerate. The second condition also loses at most $`O(q)`$ rows.

* If $`T`$ is invertible, the restriction is degenerate exactly when $`A(X,T^{-2}X)=0`$, since the radical would have to be spanned by $`T^{-2}X`$. This quadratic form is not identically zero on the quadric, by the same scalar-square argument.
* If $`T`$ has rank three with nonisotropic kernel direction $`u`$, it suffices to exclude $`A(X,u)=0`$. Otherwise $`T`$ sends $`X^\perp`$ isomorphically to the nondegenerate space $`u^\perp`$.

Exclude $`v`$ as well. For a good row put

```math
 H_X(Y)=F_0(X) F_0(Y)-A(TX,TY)^2 .
```

We claim that, on the affine chart $`Y=P(y)`$, the polynomial $`H_X(P(y))`$ has a zero of order two with nondegenerate quadratic part at $`y=x`$, using the representative $`X=P(x)`$. In fact the form $`H_X`$ has $`X`$ in its radical. On $`X^\perp`$ it is $`F_0(X)`$ times the form obtained by projecting off $`X`$ in the metric $`A(T\cdot,T\cdot)`$. Since the restriction is nondegenerate before projection and $`F_0(X)\ne0`$, its radical after projection is precisely $`\langle X\rangle`$. The derivative of $`P`$ at $`x`$ maps the two coordinate directions isomorphically onto $`X^\perp/\langle X\rangle`$. The claimed quadratic part follows by substitution.

In particular, for each good $`X`$ the polynomial $`H_X(P(y))`$ is nonzero and of degree at most four. For all but $`O(q)`$ good $`Z`$ we have $`H_Z(X)=H_X(Z)\ne0`$. For each such $`Z`$ the product $`H_X(P(y))H_Z(P(y))`$ cannot be a square over the algebraic closure. At $`x`$ its initial quadratic part has rank two, whereas the initial part of a square of order two is the square of one linear form.

### The matrix estimate

Let $`C`$ have good rows and columns, with entries $`\chi(H_X(Y))`$, which are independent of the chosen representatives. For each $`X`$ all but $`O(q)`$ entries of row $`X`$ of $`CC^{\mathsf T}`$ are $`O(q^{3/2})`$ by (3) and the preceding product calculation. Restoring or deleting the $`O(q)`$ omitted points affects any entry by $`O(q)`$. The other entries are bounded by $`q^2+1`$. The maximum absolute row sum is $`O(q^{7/2})`$, so the Euclidean operator norm of $`C`$ is $`O(q^{7/4})`$.

For two good rows with nonproportional images under $`T`$, their number of common ones in the full incidence matrix is

```math
 1+\chi(-\det A)\,\chi(H_X(Y)). \tag{4}
```

Indeed this counts isotropic directions on the orthogonal complement of $`\langle TX,TY\rangle`$. If that span is nondegenerate, the determinant square class on the complement is that of $`\det A/H_X(Y)`$. A binary form has two or zero isotropic directions according as the negative determinant is square or nonsquare. If $`H_X(Y)=0`$ the binary restriction has rank one, since there is no totally isotropic plane over $`F`$. It has one isotropic direction. For any fixed row at most two rows have proportional images, since the preimage of an image direction is at most a projective line. Their codegrees are $`q+1`$, giving an error matrix with absolute row sums $`O(q)`$ in (4).

For $`m`$ good rows from an independent set, sum the full rows into $`h`$. We have

```math
 \sum h=(q+1)m,\qquad
 \sum h^2\le m^2+O(q^{7/4}m)
```

by (4) and the matrix bound. With $`\bar h=(q+1)m/(q^2+1)`$, the sum of squared deviations is at most $`O(q^{7/4}m)`$, since $`(q+1)^2\ge q^2+1`$. On the selected columns $`h\le1`$. Thus $`m(\bar h-1)_+^2\ll q^{7/4}m`$, giving $`m=O(q^{15/8})`$. This proves the first part of (2).

## 5. Sections through the origin

Let $`U=\ker D`$ with $`D\ne0`$. If $`U`$ is tangent, its single projective direction contributes at most $`q-1`$ vertices. Otherwise $`A_U=A|_U`$ is nondegenerate. On $`U`$ write

```math
 B(X,Y)=A_U(RX,Y),\qquad
 R=1+w_0 A_U(w_0,\cdot),
```

where $`w_0`$ is the orthogonal projection of $`v`$ onto $`U`$. In particular $`w_0\ne0`$ since the normal to $`U`$ is nonisotropic. The map $`R`$ has rank at least two. Its possible kernel is spanned by $`w_0`$ with $`Q(w_0)=-1`$, so no conic point lies in the kernel.

Use coordinates on $`U`$ in which $`Q=\kappa(uz-w^2)`$ with $`\kappa\ne0`$. Use representatives $`X_t=(1,t,t^2)`$ for $`t\in F`$ and omit the final conic point at a cost of at most $`q-1`$ vertices. Put

```math
 K(t,s)=A_U(RX_t,X_s).
```

For each $`t`$ this is a nonzero polynomial of degree at most two in $`s`$. As a binary quadratic in homogeneous coordinates on the parameter line it has a repeated root exactly when $`Q(RX_t)=0`$, since this is the tangency criterion for the conic.

Suppose first that $`Q(w_0)\ne-2`$. Then only boundedly many $`t`$ have a repeated root, since

```math
 Q(RX_t)=(2+Q(w_0))A_U(w_0,X_t)^2
```

and the conic spans $`U`$. Omit these directions as well. For each fixed remaining $`t`$, there are at most two parameters $`t'`$ with $`K(t',\cdot)`$ proportional to $`K(t,\cdot)`$. Indeed the projective preimage of $`[RX_t]`$ under $`R`$ is at most a line and meets the conic at most twice. For every other $`t'`$ the quotient of the two quadratics has a simple zero or pole, so the character bound of Section 3 applies to every nontrivial character.

It follows that the matrix $`M_\psi=(\psi(K(t,s)))_{t,s}`$ on the retained directions satisfies

```math
 \|M_\psi\|\ll q^{3/4}\qquad(\psi\ne1). \tag{5}
```

Indeed each row of $`M_\psi M_\psi^*`$ has at most two entries of size at most $`q`$ requiring the trivial estimate, while every other entry is $`O(\sqrt q)`$, including the effect of the omitted directions. Use the maximum absolute row sum as before.

Now suppose $`Q(w_0)=-2`$. The sign of the exceptional character matters. Identify $`(u,w,z)`$ with the symmetric matrix with diagonal entries $`u,z`$ and off-diagonal entry $`w`$. Let $`W`$ represent $`w_0`$, so $`\det W=-2/\kappa`$. Set $`p_t=(1,t)^{\mathsf T}`$ and

```math
 J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
```

The reflection $`R`$ sends $`p_t p_t^{\mathsf T}`$ to

```math
 -\frac{1}{\det W}(WJp_t)(WJp_t)^{\mathsf T}.
```

This follows by multiplication, using the polar form of $`\kappa\det`$, for which $`A_U(W,X)=\kappa\,\mathrm{tr}((\mathrm{adj}\,W)X)/2`$. Pairing with $`p_s p_s^{\mathsf T}`$ gives

```math
 K(t,s)=\frac{\kappa^2}{4}\det(WJp_t,p_s)^2 .
```

For every nontrivial character other than $`\chi`$ we can apply the preceding argument to the nontrivial character $`\psi^2`$ of the linear forms in the determinant. Distinct parameters give nonproportional homogeneous linear forms since $`WJ`$ is invertible. Thus (5) still holds for those characters. For $`\chi`$ all nonzero entries are **positive**. Its matrix is the all-ones matrix with at most one deletion in each row and column. The same description, with at most two deletions, holds for the trivial character in both cases.

### Counting edges with multiplicative characters

Let $`S_t\subseteq F^\times`$ be the scalars with $`\lambda X_t\in I`$ for $`\lambda\in S_t`$, and put $`m=\sum_t |S_t|`$ on the retained directions. Define $`f_\psi(t)=\sum_{\lambda\in S_t}\psi(\lambda)`$. Orthogonality gives the number of ordered pairs in the set with $`B(X,Y)=1`$ as

```math
 \frac1{q-1}\sum_\psi f_\psi^{\mathsf T}M_\psi f_\psi,\qquad
 \sum_\psi\|f_\psi\|_2^2=(q-1)m.
```

Each summand involves a transpose because the equation uses the product of the two scalars. Its absolute value is at most $`\|M_\psi\|\|f_\psi\|_2^2`$. For the trivial character the all-ones part gives $`m^2`$ before division. In the reflection case the all-ones part of the quadratic character contributes a nonnegative real square. The deletion matrices have norm at most two. Applying (5) and the sum of squares formula therefore gives a lower bound

```math
 \frac{m^2}{q-1}-O(q^{3/4}m).
```

An independent set has at most $`m`$ such ordered pairs, even counting loops. Hence $`m=O(q^{7/4})`$, and restoring the omitted $`O(q)`$ vertices proves the second part of (2).

## 6. Sparse opponents forcing dispersed images

The proof gives more than (2). There are absolute constants $`K,\eta>0`$ such that **every** set of at least $`Kq^{15/8}`$ vertices within one section of either type spans at least $`\eta m^2/q`$ red edges, where $`m`$ is its size. To check this, in Section 4 discard the $`O(q)`$ exceptional rows and call the remaining size $`m'`$. The same calculation of the sum of squared deviations, which uses no independence, bounds it by $`O(q^{7/4}m')`$. This includes the isotropic-kernel case. By Cauchy–Schwarz the sum of the column counts over the selected $`m'`$ columns is at least

```math
 (m')^2/q-O(q^{7/8}m').
```

In Section 5 the counting formula gives at least $`(m')^2/(q-1)-O(q^{3/4}m')`$ pairs directly. Taking $`K`$ sufficiently large, removing at most $`m'`$ loops and dividing by two proves the assertion.

**Ramsey consequence.** For every sufficiently large odd prime power $`q`$ there is a graph $`H_q`$ without isolated vertices on $`t=\lceil q^{23/12}\rceil`$ vertices with

```math
 e(H_q)=O(q^{71/24}\log q)=o(q^3)
```

such that every copy of $`H_q`$ in the complement of (1) has fewer than $`\lceil Kq^{15/8}\rceil`$ vertices in **each** section from (2). In particular such a copy must use $`\Omega(q^{1/24})`$ sections in any cover by them. In the unshifted graph a blue copy can fit inside just one of the earlier sections, since a section inducing maximum degree one on $`\Omega(q^2)`$ vertices contains an independent set of at least half its size.

Indeed, put $`h=\lceil Kq^{15/8}\rceil`$ and take a random graph on $`t`$ labeled vertices with each edge present independently with probability $`p=Cq^{-7/8}\log q`$. For each injection of any $`h`$ of its labels into one section, the probability that no edge among these labels hits a red edge is at most

```math
 (1-p)^{\eta h^2/q}\le\exp(-\eta C K h\log q).
```

There are at most $`t^h q^{3h}`$ partial injections altogether, whether or not their images lie in some section. Choose $`C`$ so that $`\eta C K>6`$. The union bound shows that with probability tending to one no such injection has all its edges blue. The probability of any isolated vertex is at most $`t(1-p)^{t-1}=o(1)`$. The expected number of edges is at most $`pt^2/2`$, so some choice has both properties and at most $`pt^2`$ edges, as claimed.

For comparison, if the same lower bound $`\eta h^2/q`$ on red edges held for **every** $`h`$-set in (1), the same union bound would disprove Ramsey size linearity of $`K_{3,3}`$. The section estimates alone leave precisely the possibility that an embedding avoids all these concentrated sets.

## 7. Checks and open step

Run the [finite checker](check_shifted.py) with `python3 check_shifted.py`. It checks the forbidden configuration, the sign of the codegree formula, the degeneracy alternatives and the circle construction in small prime fields. At orders 5 and 7 the checks examine 1,255,380 vertex triples and 2,622,976 codegrees for the nonproportional pairs in (4). They also test 74 reflection sections and the two exceptional layers at each order. No independent review or Lean verification.

The remaining problem is to control sets with no concentration on the sections in (2), or to find a different mechanism forcing linear Ramsey bounds. In particular no conclusion about the Ramsey size linearity of $`K_{3,3}`$ follows merely from the failure of a section cover.
