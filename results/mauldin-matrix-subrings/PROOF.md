# The Hausdorff dimensions of real two-by-two matrix rings

**Theorem.** The set of Hausdorff dimensions of Borel subrings of $`M_2(\mathbb R)`$ is

```math
[0,1]\ \cup\ \{2,3,4\}.
```

This answers [R. Daniel Mauldin, Problem 4.6](https://sites.math.unt.edu/~mauldin/papers/no153.pdf#page=6). The answer is the same for analytic subrings and with or without an identity requirement. Here *analytic* means a continuous image of a Polish space. We work with the Euclidean metric on entries. Changing the norm has no effect.

The examples up to dimension one are due to Goldstein, as recorded in Mauldin's Example 4.5. For an additive Borel subgroup $`G`$ of the reals of the desired dimension, take the upper triangular matrices with integer diagonal and upper right entry in $`G`$. Such groups exist by the Erdős–Volkmann theorem. The resulting ring is a countable union of copies of $`G`$ and contains the identity. The diagonal, upper triangular and full matrix algebras supply dimensions two, three and four.

The main difficulty in the converse occurs already for triangular rings. Both diagonal projections can have dimension zero, and a product of two dimension-zero sets need not have dimension zero. We first prove a gap theorem for coordinatewise rings which does not require any single coordinate projection to have positive dimension.

## 1. A gap for coordinatewise multiplication

**Proposition.** Let $`B`$ be an analytic subring of $`\mathbb R^m`$ with coordinatewise addition and multiplication, for any finite $`m\ge 1`$. If $`\dim_H B>0`$, then $`\dim_H B\ge 1`$.

Here is the mechanism. At a given resolution we record the decay of the marginal masses along all intermediate dyadic scales. In a limiting profile, some coordinate has positive slope on a set of scales accumulating at zero. Sums of those scale parameters can reach any desired positive frequency exponent. We condition independent factors near the corresponding scales and take differences to remove their centers. Multiplicative Fourier decay then applies at the remaining, shorter range of scales. The coordinate and the list of scales may change with resolution. Compactness and a finite pigeonhole argument give a single polynomial that works at all resolutions.

### 1.1. The Fourier input

We use [Orponen, de Saxcé and Shmerkin, Theorem 1.5](https://arxiv.org/pdf/2309.03068v2#page=2), abbreviated here to ODS. For $`0\lt s\lt 1`$ and an integer $`k`$ with $`ks>1`$, there exist $`\eta,\tau\in(0,1)`$ such that for independent variables $`Y_j`$ with laws $`\nu_j`$ on $`[-1,1]`$, at sufficiently small $`\delta>0`$,

```math
I_s^\delta(\nu_j)\le\delta^{-\eta}\quad(1\le j\le k)
\quad\Longrightarrow\quad
\left|\mathbb E\,e\!\left(\zeta\prod_{j=1}^k Y_j\right)\right|
\le |\zeta|^{-\tau}
\quad(\delta^{-1}\le|\zeta|\le 2\delta^{-1}),
```

where $`e(t)=\exp(2\pi i t)`$. The energy on the left is the ordinary $`s`$-energy after convolution with the fixed smooth kernel at scale $`\delta`$ specified in that paper. We will use the sufficient condition

```math
\nu_j([x-r,x+r])\le H r^{2s}
\qquad(\delta\le r\le 1,\ x\in\mathbb R),
\qquad H\ge 1.
\tag{1}
```

Indeed, (1) gives $`I_s^\delta(\nu_j)\le C_s H`$. For radii above $`\delta`$ the convolved measure satisfies the same ball estimate up to a fixed factor. Below $`\delta`$, its density is at most $`C H\delta^{2s-1}`$ by the support and size of the kernel. Integrating the ball bounds against $`s r^{-s-1}\,dr`$ proves the assertion, with the radii above one contributing a bounded amount.

For independent real $`X_j`$ and independent copies $`X'_j`$, repeated Cauchy–Schwarz gives

```math
\left|\mathbb E\,e\!\left(\xi\prod_{j=1}^k X_j\right)\right|^{2^k}
\le
\mathbb E\,e\!\left(\xi\prod_{j=1}^k (X_j-X'_j)\right).
\tag{2}
```

At the first step, take the mean square of the inner expectation over $`X_1`$ by Cauchy–Schwarz in all the other variables. Expanding replaces $`X_1`$ by its difference with an independent copy. Repeat in each remaining variable, keeping the previous pairs among the outer variables. The right side is real and nonnegative.

### 1.2. Recording the marginal masses

Adjoin the identity to $`B`$ if necessary. This replaces it by a countable union of translates and preserves its dimension and analyticity. Choose $`0\lt d\lt\dim_H B`$. By Frostman's lemma for analytic sets and compact approximation there is a probability measure $`\mu`$ on a compact subset of $`B`$ with $`\mu(B(x,r))\le C r^d`$. Translating by an integer multiple of the identity, arrange that the support lies in $`[1,L]^m`$ for some fixed $`L`$.

Write $`\mu_i`$ for its coordinate marginals and $`D_\ell(u)`$ for the half-open dyadic interval of length $`2^{-\ell}`$ containing $`u`$. At resolution $`n`$, for a sample $`x`$ define

```math
p_{i,n,x}(\ell/n)=-\frac1n\log_2\mu_i(D_\ell(x_i)),
\qquad 0\le\ell\le n,
```

and interpolate linearly. Null cells can be ignored. Let $`\mathcal H`$ denote the compact space, in the uniform norm, of tuples of nondecreasing 1-Lipschitz functions $`h_i`$ on $`[0,1]`$ with

```math
h_i(0)=0,\qquad \sum_{i=1}^m h_i(t)\ge dt\qquad(0\le t\le1).
```

For every fixed $`\gamma>0`$, the profiles $`p_{n,x}`$ have distance less than $`\gamma`$ from $`\mathcal H`$ outside an exceptional set of summable mass as $`n`$ varies.

To see this, for every pair of levels $`a\le b`$ discard points for which some marginal child at level $`b`$ has mass less than $`2^{-(b-a)-\sqrt n}`$ times its level $`a`$ parent. There are at most $`2^{b-a}`$ children, so the cost per coordinate and pair of levels is at most $`2^{-\sqrt n}`$. Also discard points in joint dyadic cubes whose mass is below $`2^{-\sqrt n}`$ times the product of their marginal interval masses. Summing the products over all cubes costs one at each level. These losses are summable even after multiplying by $`O_m(n^2)`$.

On the surviving set, the profiles start at $`O(1/n)`$ since there are finitely many occupied unit intervals. Each increment over grid times is between zero and the time increment plus $`1/\sqrt n`$. The Frostman bound for the joint cubes gives $`\sum_i p_{i,n,x}(t)\ge dt-O(1/\sqrt n)`$. Hence any sequence of surviving profiles with $`n`$ tending to infinity has a uniformly convergent subsequence with limit in $`\mathcal H`$, by taking a subsequence first on rational times and then using the increment bound. This proves the assertion.

### 1.3. Selecting scales for a product

Fix $`0\lt\rho\lt1`$. Our target is a dimension lower bound $`1-\rho`$. Put $`s=d/(4m)`$ and fix an integer $`k_0`$ with $`k_0s>1`$.

For each $`h\in\mathcal H`$ we choose **one coordinate** $`i`$ as follows. Some coordinate satisfies $`h_i(u)\ge du/m`$ along a sequence $`u\downarrow0`$. By absolute continuity the set

```math
E=\{v\in(0,1): h_i'(v)\text{ exists and }h_i'(v)\ge 2s\}
```

has positive measure in every interval $`(0,b)`$ with $`b>0`$. For every $`t\in[\rho,1]`$ we can write

```math
t=v_1+\cdots+v_k,\qquad v_j\in E,\qquad k\ge k_0.
\tag{3}
```

In fact, put $`F=E\cap(0,\rho/8)`$. The convolution of the indicator of $`F`$ with itself is continuous, nonnegative and has positive integral. Thus $`F+F`$ contains an open interval $`(b,c)\subset(0,\rho/4)`$. Choose $`a\in E`$ smaller than both $`c-b`$ and $`\rho/(4k_0)`$. Some integer $`q\ge k_0`$ satisfies $`t-qa\in(b,c)`$. Use two terms from $`F`$ and $`q`$ copies of $`a`$.

Take the constants $`\eta,\tau`$ from ODS for $`s,k`$. Choose a sufficiently small $`w>0`$ and put $`a_j=v_j-w/k`$. We can arrange that $`[a_j,a_j+3w]\subset(0,1)`$ and

```math
\sum_{j=1}^k a_j=t-w,\qquad
h_i(a_j+u)-h_i(a_j)\ge 2s u-\eta w/100
\quad(0\le u\le 3w).
\tag{4}
```

Indeed, both arguments lie within $`3w`$ of the point of differentiation, and each error from linear approximation is $`o(w)`$.

### 1.4. A uniform estimate near the selected profile

Let $`0\lt\beta\lt\eta w/1000`$. Take a measurable class $`A`$ of samples with $`\mu(A)\ge 2^{-\beta n}`$ such that every $`p_{n,x}`$ in the class is within $`\beta`$ of $`h`$ in uniform norm. Write $`\lambda`$ for the $`i`$-th marginal of $`\mu`$ conditioned on $`A`$.

For independent $`X_1,\ldots,X_k`$ with law $`\lambda`$ we claim that

```math
\left|\mathbb E\,e\!\left(\xi C_0\prod_{j=1}^k X_j\right)\right|
\le 2^{-\sigma n}
\quad\text{if}\quad
\left|\frac{\log_2|\xi|}{n}-t\right|\lt w/4.
\tag{5}
```

Here $`1\le C_0\le C_*`$ for any fixed $`C_*`$. The exponent $`\sigma>0`$ is independent of $`n,A,C_0,C_*`$, and the lower threshold on $`n`$ may depend on $`C_*`$. We use the data in (3)–(4).

For each $`j`$, put $`\ell_j=\lfloor n a_j\rfloor`$ and condition $`X_j`$ on its level $`\ell_j`$ parent interval $`I_j`$. Discard intervals with $`\lambda(I_j)\lt 2^{-\beta n}\mu_i(I_j)`$. Their total probability is at most $`2^{-\beta n}`$ for that factor. Work on any remaining tuple of positive-mass parents. Set

```math
\delta=\left(|\xi|C_0\,2^{-\sum_j\ell_j}\right)^{-1}.
```

For all sufficiently large $`n`$,

```math
wn/2\le \log_2(1/\delta)\le 2wn.
\tag{6}
```

We bound the mass of intervals of radius $`r 2^{-\ell_j}`$ for the conditional law on $`I_j`$, with $`\delta\le r\le 1`$. Put $`p=\lfloor\log_2(1/r)\rfloor`$. Such an interval meets at most four dyadic intervals $`J`$ of level $`\ell_j+p`$ in $`I_j`$. Whenever $`\lambda(J)>0`$, choose a point of $`A`$ projecting into $`J`$. Its profile and (4), allowing $`2/n`$ for rounding by the Lipschitz bound, give

```math
\begin{aligned}
\frac{\lambda(J)}{\lambda(I_j)}
&\le 2^{2\beta n}\frac{\mu_i(J)}{\mu_i(I_j)}
\\ &\le 2^{4\beta n+2}\,2^{-n(h_i(a_j+p/n)-h_i(a_j))}
\\ &\le 4\cdot 2^{(4\beta+\eta w/100)n}\,2^{-2sp}.
\end{aligned}
```

Consequently, with independent copies drawn from the same conditional laws, the variables $`Y_j=2^{\ell_j}(X_j-X'_j)`$ lie in $`[-1,1]`$ and satisfy (1) with $`H\le C\,2^{\eta w n/8}`$. This follows by fixing the copy and translating the interval. By (6) we have $`C_s H\le\delta^{-\eta}`$ for large $`n`$. Apply (2) to these conditional expectations and ODS to the differences at frequency of modulus $`\delta^{-1}`$. The resulting bound for the conditional expectation in (5) is $`\delta^{\tau/2^k}`$. Adding the discarded probability at most $`k2^{-\beta n}`$ proves (5).

The same estimate holds with **any fixed larger number of factors** if at least $`k`$ have the specified law and the remaining independent factors are supported in $`[1,L]`$. Freeze the others and incorporate their product in $`C_0`$. This freedom is why the varying length of (3) is harmless.

### 1.5. One polynomial at every resolution

For each fixed profile $`h`$, cover $`[\rho,1]`$ by finitely many frequency intervals $`|t'-t|\lt w/4`$ from (5). The coordinate $`i`$ is the same throughout this cover. Take a profile neighborhood of $`h`$ small enough for every one of these estimates. Then take a finite subcover of $`\mathcal H`$ by such neighborhoods. By shrinking numerical thresholds if necessary, this gives constants

* $`M`$, the number of profile neighborhoods,
* $`K`$, the maximum number of required factors,
* $`\beta_0>0`$, a common class-mass exponent no larger than any of the selected values of $`\beta`$,
* $`\sigma_0>0`$, a common decay exponent.

For each $`n`$ assign points whose profiles belong to this union to the first applicable neighborhood. By Section 1.2 the omitted points have summable masses, since the union contains a fixed neighborhood of $`\mathcal H`$. Also omit classes with mass below $`2^{-\beta_0 n}`$, at cost at most $`M2^{-\beta_0 n}`$. In each remaining class, products of $`K`$ independent samples projected to its chosen coordinate satisfy (5) with exponent $`\sigma_0`$ for **all** $`2^{\rho n}\le|\xi|\le 2^n`$, uniformly in the class and large $`n`$. Extra independent factors from the original compact support are allowed as above.

Choose an integer $`J`$ with $`J\sigma_0>1`$. On independent samples $`x_{ab}`$ of law $`\mu`$ form the following coordinatewise polynomial taking values in $`B`$:

```math
P(x)=\sum_{a=1}^{MJ}\prod_{b=1}^{MK} x_{ab}.
```

For each large $`n`$ condition on any array of remaining class labels. The samples are still independent. In each row some label occurs at least $`K`$ times. Some single such label works for at least $`J`$ rows. In its chosen coordinate the distribution of $`P`$ therefore has Fourier transform of modulus at most $`2^{-J\sigma_0 n}`$ for all $`2^{\rho n}\le|\xi|\le 2^n`$, by independence of the rows. The bound for the extra factors uses only $`C_*=L^{MK}`$.

For a probability measure $`\nu`$ on the line, any interval of radius $`2^{-n}`$ has mass at most

```math
C\,2^{-n}\int_{-2^n}^{2^n}|\widehat\nu(\xi)|\,d\xi.
```

Use a translate and dilate of a constant multiple of $`(\sin(\pi x/2)/(\pi x/2))^2`$, which majorizes the indicator of $`[-1,1]`$ after multiplication by a suitable constant and has Fourier support in $`[-1,1]`$. With the trivial bound at lower frequencies, every ball of radius $`2^{-n}`$ in $`\mathbb R^m`$ now has conditional probability at most $`C'2^{-(1-\rho)n}`$. The bound is uniform over all retained arrays, although the coordinate used to prove it may depend on the array.

Finally restrict the original product measure to the event that all its samples are retained at **every** $`n\ge N`$. This event has positive mass for large $`N`$, by summability and the fixed finite number of samples. At each individual $`n\ge N`$ this restriction is dominated by the restriction at that level alone. Summing the conditional ball bounds with their weights proves the same ball bound for the image of the restricted measure. It is carried by the compact polynomial image of the original support. The mass distribution principle gives $`\dim_H B\ge 1-\rho`$. Letting $`\rho`$ decrease to zero proves the proposition.

## 2. The matrix argument

We use these results of [Edgar and Miller, Theorems 1–2 and the analytic-set extensions](https://people.math.osu.edu/edgar.2/preprints/subring/subringpre.pdf).

* A proper analytic subring of $`\mathbb R`$ has dimension zero in every finite Cartesian power.
* An analytic subring of $`\mathbb C`$ of positive dimension is $`\mathbb R`$ or $`\mathbb C`$.

We also use $`\dim_H(X\times\mathbb R)=\dim_H X+1`$ for nonempty analytic $`X`$. The upper bound follows by covering the product of each ball with a bounded interval by $`O(1/r)`$ balls of comparable radius $`r`$, then taking countable unions. The lower bound follows by taking a product of a Frostman measure with length measure, or by using a single fiber when $`\dim_H X=0`$.

Let $`A`$ be our analytic matrix ring. Again we may replace it by $`A+\mathbb Z I`$, of the same dimension. All linear changes of basis preserve the question.

### 2.1. The two diagonal entries

Suppose first that the matrices have a common invariant real line. Take a basis in which they are upper triangular, and let $`D`$ be the image of $`A`$ under diagonal projection to $`\mathbb R^2`$. This is an analytic coordinatewise ring. Its projections $`S,T`$ are analytic real subrings.

We claim $`\dim_H D\in\{0,1,2\}`$. If at least one projection is proper, the Edgar–Miller theorem and the product bound give $`\dim_H D\le1`$. The proposition supplies the lower bound one if the dimension is positive. If both projections are onto, the set $`\{y:(0,y)\in D\}`$ is an ideal of $`\mathbb R`$. A nonzero ideal gives the entire plane. Otherwise $`D`$ is the graph of a surjective unital ring homomorphism $`\mathbb R\to\mathbb R`$. It is injective and preserves positivity by squares, so fixing the rationals forces it to be the identity.

Let $`U=\{u:uE_{12}\in A\}`$, using the usual matrix units. If $`\dim_H D=0`$, the ring lies in a copy of $`D\times\mathbb R`$ and has dimension at most one. Suppose then that $`\dim_H D>0`$. The real subring generated by $`S\cup T`$ is analytic, since it consists of a countable union of polynomial images. If proper, its square would have dimension zero and could not contain $`D`$. Hence this subring is all of $`\mathbb R`$. Left and right multiplication show that $`U`$ is stable under multiplication by $`S`$ and $`T`$, respectively. Thus $`U=0`$ or $`U=\mathbb R`$.

In the latter case every fiber is a whole line, so $`\dim_H A=1+\dim_H D`$. In the former case all commutators vanish since their diagonals are zero. If some element has unequal diagonal entries, it has two real eigenspaces and all of $`A`$ preserves both. Simultaneous diagonalization identifies $`A`$ with $`D`$ by a linear change of coordinates. If instead every diagonal is scalar, its entries range over all reals by the positive dimension and Edgar–Miller. The upper right entry is then an additive function $`f`$ of the scalar, with analytic graph. It is Lebesgue measurable since inverse images of open sets are analytic. Hence it is linear over $`\mathbb R`$ by the measurable Cauchy equation. As $`I\in A`$ and $`U=0`$, we have $`f(1)=0`$ and $`f=0`$. This finishes the common-line case.

### 2.2. The remaining real algebras

Suppose there is no common invariant real line. The real span $`V`$ of $`A`$ is a unital algebra. We give the short reduction to two possibilities.

* If $`V`$ contains a matrix with distinct real eigenvalues, the two diagonal matrix units in an eigenbasis lie in $`V`$ by linear interpolation. Both off-diagonal positions occur nontrivially, since otherwise a coordinate line is invariant. Multiplying on the left and right by the diagonal units now gives both other units up to nonzero factors. Thus $`V=M_2(\mathbb R)`$.
* A nonscalar Jordan block with a real eigenvalue yields $`E_{12}`$ after a change of basis and subtraction of a scalar matrix. Take $`Y\in V`$ with $`Y_{21}\ne 0`$. Then $`E_{12}Y`$ has distinct real eigenvalues, reducing to the preceding case.
* Otherwise take a nonscalar element, normalize its nonreal eigenvalues by a real affine change and choose a basis to get $`J=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)`$ in $`V`$. For $`Y\in V`$, the commutator $`[J,Y]`$ anticommutes with $`J`$. Such matrices have the form $`\left(\begin{smallmatrix}a&b\\b&-a\end{smallmatrix}\right)`$ and if nonzero have distinct real eigenvalues. Consequently every $`Y`$ commutes with $`J`$, and $`V=\mathbb R I+\mathbb R J`$.

In the last case $`V`$ identifies with $`\mathbb C`$ and Edgar–Miller applies.

### 2.3. Extracting the entries when the span is full

It remains to handle $`V=M_2(\mathbb R)`$. Let $`Z=\{z\in\mathbb R:zI\in A\}`$, an analytic real subring. If $`Z=\mathbb R`$, then $`A`$ is already its real span.

For traceless two-by-two matrices $`H,K`$, direct multiplication gives

```math
HK+KH=\mathop{\mathrm{tr}}(HK)I.
```

In particular for any $`b,c,e\in A`$ each linear functional

```math
L_{b,c,e}(X)=\mathop{\mathrm{tr}}\big([X,b][c,e]\big)
```

takes $`A`$ into $`Z`$. Their common kernel on the entire matrix space consists of scalars. Indeed, vanishing for all triples from $`A`$ implies vanishing for all triples from its span by trilinearity. The commutators $`[c,e]`$ span the traceless space, since they include $`E_{12},E_{21},E_{11}-E_{22}`$. The trace pairing is nondegenerate on this space. Thus $`[X,b]=0`$ for all $`b`$.

Now also allow a right multiplier $`z\in A`$ and use the functionals $`X\mapsto L_{b,c,e}(Xz)`$. Taking $`z=I`$ and any one nonscalar $`z`$ reduces the common kernel to zero. Indeed, if $`X`$ is a nonzero scalar matrix then $`Xz`$ is nonscalar for the latter choice. All these functionals still take $`A`$ into $`Z`$. Select four independent ones. They give a linear isomorphism carrying $`A`$ into $`Z^4`$. If $`Z`$ is proper, this power has dimension zero by Edgar–Miller. This proves the last case and the theorem.
