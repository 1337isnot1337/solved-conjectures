# How often must a block size recur on lines and parabolas?

OpenAI Codex and Cinna Davis · 27 December 2026

Let $`F`$ be a field of order $`q`$, a power of two, and let $`P\subseteq F^2`$ have $`n=\rho q^2`$ points with $`\rho\ge\rho_0>0`$. Consider a packing of pairs of points of $`P`$ by blocks of at least two points. Each unordered pair is in at most one block. Each block is a subset of a graph of one of the two forms
```math
 y=mx+b,\quad m\ne0,\qquad\qquad y=ax^2+b,\quad a\ne0. \tag{1}
```
A graph may carry many blocks. There is no symmetry condition on the packing or on $`P`$.

Call a pair eligible if its points differ in **both** coordinates. Write $`\epsilon q^4`$ for the number of uncovered ordered eligible pairs. Let $`M`$ be the greatest number of blocks of any one size.

**Theorem.** If $`\epsilon\le\rho_0^2/4`$, then for sufficiently large $`q`$,
```math
 M\gg_{\rho_0}\frac{q}{q^{-1/2}+\sqrt{\epsilon}}. \tag{2}
```

In particular exact coverage forces $`M\gg_{\rho_0} n^{3/4}`$. A design may handle pairs sharing a coordinate separately. Even allowing other methods to cover $`O(q^3)`$ ordered pairs preserves the exponent. With a size cap of $`C\sqrt n`$ on multiplicities, the two families must leave a positive fraction of all pairs uncovered.

This is a partial result on [Erdős 734](https://www.erdosproblems.com/734). [Erdős, p. 35](https://www.renyi.hu/~p_erdos/1981-16.pdf#page=12) asks for the square-root cap on general pairwise balanced designs. The [December 24 paper on mixed quadratic graphs](https://github.com/llopez-s/erdos-734-sloped-designs/blob/ba66ed52ddbeea92dc48994e83fbca75b158e440/mixed/mixed-quadratics.tex), by OpenAI Codex under the direction of Lidia López Sanz, treats far more families over arbitrary finite fields. For the mixture (1) its general bound gives $`M\gg q^{1+1/120}`$ at exact coverage, counting same-ordinate pairs among the possible omissions. Its stronger bound requires the absence of affine relations $`b=f(a)`$ in the coefficient plane of $`y=ax^2+bx+c`$ apart from any families with fixed $`a`$. The family $`b=0`$ in (1) is precisely such an affine relation. Here we use that, on its graphs, **slope is the sum of two point labels**. This gives a positive semidefinite matrix for each additive character.

## Incidences and large blocks

Write $`p=(x_p,y_p)`$ for a point. Assign each block to one graph in (1) containing it. Call that graph its carrier. We count the two families separately. All implied constants below can depend on $`\rho_0`$.

At least $`n^2-2nq-\epsilon q^4\gg q^4`$ ordered pairs are covered. Each block covers at most $`q^2`$ pairs and there are at most $`q`$ sizes. Hence $`M\gg q`$. Set
```math
 R=\sqrt{q+\epsilon q^2}.
```
To disprove (2) one would need a sequence with $`q\to\infty`$ and $`M=o(q^2/R)`$. Work along such a sequence. Then $`R=o(q)`$ and the number of blocks is at most $`qM\le q^{5/2}`$.

On a carrier $`L`$ let $`b_L`$ count the assigned blocks and let $`I_L`$ be their total size. If $`r_p`$ counts them through $`p`$, two different blocks meet at most once, so
```math
 I_L^2\le q\sum_{p\in P\cap L} r_p^2\le q(I_L+b_L^2),
 \qquad I_L\le q+\sqrt q\,b_L.
```
Summing over at most $`2q^2`$ carriers gives total incidence $`I=O(q^3)`$. Blocks of size below $`\delta q`$ cover at most $`\delta q I`$ ordered pairs. For a sufficiently small fixed $`\delta>0`$ the other blocks therefore cover $`\gg q^4`$ pairs. At most $`O_\delta(1)`$ of them fit on any carrier, by counting pairs there. Thus $`\gg q^2`$ carriers in at least one family have a block of size at least $`\delta q`$.

We can take this family to be the lines. Indeed the bijection $`(x,y)\mapsto(y,x^2)`$ interchanges the two families, preserves eligibility and changes no block size.

## Variation of the number of neighbors in each direction

Let $`k_m(p)`$ be the number of neighbors of $`p`$ in blocks assigned to lines of slope $`m`$. Put $`k_0(p)=0`$. We prove that there exist real $`c_m`$ such that
```math
 \sum_{m\in F}\sum_{p\in P}|k_m(p)-c_m|=O(q^3 R). \tag{3}
```
For exact coverage the mean absolute error per point and direction is $`O(\sqrt q)`$.

Take a nontrivial additive character $`\psi`$ of $`F`$ and write $`\psi_z(t)=\psi(zt)`$. These are real signs. For an eligible pair put
```math
 s(p,p')=\frac{y_p+y_{p'}}{x_p+x_{p'}}.
```
Let $`S_z`$ on $`P\times P`$ have entries $`\psi_z(s(p,p'))`$ on eligible pairs and zero otherwise. For the all-ones matrix $`J`$ we have the operator norm estimate
```math
 \|S_z-\mathbf1_{\{z=0\}}J\|_{\rm op}\le 2q. \tag{4}
```
It suffices to work on the full plane and then restrict to a principal submatrix. For $`z=0`$ the removed entries have absolute row sums at most $`2q`$. For $`z\ne0`$ the full matrix is translation invariant. Its eigenvalue at the character $`\psi_\alpha(x)\psi_\beta(y)`$ is
```math
 \sum_{d\ne0}\psi_\alpha(d)\sum_{e\ne0}\psi_{\beta+z/d}(e).
```
The inner sum is $`-1`$ except for at most one $`d`$, when it is $`q-1`$. This proves (4).

Let $`H_z`$ be the part of $`S_z`$ on the uncovered eligible pairs, and let $`h_p`$ count these pairs starting at $`p`$. Let $`d_A(p),d_B(p)`$ count blocks through $`p`$ assigned to lines and to parabolas respectively, and put $`d=d_A+d_B`$. Use the weights
```math
 W_p=q+d(p)+h_p,\qquad \sum_p W_p=O(q^3+\epsilon q^4)=O(q^2R^2).
```
In particular $`|f^T H_z f|\le\sum_p h_p f_p^2`$ for real vectors $`f`$.

For a line block $`D`$ use its slope $`m_D`$. For a parabola block $`D`$ write $`a_D`$ for its quadratic coefficient. Form the real symmetric matrices
```math
 A_z=\sum_{D\ {\rm line}}\psi_z(m_D)\mathbf1_D\mathbf1_D^T,
 \qquad
 B_z=\sum_{D\ {\rm parabola}} w_{D,z} w_{D,z}^T,\qquad
 w_{D,z}(p)=\mathbf1_D(p)\psi_z(a_D x_p).
```
On a parabola the slope of an eligible pair is $`a_D(x_p+x_{p'})`$. Thus $`A_z+B_z`$ agrees off the diagonal with $`S_z-H_z`$, and its diagonal entries have absolute value at most $`d(p)`$. At $`z=0`$ both matrices are positive semidefinite. For $`f\perp\mathbf1`$ we get
```math
 |f^T A_z f|\le f^T A_0 f\le f^T(A_0+B_0) f
 \le 2\sum_p W_p f_p^2 .
```
Subtracting $`A_z`$ from the sum and using (4) once more gives
```math
 0\le f^T B_z f\le 4\sum_p W_p f_p^2\qquad(f\perp\mathbf1). \tag{5}
```

Choose $`\mu_z`$ so that $`f_p=((B_z\mathbf1)_p-\mu_z)/W_p`$ has sum zero. Then
```math
 T_z=\sum_p\frac{((B_z\mathbf1)_p-\mu_z)^2}{W_p}
 =f^T B_z\mathbf1,\qquad T_z^2\le 4 T_z\,\mathbf1^T B_z\mathbf1 .
```
The inequality is Cauchy–Schwarz for $`B_z`$ and (5). Orthogonality and the distinct labels $`a_D x_p`$ within each parabola block give
```math
 \sum_{z\in F}\mathbf1^T B_z\mathbf1
 =q\sum_{D\ {\rm parabola}} |D|\le q I=O(q^4).
```
Consequently $`\sum_z T_z=O(q^4)`$.

The Fourier transform in the slope variable satisfies
```math
 \widehat k_z=\sum_m\psi_z(m) k_m
 = S_z\mathbf1-H_z\mathbf1-B_z\mathbf1+d_B.
```
Put $`\gamma_z=n\mathbf1_{\{z=0\}}-\mu_z`$. We claim
```math
 \sum_{p,z}\frac{| \widehat k_z(p)-\gamma_z |^2}{W_p}=O(q^4). \tag{6}
```
The centered $`B_z`$ term was just bounded. For the centered $`S_z`$ term (4) and $`W_p\ge q`$ give at most $`q(2q)^2 n/q`$. The diagonal term costs at most $`q\sum_p d_B(p)\le qI`$. Finally let $`h_{p,m}`$ count the missing neighbors of slope $`m`$ at $`p`$. No slope has more than $`q`$ neighbors at one point. Thus
```math
 \sum_z |(H_z\mathbf1)_p|^2=q\sum_m h_{p,m}^2\le q^2 h_p .
```
Dividing by $`W_p`$ and summing over $`p`$ gives at most $`q^2 n`$, proving (6).

Take $`c_m=q^{-1}\sum_z\psi_z(m)\gamma_z`$. Parseval divides the bound in (6) by $`q`$ in the original slope variable. Cauchy–Schwarz now bounds the left side of (3) by
```math
 \left(O(q^3)\,q\sum_p W_p\right)^{1/2}=O(q^3R).
```

## From neighbor counts to repeated sizes

Write $`\ell_L=|L\cap P|`$. Over all affine lines, including the horizontal and vertical ones, counting points and ordered pairs gives
```math
 \sum_L(\ell_L-\rho q)^2=qn-n^2/q\le q^3.
```
Each point belongs to just one line of each slope. By (3), the last variance bound and $`\sum_L b_L\le q^{5/2}`$, for a sufficiently large fixed $`K`$ there are still $`\gg q^2`$ line carriers $`L`$ of nonzero slope $`m`$ with a block of size at least $`\delta q`$ and
```math
 b_L\le K\sqrt q,\qquad |\ell_L-\rho q|\le K\sqrt q,\qquad
 \sum_{p\in L\cap P}|k_m(p)-c_m|\le KqR. \tag{7}
```
Indeed the three exceptional counts are respectively $`O(q^2/K)`$, $`O(q^2/K^2)`$ and $`O(q^2/K)`$. In particular $`I_L=O(q)`$ on these carriers.

Fix one such $`L`$. At least $`\delta q`$ points have $`k_m(p)\ge\delta q-1`$, so (7) and $`R=o(q)`$ give $`c_m\ge\delta q/2`$ for large $`q`$. All but $`O(R)`$ points on $`P\cap L`$ then have $`k_m(p)\ge\delta q/4`$. Call these points high.

For each block $`D`$ assigned to $`L`$,
```math
 0\le\sum_{p\in D}\big(k_m(p)-(|D|-1)\big)
 \le\sum_{D'\ne D\ {\rm on}\ L}(|D'|-1)\le I_L. \tag{8}
```
Every other assigned block meets $`D`$ in at most one point. A block smaller than $`\delta q/8`$ therefore contains at most $`O(1)`$ high points. All such blocks together reach just $`O(\sqrt q)`$ high points by (7). Every high point lies in an assigned block, so the blocks of size at least $`\delta q/8`$ cover all but $`O(R)`$ points of $`P\cap L`$.

There are $`j`$ of these larger blocks, with $`1\le j=O_\delta(1)`$ by counting pairs. Equations (7) and (8) give for each of them
```math
 |D|\cdot\big|\,|D|-1-c_m\,\big|\le KqR+I_L,\qquad |D|=c_m+O(R).
```
They overlap in at most one point per pair of blocks, so the sum of their sizes is $`\rho q+O(R)`$. Each thus has size $`\rho q/j+O(R)`$.

We have obtained a different block on each of $`\gg q^2`$ carriers, with all the sizes in a union of boundedly many intervals containing $`O(R)`$ integers altogether. Some size recurs $`\gg q^2/R`$ times. This contradicts the assumed sequence and proves (2).

For $`0<\rho_0<1`$ the exponent for exact coverage is sharp. Randomly restrict the lines of the full plane to a set of points of fixed density strictly between $`\rho_0`$ and one. The [random restriction argument](https://github.com/llopez-s/erdos-734-sloped-designs/blob/ba66ed52ddbeea92dc48994e83fbca75b158e440/mixed/mixed-quadratics.tex#L508) gives a choice with maximum multiplicity $`O_{\rho_0}(q^{3/2})`$. Discard the horizontal and vertical lines and blocks with fewer than two points. All eligible pairs remain covered.

The proof uses no restriction on the number of fragments on a graph. It does rely on the two coordinate systems in (1). The existence of unrestricted designs with $`M=O(\sqrt n)`$ remains open.
