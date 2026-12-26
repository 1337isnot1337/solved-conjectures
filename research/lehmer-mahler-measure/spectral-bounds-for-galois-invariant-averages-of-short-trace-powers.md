# Spectral bounds for Galois-invariant averaging on all short trace powers

Let $`u`$ be a reciprocal algebraic unit of degree $`2n`$, with positive logarithmic Mahler measure $`H`$. Assume no quotient of distinct conjugates is a root of unity. Put $`t=u+u^{-1}`$, $`F=\mathbb Q(t)`$, and let $`\Omega`$ be its $`n`$ embeddings. The Galois group of a normal closure acts transitively on $`\Omega`$. Take a nonnegative matrix $`P`$ of row sum one which is constant on each group orbit on ordered pairs of embeddings. It also has column sums one. Write $`p_0`$ for its common diagonal entry and $`L=\log(3n)`$. Use the mean square inner product on embedding vectors.

**On the whole span of the short trace powers, $`P`$ acts as $`p_0 I`$ up to a norm tending to zero.** For fixed $`V>0`$, put $`t_j=(\sigma(u^j+u^{-j}))_{\sigma\in\Omega}`$, $`1\le j\le V/H`$. If this range is nonempty, then uniformly over these units and matrices,
```math
 \|(P-p_0 I)|_{\mathrm{span}\{t_j:jH\le V,\ j\ge1\}}\|
 \ll_V n^{-1/4}L^{5/2}.
```
For an individual short trace vector the root mean square error is $`O_V(n^{-1/4}L)`$. On the entire embedding space, $`P-p_0 I`$ has at most $`O(\epsilon^{-2}H^2 L^{26})`$ singular values above $`\epsilon`$. The latter dimension bound can grow with the field. Matrices having rational entries constant on pair orbits define rational linear maps on $`F`$ by Galois descent. The spectral estimates also allow real orbital weights.

## Orbit sizes and short trace correlations

An off-diagonal orbit has $`k`$ entries in each row. Choose a pair of trace values $`t_i,t_l`$ from it and lifts $`x,y`$ satisfying $`x+x^{-1}=t_i`$, $`y+y^{-1}=t_l`$. The field of the two trace values has degree $`nk`$ by counting its embeddings. Adjoining the two lifts increases this by at most four. The lifts are multiplicatively independent. A dependence would give a torsion quotient or product because their positive heights are equal, and the inverse conjugate is in a different trace pair from $`y`$. Pontreau's height-product bound applied to these lifts of height $`H/(2n)`$ gives
```math
 k\gg n/(H^2L^{26}).
```
[Corollary I.1 of Pontreau](https://www.impan.pl/shop/en/publication/transaction/download/product/82160#page=3).

Write $`Q_R`$ for the zero-one orbit matrix divided by its row size $`k_R`$. In $`P-p_0 I=\sum_R b_R Q_R`$ the $`b_R`$ are nonnegative with sum $`1-p_0`$, and only off-diagonal orbits occur. Disjoint supports give squared Frobenius norm $`n\sum_R b_R^2/k_R\ll H^2L^{26}`$. This proves the assertion about large singular values. When the action is doubly transitive there is only one off-diagonal matrix, with entries $`1/(n-1)`$ off its diagonal. Its singular values on the centered subspace all equal $`1/(n-1)`$.

We need a correlation bound that also controls vectors in exceptional singular spaces. Write $`\phi(z)=z/|z|`$. If $`z`$ is an algebraic unit of degree $`D`$, the mean of $`\phi`$ over its conjugates satisfies
```math
 |\mathrm{mean}\ \phi(z)|\ll \sqrt{h(z)+\log(2D)/D}+2h(z).
```
Indeed, reflect the conjugates radially into the closed disk by $`w=z/\max(1,|z|)^2`$. The discriminant and the disk kernel, smoothed at $`1-1/D`$, bound the first moment of the reflected roots by the square-root term. The mean of $`|\phi(z)-w|`$ is at most the mean of $`|\log |z||`$, equal to $`2h(z)`$ for a unit. [Discriminant and the smoothed first moment](two-moments-of-a-positive-mixture-in-every-reciprocal-signature.md#reflected-roots-and-the-trace-upper-bound).

For any nontorsion unit of degree $`D\le4n^2`$ and height $`h(z)\le V/n`$, Voutier's bound gives $`D\gg_V n/L^3`$ for large $`n`$. Bounded degrees are excluded by Northcott. Thus the last displayed mean is $`O_V(L^2/\sqrt n)`$. Denote this error scale by $`B_n=L^2/\sqrt n`$. [Voutier's explicit height bound](https://arxiv.org/abs/1211.3110).

For $`jH,lH\le V`$, replace each trace at a site by the real number $`\phi(x)^j+\phi(x)^{-j}`$ for either lift $`x`$ at that site, and likewise at power $`l`$. The replacement error in each variable has mean absolute value $`O_V(1/n)`$, since $`\sum_{i\in\Omega}j|\log|x_i||=jH\le V`$ and all the original values are bounded by $`2e^V`$. Both marginals of an orbit are uniform. Consequently the replacement changes a mean product, including a Hermitian inner product, by $`O_V(1/n)`$ in every reciprocal signature.

On an off-diagonal orbit, average the product of the two real replacements by summing over the Galois group on chosen lifts $`x,y`$. The four terms are the means of the phases of the conjugates of $`x^{\pm j}y^{\pm l}`$. These are nontorsion units by independence, their degrees are at most $`4n^2`$, and their heights at most $`V/n`$. Thus $`|\langle t_j,Q_R t_l\rangle|\ll_V B_n`$ on every off-diagonal orbit. For the diagonal orbit the same expansion uses the powers $`u^{\pm j\pm l}`$. The nonzero exponents obey the same height and degree bounds. There are exactly two constant terms if $`j=l`$, and none otherwise. This proves $`\langle t_j,t_l\rangle=2\mathbf1_{j=l}+O_V(B_n)`$.

Put $`S=P-p_0 I`$. The matrix $`S^*S`$ is nonnegative and constant on pair orbits, with row sum at most one. Its diagonal equals $`\sum_R b_R^2/k_R\ll_V L^{26}/n`$. Apply the correlation estimate orbit by orbit to $`\langle t_j,S^*S t_j\rangle`$. The result is $`O_V(B_n)`$, proving the individual estimate. The number $`J=\lfloor V/H\rfloor`$ of short powers is $`O_V(L^3)`$ by Voutier applied to $`u`$. The Gram matrix of those powers has diagonal main term $`2I`$ and error of norm $`O_V(JB_n)=o(1)`$ by its row sums. Finally
```math
 \left\|S\sum_j c_j t_j\right\|
 \le \|c\|_2\left(\sum_j\|S t_j\|^2\right)^{1/2}.
```
The lower bound for the Gram matrix gives the asserted norm on their span.

## Integer clearing on the short trace powers

Suppose $`P`$ has rational entries. Let $`a`$ be a positive integer with $`aP(\mathbb Z[t])\subseteq\mathcal O_F`$. If $`a\le c_V n^{1/4}/L`$ with $`c_V>0`$ sufficiently small and $`n`$ large, choose the nearest integer $`m`$ to $`a p_0`$. Then for **every** $`jH\le V`$, $`j\ge1`$,
```math
 aP(t_j)=m t_j .
```
Indeed the difference is an algebraic integer, with embedding root mean square at most $`\tfrac12\sqrt{2+O_V(B_n)}+aO_V(n^{-1/4}L)\lt1`$. Its norm must vanish. If any of these traces has nonzero ordinary trace to the rationals, taking traces gives $`m=a`$. In that case $`P(t_j)=t_j`$; equality in the quadratic Jensen inequality on every row forces $`P=I`$, since the embeddings of $`t_j`$ are distinct by reduction. Thus any nonidentity averaging matrix with such clearing requires every short power sum to vanish exactly.

## The least denominator in all trace degrees

Fix $`V\lt\log(2)/2`$ and $`H\le V`$. If $`P`$ has rational entries and is nonidentity, then **every** positive integer $`a`$ with $`aP(\mathbb Z[t])\subseteq\mathcal O_F`$ satisfies $`a\ge n^{1-o(1)}`$ as $`n\to\infty`$. The exponent is sharp, since the nonidentity normalized scalar trace has clearing integer $`n`$. The hypothesis on the order only concerns its image in the maximal order.

For growing degree at bounded measure, the reduced reciprocal pairs have a block system with $`q`$ blocks of size $`b=n/q`$, and the group contains independent copies of the natural alternating groups on the blocks. In particular $`b=n^{1-o(1)}`$. This is the group-theoretic input to the denominator theorem. In fact the ordered distinct pairs inside the blocks form an orbit of row size $`b-1`$, so the height-product bound above gives $`q\ll H^2L^{26}`$. The block containing a specified embedding corresponds to an intermediate field $`K_0\subseteq F`$ of degree $`q`$. [Independent alternating groups on the reciprocal pairs](independent-alternating-actions-on-all-blocks.md).

Inside each block, $`P`$ has diagonal $`p_0`$ and a common off-diagonal entry $`r`$, independent of the block by transitivity. The rectangular matrix between any two distinct blocks is constant because the alternating groups act independently. Thus $`P-\gamma I`$ has constant rectangles everywhere for $`\gamma=p_0-r`$. Its image consists of vectors constant on each block, and it annihilates all vectors of sum zero in each block. In particular $`P`$ has an **exact** scalar action on a subspace of codimension $`q`$, even if the entries are real. For the descended rational map the image of $`P-\gamma I`$ lies in $`K_0`$.

We first show $`m=a\gamma`$ is an integer, using only integrality of $`aP(t)`$. Within a block the difference of two conjugates of this image is $`a\gamma(t_i-t_l)`$. If $`d'`$ is the positive reduced denominator of $`a\gamma`$, Bézout's identity gives $`t_i-t_l\in d'\mathcal O_{\widetilde F}`$ for every such pair in the normal closure. There are $`n(b-1)`$ ordered pairs. Multiplying all the differences, including integral differences outside the blocks, shows that $`d'^{\,n(b-1)}`$ divides the nonzero integer discriminant of the minimal polynomial $`Q`$ of $`t`$. For the minimal polynomial $`U`$ of $`u`$, the reciprocal factorization $`U(X)=X^n Q(X+X^{-1})`$ gives $`|\mathrm{disc}\ U|=|\mathrm{disc}\ Q|^2\,|N_F(t^2-4)|`$. The norm factor is a nonzero integer. Hadamard's inequality on the degree-$`2n`$ Vandermonde gives $`|\mathrm{disc}\ Q|\le(2n)^n\exp((2n-1)H)`$. Consequently $`d'^{\,b-1}\le 2n\exp(2H)`$, which forces $`d'=1`$ in sufficiently large degree.

If $`a\ge b-1`$ the desired bound already holds. Otherwise $`0\le m\le a`$: a negative integer $`m`$ would require $`ar\ge1`$, costing at least $`b-1`$ in row sum. For each $`x\in\mathbb Z[t]`$, the element $`y=aP(x)-mx`$ is integral and lies in $`K_0`$. Trace preservation now gives
```math
 (a-m)\mathop{\mathrm{Tr}}_{F/\mathbb Q}(x)
   =b\,\mathop{\mathrm{Tr}}_{K_0/\mathbb Q}(y).
```
Let $`g`$ be the positive generator of the ordinary traces of $`\mathbb Z[t]`$. Then $`b/\gcd(b,g)`$ divides $`a-m`$. The short-power-order trace theorem gives $`g=n^{o(1)}`$ uniformly in this height range. If $`m=a`$, positivity gives $`p_0-r=1`$, hence $`P=I`$. Otherwise $`a\ge a-m\ge b/\gcd(b,g)=n^{1-o(1)}`$, proving the result. [Trace content below the fixed height ceiling](the-normalized-trace-of-every-short-power-and-positive-integral-operators.md#the-prime-power-content-of-an-entire-power-order).

There is a consequence for maps to fields of arbitrary degree. Let $`W:F\to K`$ be rational linear, unital and normalized-trace preserving, with nonnegative **rational** entries in embedding coordinates. Give both embedding spaces their uniform probability inner products. The adjoint also descends to a rational map, since its matrix is the transposed matrix times the ratio of embedding counts. If $`aW(\mathbb Z[t])\subseteq\mathcal O_K`$ and $`cW^*(\mathcal O_K)\subseteq\mathcal O_F`$, then either $`W`$ is a field embedding or $`ac\ge n^{1-o(1)}`$. Indeed $`W^*W`$ is a rational orbital stochastic endomorphism and $`ac`$ clears it. If $`W^*W=I`$, quadratic Jensen is an equality in every row on every input. Each row therefore selects a single embedding, and $`W`$ preserves multiplication. This two-direction estimate permits either field and both denominators to vary.

## A measure bound for every Salem input admitting such an average

For any Salem number of degree $`2n`$, any nonidentity $`P`$ as above with rational entries and any positive integer $`a`$ clearing $`P(\mathbb Z[t])`$ into the maximal order,
```math
 a M(u)\gg\frac{\sqrt n}{\log^{29}(3n)}.
```
For general power-reduced reciprocal units with totally real trace field, the corresponding conclusion for $`a=n^{o(1)}`$ is $`\liminf H/\log n\ge1/2`$ as $`n\to\infty`$. Both statements also apply with $`a`$ replaced by the product of the forward and reverse clearing integers of a normalized-trace-preserving rational-entry averaging map that mixes embeddings.

Here we need the block argument up to $`H\le(\log n)/2`$. The primitive-action exclusion gives $`H\gg n^{1/8}/L^C`$ for a fixed exponent in every excluded type, which eventually exceeds this ceiling. The bound $`b-1\gg n/(H^2L^{26})`$ still applies by choosing any orbit of distinct labels inside one block. Thus $`q\ll L^{28}`$. The proof of independent alternating actions goes through: the kernel of the action on blocks has index at most the factorial of the number of blocks, smaller than $`|A_b|`$. A pair of linked alternating factors would give a matched partner in each linked block, and hence a nonempty off-diagonal suborbit of size at most $`q`$, contrary to the height-product bound. The scalar-denominator discriminant estimate is also sufficient, since $`2n\exp(2H)\le 2n^2`$. Consequently $`b\mid(a-m)\mathop{\mathrm{Tr}}_{F/\mathbb Q}(x)`$ for every $`x\in\mathbb Z[t]`$ whenever $`a\lt b-1`$, with $`0\le m<a`$ in the nonidentity case. [Polynomial growth for excluded permutation types](reduction-to-natural-alternating-blocks.md#bounded-rank-and-the-remaining-block). [Linked-factor argument](independent-alternating-actions-on-all-blocks.md#ruling-out-linked-alternating-factors).

For Salem $`u`$, write $`M=M(u)=u`$. In the remaining range $`H\le(\log n)/2`$, take the first positive integer $`j`$ with $`M^j\ge C_0\sqrt{nL}`$. Then $`jH\le 2\log n`$ in sufficiently large degree. The ordinary trace $`s_j=\mathop{\mathrm{Tr}}_{F/\mathbb Q}(u^j+u^{-j})`$ differs from $`M^j-M^{-j}`$ by the sum of the $`2n`$ reflected roots of the minimal polynomial of $`u^j`$. The discriminant first-moment estimate gives this sum absolute value $`O(\sqrt{n(jH+L)})`$. This uses the degree $`2n`$ of every power. Choosing $`C_0`$ larger than the absolute error constant yields
```math
 0\lt s_j\ll M\sqrt{nL}.
```
If $`a\lt b-1`$, the divisibility gives $`b\le(a-m)s_j\le a s_j`$. Use $`b\gg n/L^{28}`$ to obtain the stated bound. If $`a\ge b-1`$ or $`H>(\log n)/2`$, it holds directly. Adjust the absolute constant for bounded degrees.

For a totally real trace field, fix $`0<\delta<1/4`$ and suppose $`H\le(1/2-\delta)\log n`$. The scalar instance of the relative trace estimate supplies some power with
```math
 0<|s_j|\ll_\delta n^{1-\delta/2}L^2.
```
Indeed, write $`E`$ for the largest logarithm of the radius in an inverse pair. For $`E\le1`$ the first even crossing in the trace proof gives $`O(n^{3/4}L)`$ using the bound on the number of expanding places. For $`1\le E\le(1/4-\delta/4)\log n`$ its overshoot gives $`O(n^{1-\delta/2}L^2)`$. At larger $`E`$ the unique largest place gives a nonzero trace of size $`O(n^{1-\delta}L^2)`$, using the first integer crossing of either parity. These are ordinary traces, so the same divisibility yields $`a\gg_\delta n^{\delta/2}/L^{30}`$ unless $`a\ge b-1`$, which is already larger. This proves the lower limit. The operator existence hypothesis remains substantive in each signature. [Nonzero power traces in the three ranges, taking the subfield to be the rationals](the-normalized-trace-of-every-short-power-and-positive-integral-operators.md#height-growth-with-a-nontrivial-correspondence).

## An arithmetic correspondence with a persistent positive spectrum

Every trace field above has a concrete map to another number field whose normalized Gram operator retains large eigenvalues in growing dimensions. Choose any group orbit of unordered pairs of distinct embeddings. Regard it as a simple graph on $`\Omega`$, regular of degree $`k`$, and let $`K`$ be the fixed field of the stabilizer of a chosen pair in the normal closure of $`F`$. The embeddings of $`K`$ correspond to the $`nk/2`$ edges of this graph. The map $`W:F\to K`$ sends an element to the mean of its two values at the chosen pair. It preserves one and normalized traces, has a nonnegative embedding matrix, and twice this map takes algebraic integers to algebraic integers.

Use the uniform probability inner products on the two sets of embeddings. Its adjoint takes the mean over the $`k`$ pairs incident to a source embedding. Writing $`A`$ for the adjacency matrix gives the exact formulas
```math
 W^*W=\tfrac12(I+A/k),\qquad
 \mathrm{Tr}(W^*W)=n/2,\qquad
 \mathrm{Tr}\big((W^*W-I/2)^2\big)=n/(4k).
```
The last equality counts the $`nk`$ directed incidences. Since every eigenvalue is in $`[0,1]`$, at least $`n/3`$ eigenvalues are at least $`1/4`$. The ordered-pair subdegree bound gives $`k\gg n/(H^2 L^{26})`$: the graph contains an entire off-diagonal ordered-pair orbit. Consequently all but $`O(\epsilon^{-2}H^2L^{26})`$ eigenvalues are within $`\epsilon`$ of $`1/2`$. The first theorem also gives $`W^*W=I/2+O_V(n^{-1/4}L^{5/2})`$ on the entire short-power span, where the error measures the norm of the restriction into the full space. For a doubly transitive group, the graph is complete and the centered eigenvalues are all exactly $`(n-2)/(2(n-1))`$.

The two directions have different arithmetic costs. The forward map is cleared by $`2`$ in every degree. The integer $`k`$ clears its adjoint, since a sum of integral pair values is integral. In all trace degrees with $`H\le V\lt\log(2)/2`$, **every** integer $`c`$ clearing $`W^*(\mathcal O_K)`$ into $`\mathcal O_F`$ satisfies $`c\ge n^{1-o(1)}`$. In fact $`2c W^*W`$ then preserves $`\mathcal O_F`$, and the nonidentity rational orbital matrix $`W^*W`$ is covered by the all-degree denominator bound. These examples show explicitly why positive averaging, scalar restriction and bounded forward denominators alone permit a large spectral tail even on short trace powers.

There is a canonical choice with **exact denominators in both directions** at any bounded $`H`$ and all sufficiently large degrees. Use the orbit of the pairs within the minimal blocks. Its graph is the disjoint union of $`q`$ complete graphs of order $`b`$. Thus $`W^*W`$ has eigenvalue one on the $`q`$-dimensional block-constant subspace and eigenvalue $`(b-2)/(2(b-1))`$ with multiplicity $`n-q`$. The least positive integer clearing the forward map on $`\mathbb Z[t]`$ is exactly two. If $`W(t)`$ were integral, then all sums $`t_i+t_j`$ inside each block would be divisible by two in the normal closure. Taking differences of sums with one common label would make all within-block differences divisible by two, excluded by the discriminant bound above. For the reverse map, $`b-1`$ clears it on $`\mathcal O_K`$. Conversely, if $`c`$ clears the reverse map then $`2cW^*W(t)`$ is integral. Its scalar on the within-block zero-sum space is $`c(b-2)/(b-1)`$. The same within-block discriminant argument forces this rational scalar to be an integer, hence $`b-1\mid c`$. The least reverse denominator is exactly $`b-1=n^{1-o(1)}`$.

For Lehmer’s degree-ten polynomial the trace field has degree five and symmetric Galois action. The pair field has degree ten. The forward and reverse clearing integers are exactly two and four, respectively, and the centered Gram eigenvalue is $`3/8`$ with multiplicity four. Computing the pair resolvent and testing the images of the generating trace and the pair sum in the respective maximal orders verifies the two lower bounds directly. [Exact PARI/GP calculation](verify_lehmer_orbital_pair.gp).

The estimates control averaging in the conjugate embeddings and its action on every short-power input. Deducing a uniform Mahler gap still requires an arithmetic construction forcing a nontrivial small-denominator endomorphism or another constraint on the units without one.
