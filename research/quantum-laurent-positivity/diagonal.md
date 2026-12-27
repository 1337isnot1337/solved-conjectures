# Using the diagonal class to cover the two sign twists

We continue the [three-sink calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/three-sinks.md) for [quantum Laurent positivity](https://github.com/1337isnot1337/solved-conjectures/issues/3042). It treated all coprime multiplicities $`2A,3`$ at parameter $`v^2`$ and only the case $`2,3`$ at parameter $`v^3`$. Here both parameters work for all $`2A,3`$ with $`3\nmid A`$. Unlike the inequality for [type zero](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/currents.md), this includes the case of two sign twists. We also obtain a result for multiplicities $`2,3B`$.

## Local result

Take the alphabets $`[2]_v,[3]_v`$ with respective multiplicities $`2A,3B`$, in either order, with arbitrary types and any positive arrow multiplicity $`k`$. Assume these two multiplicities are coprime. Use the output alphabet $`W`$ in the two-alphabet formula of [Mıhcı, Section 5](https://github.com/firatmihci/quantum-positivity-skew-symmetrizable/blob/3247dc3c6a3d7c11e96824ac4cf9e92187aebdbc/main.tex) at parameter $`v^p`$. We assume its cohomological description.

**Proposition.** In each of the following cases $`RW`$ has nonnegative Laurent coefficients, where $`R=v^2-1+v^{-2}`$.

* $`B=1`$ and $`p=2`$ or $`3`$.
* $`A=1`$ and $`p=2`$.

As in the [divisors of six argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/six.md), this permits splitting the output into shifted copies of $`[2]_v`$ and $`[3]_v`$.

## The diagonal in a monomial quotient

Use the smooth projective thin quiver moduli space $`X`$ for $`N`$ sources and $`m`$ sinks, with $`\gcd(N,m)=1`$, $`N,m\ge2`$, and $`k`$ arrows per pair. The slope is the proportion of sources. We use complex cohomology, graded by half the cohomological degree. Write $`D=kNm-N-m+1`$ for the dimension. The same argument applies with the two sides interchanged, by duality. The ring $`H`$ is presented using vertex classes $`x_i,y_j`$ as in the [three-sink calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/three-sinks.md), now normalizing one sink variable to zero. In the quotient $`U`$ by all differences of sink classes every sink variable vanishes. Thus
```math
 U=\mathbb C[x_1,\ldots,x_N]\Big/
 \left( \prod_{i\in I} x_i^{k(m-t)}:
       0\le t\lt m,\quad m|I|>Nt\right).                   \tag{1}
```
The $`S_N`$ action on $`U`$ permutes the monomials and $`S_m`$ acts trivially. Both actions are well-defined independently of which sink was used for normalization, because the change of normalization adds the same class to every variable. See [Franzen, Proposition 3.2](https://arxiv.org/pdf/1307.3066#page=11) for the presentation before setting the differences to zero.

Call an exponent vector $`e`$ of a surviving monomial saturated if
```math
 \#\{i:e_i\ge jk\}=\left\lfloor\frac{N(m-j)}{m}\right\rfloor
 \qquad (1\le j\lt m).                                     \tag{2}
```
Each equality has $`\le`$ in place of $`=`$ for arbitrary surviving monomials by (1).

**Lemma.** In $`U\otimes U`$, the image of the diagonal class of $`X`$ is supported on tensors of saturated monomials.

To calculate the diagonal take two copies of the universal representation, marked by unprimed and primed variables. Normalize the universal line bundles by trivializing one sink line. They exist by descent after dividing all vertex characters by that sink character, which removes the common scalar. Over $`X\times X`$ there is a bundle map from the sum of the vertex Hom bundles to the sum of the arrow Hom bundles. Its value on vertex maps $`f`$ at an arrow $`a:i\to j`$ is
```math
 f_j a-a'f_i .
```
The kernel consists of morphisms between the two representations. Stability at the same slope makes this kernel zero off the diagonal and one-dimensional on it.

For precision, projectivize the source bundle of rank $`N+m`$ using lines. The induced section of the target tensored by $`\mathcal O(1)`$ has zero scheme the diagonal with its identity line. Indeed on its vanishing locus all vertex maps are invertible in any local representative of that line, since this holds at every geometric point. They identify the two families up to a common line twist, so the two classifying maps agree as morphisms. Over the diagonal the kernel is the scalar line. Equivalently one can normalize the component at the chosen sink to the identity and then all vertex maps are isomorphisms of normalized families. The zero scheme has the expected codimension $`kNm`$, so its class is the top Chern class. Pushing down by the projective bundle formula gives the degree $`D`$ Chern class of target minus source. Hence the diagonal class is the coefficient of $`z^{-1}`$ in the expansion at infinity of
```math
 \frac{\prod_{i,j}(z+y'_j-x_i)^k}
 {\prod_i(z+x'_i-x_i)\prod_j(z+y'_j-y_j)}.                  \tag{3}
```
Here the numerator degree exceeds the denominator degree by $`D-1`$.

In $`U\otimes U`$, (3) becomes
```math
 z^{-m}\prod_{i=1}^N
 \sum_{t=0}^{km-1}(z-x_i)^{km-1-t}(-x'_i)^t ,
```
using $`(x'_i)^{km}=0`$. An individual term contributing to the coefficient has $`z`$-degrees $`l_i`$ in the factors with $`\sum l_i=m-1`$, and exponents
```math
 e_i+e'_i=km-1-l_i.
```
It follows that
```math
 \lfloor e_i/k\rfloor+\lfloor e'_i/k\rfloor\ge m-1-l_i.
```
Indeed the sum of the two remainders is at most $`2k-2`$, or one may first check $`l_i=0`$ and decrease the total by one at a time. The sum over $`i`$ is at least $`(N-1)(m-1)`$. On the other hand (1) gives
```math
 \sum_i\lfloor e_i/k\rfloor\le
 \sum_{j=1}^{m-1}\left\lfloor\frac{N(m-j)}m\right\rfloor
 =\frac{(N-1)(m-1)}2 ,
```
and similarly for $`e'`$. The equality on the right follows by pairing $`j`$ with $`m-j`$ and using coprimality. Equality is forced in every upper bound for both monomials, proving the lemma.

## Applying the lemma

Write $`N=dL`$ where $`\{d,m\}=\{2,3\}`$. Use $`[d]_v`$ on the side with $`N`$ vertices and $`[m]_v`$ on the side with $`m`$ vertices. Place the latter on the sink side. Each side of type one twists its permutation action by the sign. Let $`J`$ be the kernel of $`H\to U`$.

We recall the cohomological rule. A twisted pair of partitions $`\lambda,\mu`$ occurring in $`H_r`$ contributes
```math
 v^{p(2r-D)}s_\lambda([d]_v)s_\mu([m]_v)
```
to $`W`$. Nonzero Schur values on either alphabet contain a string of length at least two unless the corresponding partition is a rectangle of full height, in which case the value is one. Here containing a string means having a positive Laurent quotient by some such string. This follows from the formulas in the [type-zero argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/currents.md). Since $`R`$ times every string of length at least two is nonnegative, the only deficit is one at the central exponent $`p(2r-D)`$ of a pair of rectangles.

The sink rectangle is $`(1^m)`$. If it occurs in the twist of $`J_r`$, multiplication by sink differences gives the bound
```math
 [J_r:S^{(L^d)}\otimes S^{(1^m)}]
 \le [H_{r-1}: S^{(L^d)}\otimes S^{(2,1^{m-2})}].             \tag{4}
```
Here and in the rest of the proof multiplicities include the twists. Indeed $`J_r`$ is the image of the standard representation of $`S_m`$ tensored with $`H_{r-1}`$, and the tensor product of the standard representation and the sign is the indicated neighbor. The Schur value of the neighbor is $`[5]_v+[3]_v`$ if $`m=3`$ and $`[3]_v`$ if $`m=2`$. After multiplication by $`R`$, the first has coefficient one at $`v^{\pm4}`$ and $`v^{\pm6}`$, the second at $`v^{\pm4}`$. Thus (4) covers the deficit in $`J_r`$ in exactly the cases required. In the second case the same neighbor may also occur in $`U`$ when the sink is untwisted, a point addressed below.

For the quotient $`U`$ decompose by monomial orbits. If the sink is untwisted the value there is $`s_{(m)}([m]_v)`$, so there is no deficit. Suppose from now on that the sink is twisted. Hence its value on $`U`$ is one. For a monomial with $`n_j`$ occurrences of exponent $`j`$, including zero, the source permutation module is induced from the trivial representation of $`\prod_j S_{n_j}`$. By the Frobenius characteristic rule its value on $`[d]_v`$ is a product of complete symmetric functions if untwisted, and elementary symmetric functions if twisted. In the untwisted case some factor has positive degree and corresponds to a one-row shape, giving a string of length at least two. In the twisted case the product vanishes if any $`n_j>d`$. If $`0\lt n_j\lt d`$ for some $`j`$, its factor is $`[d]_v`$ for $`d=2,3`$. The remaining case has every nonzero $`n_j=d`$. It contributes one for that orbit, with a single deficit after multiplication by $`R`$.

Let $`B_r`$ be the direct sum of these remaining orbit modules in $`U_r`$, using the underlying permutations before the twists. None of their monomials is saturated. Indeed all counts on the left in (2) are multiples of $`d`$. The right sides for $`j=1,m-1`$ sum to $`N-1`$, which is not divisible by $`d`$. This also applies for $`m=2`$ by taking the same count twice. The lemma therefore gives zero on projecting the diagonal to $`B_r\otimes U_{D-r}`$.

The diagonal is the inverse tensor of the Poincaré pairing. Consequently the dual of the projection $`H_r\to B_r`$, followed by the Poincaré identification with $`H_{D-r}`$, embeds $`B_r^*`$ into $`J_{D-r}`$. The pairing is equivariant, and all the symmetric group representations and twists used here are self-dual. Applying (4) at $`D-r`$ and duality again bounds the remaining deficits in $`B_r`$ by
```math
 [H_{r+1}: S^{(L^d)}\otimes S^{(2,1^{m-2})}].
```
Use zero for cohomology outside $`[0,D]`$. The coefficient of $`v^{-2p}`$ of each of these neighboring terms after multiplication by $`R`$ covers the desired exponent.

At the fixed exponent $`p(2r-D)`$ the two uses of neighbors come from different degrees $`r-1`$ and $`r+1`$. The orbit calculation uses terms of degree $`r`$. Every contribution at this exponent from an adjacent degree is nonnegative, since a pair of rectangles can have a negative term only at its own central exponent. In particular, even if a neighbor came from the quotient in (4), its use at the shifted exponent does not affect the check at its center. This proves the proposition.
