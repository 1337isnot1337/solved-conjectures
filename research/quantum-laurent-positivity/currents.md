# A multiplicity inequality for crossings with one input of type zero

This note concerns [quantum Laurent positivity](https://github.com/1337isnot1337/solved-conjectures/issues/3042). The setting is the local crossing of the [divisors of six argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/six.md). We use the same two-alphabet formula, including the cohomological description in [Mıhcı, Section 5](https://github.com/firatmihci/quantum-positivity-skew-symmetrizable/blob/3247dc3c6a3d7c11e96824ac4cf9e92187aebdbc/main.tex). The application is conditional on this input.

Let $`a=2A,b=3B`$ be positive and coprime. Take the alphabets $`[2]_v,[3]_v`$ with respective multiplicities $`a,b`$, in either order, and any positive integer arrow multiplicity $`k`$. The parameter of the two-alphabet formula can be any $`v^p`$ with $`p`$ a positive integer. Write $`W`$ for its output alphabet. Type zero means the input without sign twist in the cohomological description.

**Proposition.** If at least one input has type zero, then
```math
 (v^2-1+v^{-2})W\in\mathbb N[v^{\pm1}].
```
Consequently the output may be split into shifted copies of $`[2]_v`$ and $`[3]_v`$ by the matching argument of the preceding note. This works in each cohomological degree separately. Monomial shifts of either input merely shift the result.

## The inequality

Let $`n=dL`$ with $`d\ge2`$ and $`L\ge1`$. Use complex representations. Let $`H`$ be a graded quotient of a polynomial ring on $`x_1,\ldots,x_n`$ of degree one and finitely many other variables of positive degrees. The group $`S_n`$ permutes the $`x_i`$ and fixes the other variables. A finite group $`K`$ acts on the other variables preserving the grading and fixes the $`x_i`$. The quotient is by a homogeneous ideal stable under both groups. Write
```math
 \lambda=(L^d),\qquad \lambda^+=(L+1,L^{d-2},L-1),
```
omitting a zero part. If $`T`$ is any irreducible representation of $`K`$, the following inequality holds for each degree $`r`$, with $`H_{-1}=0`$.
```math
 [H_r:S^\lambda\otimes T]\le
 [H_{r-1}:S^{\lambda^+}\otimes T].                       \tag{1}
```
Here $`S^\lambda`$ denotes the Specht module.

Set $`U=\mathbb C^d`$ with its standard action and
```math
 M=(H\otimes U^{\otimes n})^{S_n},\qquad
 \mathfrak g=\mathfrak{sl}(U).
```
For $`X\in\mathfrak g`$ and $`m\ge0`$ define
```math
 X[m]=\sum_{i=1}^n x_i^m X_{(i)},
```
where $`X_{(i)}`$ acts in tensor slot $`i`$. These operators commute with $`K`$ and preserve the invariant space. They satisfy
```math
 [X[m],Y[l]]=[X,Y][m+l].
```
Since $`[\mathfrak g,\mathfrak g]=\mathfrak g`$, the operators of degrees zero and one generate all of them by linear combinations and commutators.

We claim that
```math
 M=\mathfrak g[0]M+\mathfrak g[1]M.                         \tag{2}
```
It suffices to work before taking the polynomial quotient, since invariants of a finite group in characteristic zero preserve surjections. In the indicated vector space quotient of $`M`$, all positive and zero degree operators have zero image. Indeed the image of a word of positive length in the generators lies in the image of its leftmost operator.

Only weight zero for the constant diagonal traceless matrices needs to be considered. For that weight each basis vector of $`U`$ occurs $`L`$ times in a basis tensor. Choose one such tensor, listing the basis vectors in consecutive blocks of length $`L`$. The coefficient of this tensor identifies the weight space with polynomials symmetric separately in each of the $`d`$ blocks of variables, with the other variables as coefficients. This follows by extending the chosen coefficient over the orbit of the tensor. For each $`m\ge1`$, applying a diagonal operator with entries $`1,-1`$ in two chosen positions and zero elsewhere gives multiplication by the difference of the two block power sums of degree $`m`$. Thus all multiples within this weight space of these differences vanish in the quotient.

Over $`\mathbb C`$ the power sums generate each block's ring of symmetric polynomials. Modulo the indicated differences every block sum can be replaced by $`1/d`$ times the sum over all $`n`$ variables. Hence only multiples of the constant coefficient by polynomials invariant under the entire $`S_n`$ remain. That constant corresponds to the sum of the distinct tensors of the chosen weight. It is already in $`\mathfrak g[0]M`$. For instance, apply the matrix unit $`E_{12}[0]`$ to the sum of distinct tensors with counts $`L-1,L+1,L,\ldots,L`$. Each desired tensor occurs $`L`$ times. Multiplication by a symmetric polynomial commutes with this operator. This proves (2).

Projection to the trivial $`\mathfrak g[0]`$ summand in degree $`r`$ consequently gives a $`K`$-equivariant surjection
```math
 (\mathfrak g\otimes M_{r-1})^{\mathfrak g}\longrightarrow M_r^{\mathfrak g},
 \qquad X\otimes u\longmapsto X[1]u
```
where the displayed rule on tensors is restricted to invariant sums. Indeed the map is equivariant for the constant Lie algebra, the degree-zero action has zero projection, and finite-dimensional modules are semisimple. By Schur–Weyl duality the trivial representation in tensor degree $`n`$ corresponds to $`\lambda`$, and the self-dual adjoint representation to $`\lambda^+`$. Taking the multiplicity of $`T`$ proves (1).

## The cohomology and the Schur values

Use the complete bipartite quiver with $`a,b`$ vertices on its sides and $`k`$ arrows per pair, with dimension one at each vertex and slope equal to the source proportion. Coprimality makes the semistable quotient smooth and projective, of complex dimension $`D=kab-a-b+1`$. Use $`H_r=H^{2r}`$ with complex coefficients. Its cohomology ring is a quotient of the polynomial ring in all vertex variables with their permutation actions. See [Franzen, Proposition 3.2](https://arxiv.org/pdf/1307.3066#page=11) and the presentation in the [three-sink argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/three-sinks.md). One can subtract the mean of all the variables to normalize their common translation.

Take the side of type zero as the $`n`$ variables in (1), with $`d`$ its alphabet size. Use the opposite symmetric group as $`K`$, absorbing its possible sign twist into the choice of $`T`$. Multiplication by a permutation-invariant ample class injects $`H_{r-1}`$ into $`H_r`$ for $`r\le D/2`$ by hard Lefschetz. Such a class exists by summing the translates of an ample class. Poincaré duality and self-duality of the symmetric group representations then give, in every degree,
```math
 [H_r:S^\lambda\otimes T]\le [H_r:S^{\lambda^+}\otimes T].       \tag{3}
```
For the upper half use the inequality at $`D-r`$. These assertions also hold with the orientation reversed since dualizing the representation interchanges the roles of the two sides and complements the stability inequalities.

Write $`R=v^2-1+v^{-2}`$. The moduli formula assigns to every twisted pair of partitions $`\xi,\eta`$ in $`H_r`$ the product
```math
 v^{p(2r-D)}s_\xi([2]_v)s_\eta([3]_v).
```
Ignore vanishing Schur functions. On $`[2]_v`$ the value for two parts differing by $`u`$ is $`[u+1]_v`$. On $`[3]_v`$ the value for three parts with consecutive differences $`u,w`$, padding by zeros, is
```math
 \frac{[u+1]_v[w+1]_v[u+w+2]_v}{[2]_v}
```
by the Weyl character formula. A factor of even length is divisible by $`[2]_v`$ with positive quotient. If one of $`u,w`$ is odd, cancel on the corresponding factor. If both are even, cancel on the last factor. Unless both differences vanish, there is still a string of length at least two. Since
```math
 R[2]_v=v^3+v^{-3},\qquad R[3]_v=v^4+1+v^{-4},
```
and every length at least two splits into lengths two and three, the only possible negative term is the central deficit when **both** partitions are rectangles.

Apply (3) with $`T`$ chosen so that the other twisted partition is its rectangle. For each pair of rectangles there is a separate pair in that very degree with the type-zero side replaced by $`\lambda^+`$. Its Schur value is $`[3]_v`$ for $`d=2`$ and $`[5]_v+[3]_v`$ for $`d=3`$. In either case multiplication by $`R`$ supplies the missing central coefficient. This proves the proposition.

For two inputs of type one the proof of (2) no longer works. The coefficients for a fixed tensor are then alternating within each block. Even in the unrestricted polynomial ring a product of block Vandermonde determinants gives a lowest-degree trivial Lie algebra summand that has no adjoint predecessor. The proposition makes no assertion about that case or about intersection cohomology at noncoprime multiplicities.
