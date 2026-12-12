# A commutative compact Hecke algebra for the zero-coset character

At odd-prime level $`p^a`$, the compact Hecke algebra for the quadratic zero-coset character is commutative and has exactly $`2a`$ types. The actual cyclic coefficient module is multiplicity-free, and its compact Gram has at most $`2a`$ possible positive values, independent of continuous parameters of the noncompact source.

For an integral complement in the [rank-eight comparison](mixed-depth-rallis-gap.md#2-a-rank-eight-comparison-on-any-unitary-representation), these are the finite arithmetic weights to estimate. The [general compact-frame continuation](general-odd-compact-frame-gap.md) bounds their positive ratios below by $`p^{-10a}`$. All automorphic multiplicities, the original determinant factor and the separate curve-source obligation remain.

## 1. Character and finite compact algebra

Let $`p`$ be odd, $`a\ge1`$, $`K=\mathrm{SL}_2(\mathbb Z_p)`$, and $`I=K_0(p^a)`$. Let $`\eta`$ be either the trivial character or

```math
\eta\begin{pmatrix}\alpha&\beta\\\gamma&\delta\end{pmatrix}
 =\left(\frac{\alpha}{p}\right).
```

These are the possible [zero-coset line characters](cyclic-theta-coefficient-source.md#1-the-compact-cyclic-coefficient-module) for an integral odd-prime quadratic module. Using $`\alpha`$ instead of $`\delta`$ is immaterial: they are inverse modulo $`p`$, and the character is quadratic. Both characters are trivial on $`K(p^a)`$.

Normalize $`\mathrm{vol}(K)=1`$. Let $`\mathscr H(K,I,\eta)`$ consist of functions satisfying

```math
f(i_1gi_2)=\eta(i_1)\eta(i_2)f(g),
\qquad i_1,i_2\in I.
\tag{QH1}
```

Convolution uses probability Haar on $`K`$. This is a finite-dimensional algebra of functions on $`K/K(p^a)`$. The character is real, so conjugating it changes no formula. The [matching scalar source](scalar-hecke-rallis-form.md#1-evaluation-its-adjoint-and-the-actual-image) nevertheless uses its conjugate.

We prove

```math
\begin{aligned}
 &\mathscr H(K,I,\eta)\text{ is commutative},\qquad
       \dim\mathscr H(K,I,\eta)=2a,
 \\ &\mathrm{Ind}_I^K\eta
       \text{ is a sum of exactly }2a
       \text{ inequivalent irreducibles, each once}.
\end{aligned}\tag{QH2}
```

This counts compact types in that induced representation, not automorphic constituents or their multiplicities.

## 2. All double cosets and their square-class parameter

Right cosets $`K/I`$ are projective first columns modulo $`p^a`$. Use the [MD charts](mixed-depth-rallis-gap.md#3-an-exact-compact-gram-estimate-for-an-integral-complement):

```math
n(s)w,\quad s\bmod p^a;\qquad
\bar n(z),\quad z\in p\mathbb Z_p/p^a\mathbb Z_p.
```

Here $`w=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)`$, and $`n,\bar n`$ are the upper and lower unipotents. All cosets in the first chart belong to $`IwI`$, since $`n(s)\in I`$. The point $`z=0`$ gives $`I`$. For nonzero $`z`$ in the second chart put $`t=v_p(z)`$, so $`1\le t<a`$.

An element $`i=\left(\begin{smallmatrix}\alpha&\beta\\\gamma&\delta\end{smallmatrix}\right)\in I`$ sends the projective column $`(1,z)`$ to

```math
z'=\frac{\delta z}{\alpha+\beta z}
   =\frac{\alpha^{-2}z}{1+(\beta/\alpha)z}
   \pmod{p^a}.
\tag{QH3}
```

We used $`\gamma=0`$ and $`\alpha\delta=1`$ modulo $`p^a`$. The denominator belongs to $`1+p\mathbb Z_p`$, so is a square. Thus $`t`$ and the square class of $`z/p^t`$ in $`\mathbb F_p^\times`$ are invariant. Conversely, two such units with the same square class modulo $`p`$ have square ratio in $`\mathbb Z_p^\times`$. A diagonal unit in $`I`$ carries one projective point to the other after choosing compatible lifts.

If $`\varepsilon`$ is a nonsquare unit, the complete pairwise distinct double-coset representatives are

```math
1,\quad w,\quad
\bar n(p^t),\quad\bar n(\varepsilon p^t),
\qquad1\le t\lt a.
\tag{QH4}
```

There are exactly $`2a`$. The two interior orbits at $`t`$ each contain $`(p-1)p^{a-t-1}/2`$ right cosets; the $`w`$-orbit contains $`p^a`$ and the identity orbit one. Their sum is $`p^a+p^{a-1}=[K:I]`$.

Every double coset supports a nonzero function satisfying QH1. The compatibility required is
$`\eta(i)=\eta(g^{-1}ig)`$ on $`I\cap gIg^{-1}`$.
For $`g=\bar n(z)`$ with $`p\mid z`$, conjugation is the identity modulo $`p`$. For $`g=w`$, the intersection is diagonal modulo $`p`$ and conjugation interchanges inverse diagonal units, on which a quadratic character agrees. The identity coset is automatic. Each of the $`2a`$ cells therefore contributes exactly one independent function.

## 3. An anti-involution fixes the entire algebra

Put $`J=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)`$ and define

```math
\theta(g)=Jg^{\mathsf t}J
 =\begin{pmatrix}\delta&\beta\\\gamma&\alpha\end{pmatrix},
\qquad
g=\begin{pmatrix}\alpha&\beta\\\gamma&\delta\end{pmatrix}.
\tag{QH5}
```

This is an anti-involution of $`K`$. It preserves $`I`$ and $`\eta`$, since the diagonal entries are inverse modulo $`p`$. It fixes each representative in QH4 exactly, including $`w`$ and every lower unipotent.

If $`g=i_1ri_2`$ with $`r`$ one of those representatives, QH1 gives

```math
f(\theta(g))
 =\eta(\theta(i_2))\eta(\theta(i_1))f(r)
 =\eta(i_1)\eta(i_2)f(r)=f(g).
```

The compatibility already checked makes this independent of the expression. Pullback by $`\theta`$ is thus identity on the algebra. It preserves probability Haar, and changing variables in convolution gives

```math
(f*h)\circ\theta=(h\circ\theta)*(f\circ\theta).
```

All three pullbacks are identity, proving commutativity.

The endomorphism algebra of the finite induced representation $`\mathrm{Ind}_I^K\eta`$ is this Hecke algebra, with a possible opposite-algebra convention that changes neither commutativity nor dimension. Decomposing the finite unitary representation gives a direct sum of matrix algebras whose sizes are its irreducible multiplicities. Commutativity makes every size one; dimension $`2a`$ gives exactly $`2a`$ distinct types. This proves QH2 without a newform dimension argument or a claim about the full noncompact unitary dual.

## 4. The actual cyclic coefficient module and compact Gram

Let $`\mathscr D`$ be any nondegenerate integral odd-prime quadratic module of level $`p^a`$, with unitary finite Weil action $`\rho`$, unit zero vector $`e`$, and zero-line character $`\eta`$. Set $`C=\mathrm{span}\rho(K)e`$.

The map from $`\mathrm{Ind}_I^K\eta`$ sending its distinguished $`I`$-character vector to $`e`$ is a surjective intertwiner onto $`C`$, by the induction relation and cyclicity. Therefore $`C`$ is multiplicity-free and contains at most $`2a`$ of the types in QH2. It need not be the entire induced representation.

Write the orthogonal decomposition of the actual zero vector as

```math
\begin{aligned}
 e&=\sum_\tau e_\tau,\qquad C=\bigoplus_\tau E_\tau,
 \\ d_\tau&=\dim E_\tau,\qquad
 w_\tau=\|e_\tau\|^2>0,\qquad\sum_\tau w_\tau=1.
\end{aligned}\tag{QH6}
```

Every present weight is positive by cyclicity. For any unitary $`K`$-representation $`R`$, the compact Gram

```math
\mathcal G_{\mathscr D}(R)
 =\int_K\langle\rho(k)e,e\rangle R(k)\,dk
```

is zero off matching contragredient types. On each matching copy it is rank one, with only nonzero eigenvalue $`w_\tau/d_\tau`$. This is the [CY5 first-slot-linear Schur calculation](cyclic-discriminant-frame-gap.md#3-compact-averaging-and-its-nonzero-eigenvalues). Arbitrary multiplicity adds an identity tensor factor. All its possible positive values therefore belong to

```math
\left\{\frac{w_\tau}{d_\tau}:E_\tau\subseteq C\right\},
\qquad\text{a set of at most }2a\text{ values}.
\tag{QH7}
```

They depend only on the finite quadratic module and zero vector, not on continuous parameters of a noncompact unitary source. The source decides which matching types occur, retaining every multiplicity and exact zero. The minimum of this finite set has not been bounded here.

There is no contradiction with the Gram being rank one on a whole $`K`$-type rather than scalar: Frobenius reciprocity and QH2 give each type in $`\mathrm{Ind}_I^K\eta`$ a one-dimensional $`I`$-character line. On that line the compact Hecke algebra acts by its scalar character; on its orthogonal directions the compact coefficient convolution vanishes.

## 5. Relevance to an integral anchored complement

Suppose the normalized MD comparison gives

```math
\frac56\mathcal G_{\mathscr D}
 \le\mathcal A_Q(R)\le\frac76\mathcal G_{\mathscr D}
```

for an integral complementary lattice with finite module $`\mathscr D`$, or its dual via MD12. The kernels agree, and every nonzero scalar eigenvalue is at least

```math
\frac56\min_{E_\tau\subseteq C}\frac{w_\tau}{d_\tau}.
\tag{QH8}
```

The comparison holds on every unitary source. The original cyclic Rallis factor inherits the bound by SG scaling and the [SH inverse congruence](scalar-hecke-rallis-form.md#3-congruence-and-the-direction-of-the-gap-comparison). In this anchored setting, continuous noncompact parameters cannot cause a smaller gap than QH8. The remaining arithmetic task is to estimate the actual finite zero-vector weights.

The full Gauss scalar on each cell is given by MD8 for a Jordan decomposition. QH4 reduces its compact Hecke spectrum to the $`2a`$ characters identified above. CY computes these weights in the cyclic case; the general continuation proves its lower bound through quadratic-fiber probabilities and low-depth cancellation. Small algebra dimension alone supplies no such bound. A complement with mixed positive and negative Gram levels is not automatically covered by the $`I=K_0(p^a)`$ setting.

For a maximal trace lattice, [EP13](elementary-prime-rallis-gap.md#7-trace-lattice-arithmetic-and-the-unresolved-depth) gives $`a\le1+\lfloor\log_p n\rfloor`$ at odd primes. Thus there are at most $`2+2\lfloor\log_p n\rfloor`$ possible positive compact values here. No count of global representations follows. The original determinant factor, other prime kernels, actual source level and curve-source norm are unchanged.

## Written-proof review

The double-coset classification, character compatibility and anti-involution proof are complete above. The author used the saved MD compact coefficient convention and CY rank-one Schur normalization. The coordinating and five-flow researchers independently read the entire actual QH1--QH8 proof and reopened these dependencies; both mathematical reviews passed. They checked the exact cell count, all character compatibility, finite induction, actual cyclic quotient, rank-one weights and restricted anchored consequence. No new external theorem is imported.

The coordinating and five-flow researchers also read the complete saved proof and all package navigation changes; both final saved-file reviews passed. The author checked all local proof links and scoped Markdown. No numerical tests or formal verification were performed; the general compact-frame bound is proved in the linked continuation.
