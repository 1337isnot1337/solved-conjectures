# A compact-frame gap for cyclic odd discriminant modules

The classical decomposition of the finite cyclic Weil representation gives an explicit gap for its zero-vector compact Gram. For a cyclic discriminant module of order $`p^a`$, with $`p`$ odd, every nonzero eigenvalue is at least $`2/[p^{a-1}(p+1)]`$. The calculation retains arbitrary source multiplicity and the exact kernel.

Combined with the [rank-eight comparison](mixed-depth-rallis-gap.md#2-a-rank-eight-comparison-on-any-unitary-representation), this gives a gap of at least $`p^{-a}`$ for the original cyclic Rallis factor when its scaled complementary discriminant is cyclic, or becomes cyclic after taking the dual lattice. It does not cover general mixed-depth modules or bound the global curve norm.

## 1. Setting and the primary decomposition

Let $`p`$ be odd and $`a\ge1`$. Take

```math
\mathscr D=\mathbb Z/p^a\mathbb Z,\qquad
q(x)=ux^2/p^a,\quad u\in\mathbb Z_p^\times.
```

Write $`\rho_a`$ for its finite Weil representation of $`K=\mathrm{SL}_2(\mathbb Z_p)`$, with normalized orthonormal basis $`\{e_x\}`$. Scalar choices in a projective presentation are fixed by the actual local Weil action. Put $`e=e_0`$ and $`\phi(k)=\langle\rho_a(k)e,e\rangle`$, using first-slot-linear products. For any unitary representation $`R`$ of $`K`$, define

```math
\mathcal G_{\mathscr D}(R)=\int_K\phi(k)R(k)\,dk,
\qquad\mathrm{vol}(K)=1.
\tag{CY1}
```

The assertion is positivity and

```math
\mathrm{spec}(\mathcal G_{\mathscr D}(R))
 \subseteq\{0\}\cup[2/N_a,\infty),
\qquad N_a=p^{a-1}(p+1).
\tag{CY2}
```

The operator vanishes on the orthogonal complement of the actual evaluation image. That image need not be the whole $`K_0(p^a)`$-character space.

The primary input is Julien Korinman, *Irreducible factors of Weil representations and TQFT*, [arXiv:1310.0390v6, 27 October 2017](https://arxiv.org/pdf/1310.0390v6): Theorem 1.1(2)--(5), printed pp2--3; Lemma 3.3 and its proof, printed pp9--10; and the odd-prime explanation in Section 4.1, printed p11. In genus one, the decomposition separates an old space of depth two less from new even and odd irreducibles; all resulting irreducibles at distinct depths are inequivalent. It includes the depth-two trivial old space.

The paper's cyclotomic parameter may be specialized to $`\exp(2\pi i u/p^a)`$. Its upper-unipotent generator then acts by this root to $`x^2`$, and its other generator is the associated quadratic Fourier operator. Thus the decomposition applies to either square class of $`u`$. A common scalar change from the paper's projective convention to the actual linear action preserves these subspaces, their inequivalence within the representation, and the orthogonal projection norms used below. The decomposition is attributed to that source; only its zero-vector weights and their use in the saved Rallis comparison are being calculated here.

## 2. Projection weights of the actual zero vector

At depth $`b\ge2`$, the normalized embedding is

```math
i_b(e_x)=p^{-1/2}\sum_{t\bmod p}
              e_{px+tp^{b-1}},
\qquad x\bmod p^{b-2}.
\tag{CY3}
```

For $`b=2`$ the domain is the one-dimensional trivial module. This is the source's old-space embedding divided by $`\sqrt p`$; it is also the [normalized isotropic-subgroup embedding](cyclic-theta-coefficient-source.md#5-a-separate-exact-overlattice-identity-and-its-limitation) for $`H=p^{b-1}\mathscr D`$, whose quotient $`H^\perp/H`$ has order $`p^{b-2}`$. The supports of the displayed basis vectors are disjoint, so $`i_b`$ is an isometry. Its adjoint satisfies

```math
i_b^*e_0=p^{-1/2}e_0.
```

Consequently $`e_0`$ has squared projection norm $`1/p`$ on the old space and $`1-1/p`$ on its orthogonal complement. The involution $`e_x\mapsto e_{-x}`$ fixes $`e_0`$ and commutes with the embedding. Its new projection therefore belongs entirely to the even new irreducible.

The even subspace at depth $`b`$ has dimension $`(p^b+1)/2`$. Hence the new even summand $`W_b^+`$ has dimension

```math
d_b=\frac{p^b-p^{b-2}}2,\qquad b\ge2.
\tag{CY4}
```

For $`b=1`$ the even summand has dimension $`(p+1)/2`$; at $`b=0`$ the terminal summand has dimension one. For $`b=a-2j\ge2`$, the weight of $`e_0`$ on the depth-$`b`$ even new summand inside level $`a`$ is

```math
w_{a,b}=p^{-j}(1-1/p).
```

The terminal weight is $`p^{-j}`$ when $`b=1`$, or $`p^{-a/2}`$ when $`b=0`$. All are positive. Since the summands are inequivalent irreducibles, the compact cyclic span of $`e_0`$ is their direct sum, namely the whole even subspace. No odd summand occurs.

## 3. Compact averaging and its nonzero eigenvalues

The average in CY1 need not act as a scalar on an entire irreducible $`K`$-type of $`R`$. Write $`e=\sum_\alpha v_\alpha`$ in the pairwise inequivalent even summands $`E_\alpha`$, of dimensions $`d_\alpha`$. Schur orthogonality says that, on a matching contragredient $`K`$-type, the coefficient of $`v_\alpha`$ defines a rank-one operator with only nonzero eigenvalue

```math
\frac{\|v_\alpha\|^2}{d_\alpha}.
\tag{CY5}
```

On its orthogonal directions it is zero. Every occurrence of that type has the identical operator; multiplicity introduces an identity tensor factor. Equivalently this is evaluation after the orthogonal projection onto $`(R\otimes\rho_a)^K`$, as in the [SH compact-cell identity](scalar-hecke-rallis-form.md#2-exact-scalar-convolution-including-the-compact-cell). Positivity is therefore independent of the choice of matrices or coefficient phases.

The coefficient factors through $`K/K(p^a)`$. Averaging first over $`K(p^a)`$ makes CY1 zero off its invariant space; on that space it is the finite-group average just described, with arbitrary unitary multiplicities permitted.

For $`b=a-2j\ge2`$, CY4--CY5 give

```math
\frac{w_{a,b}}{d_b}=\frac{2p^j}{N_a}.
```

For terminal $`b=1`$, $`a=2j+1`$, the ratio is also $`2p^j/N_a`$. For terminal $`b=0`$, $`a=2j\ge2`$, it is $`p^{-j}`$, and

```math
p^{-j}\ge\frac2{N_a},
\qquad p^{j-1}(p+1)\ge2.
```

This proves CY2. The operator is zero if no matching type occurs. Its exact kernel is retained rather than excluded by an assumption of fixed-vector nonvanishing.

## 4. Consequence for an anchored local Rallis operator

Suppose an even integral lattice $`Q`$ of rank at least ten has a Jordan layer from which eight orthogonal lines can be extracted. Scale the whole form at that layer using [SG's exact even-rank identity](consecutive-depth-rallis-gap.md#2-exact-even-rank-scaling). Require one of these conditions:

1. The complementary lattice is integral and its discriminant module is cyclic of order $`p^a`$.
2. All its Gram levels are nonpositive, and its dual lattice has cyclic discriminant module of order $`p^a`$.

These are explicit restrictions on the complement. The eight extracted lines form the unimodular rank-eight lattice $`W`$. In the first case, the compact Gram in MD6 is CY1. In the second, the normalized Fourier transform conjugates it to CY1 by $`R(w)`$, exactly as in [MD12](mixed-depth-rallis-gap.md#5-anchoring-at-the-largest-jordan-layer). The actual unitary twist, normalized indicator and Haar are retained.

The two-sided MD6 comparison identifies the scalar kernel with the compact-Gram kernel and gives nonzero scalar gap at least

```math
\frac56\frac2{N_a}
 =\frac5{3N_a}\ge\frac5{4p^a}>\frac1{p^a}.
\tag{CY6}
```

SG transfers the scalar operator back to the original form. The [SH inverse congruence](scalar-hecke-rallis-form.md#3-congruence-and-the-direction-of-the-gap-comparison) transfers the gap to the original cyclic Rallis factor without an inverse-Gram loss. Under these restrictions the factor is positive and has nonzero gap at least $`p^{-a}`$, with its original kernel retained.

For example, this covers two arbitrarily separated Gram levels with multiplicities $`(n-1,1)`$ or $`(1,n-1)`$, where $`n\ge10`$ is even. After anchoring at the layer of multiplicity $`n-1`$, the remaining unimodular directions do not affect the finite cyclic module. It does not cover an arbitrary rank-two module or a complement with several positive depths. Original determinant, marked level and curve-source obligations remain.

## Written-proof review

The coordinating researcher wrote the derivation and read the specified Korinman passages. The Mahler and five-flow researchers independently read the complete actual CY proof, Theorem 1.1, the full Lemma 3.3 embedding proof and the odd-prime explanation in Section 4.1; both mathematical and source reviews passed. They checked the normalized old-space weight, unit-root specialization, even summands, rank-one Schur spectra, arbitrary multiplicities and the restricted MD/SG/SH transfer. This does not claim a new audit of the older Kloosterman character-sum theorem cited in the primary source.

The coordinating and five-flow researchers then read the complete saved proof and both navigation changes; both final saved-file and navigation reviews passed. No numerical tests, formal verification, general mixed-depth estimate or curve-source estimate is claimed.
