# Physical wedge height rounds a near-normalized reductive subgroup

Supporting calculation, 2026-11-30. The arithmetic rounding
statement applies to every reciprocal input of degree $`n=2d\ge4`$.
Its balanced-root escape consequence is Salem-only. This makes
the dependence on a subgroup's physical wedge height explicit;
it does not produce the subgroup, its height bound, or the
near-normalization estimate required by an effective-dynamics
alternative.

## 1. An integral trace projector

Let $`\Lambda=\Lambda_Z`$ be the [covolume-one field lattice](cartan-dynamics-interface.md#exact-determinant-and-shortest-vector-thickness) at a
Cartan frame, with $`M=M(P)>1`$. Put
$`\mathcal A=\mathop{\mathrm{End}}_{\mathbb Z}(\Lambda)`$.
Its real span $`\mathcal V=\mathop{\mathrm{End}}_{\mathbb R}(E_{\mathbb R})`$
has Frobenius inner product. Transpose in this physical metric
defines an orthogonal involution $`J(X)=X^{\mathsf T}`$, and
```math
 \tau(X,Y)=\mathop{\mathrm{Tr}}(XY)=\langle JX,Y\rangle_{\rm F}.
```
Transpose need not preserve the integral lattice $`\mathcal A`$;
only its orthogonality is used.

Let $`\mathfrak h\subset\mathop{\mathrm{End}}_{\mathbb Q}(E)`$
be a nonzero rational subspace such that $`\tau|_{\mathfrak h}`$
is nondegenerate. Choose a $`\mathbb Z`$-basis $`A_1,\ldots,A_r`$
of $`\mathfrak h\cap\mathcal A`$, and define the basis-independent
physical wedge height

```math
 \mathcal H=\left|A_1\wedge\cdots\wedge A_r\right|_{\rm F},
 \qquad G_{ij}=\mathop{\mathrm{Tr}}(A_iA_j),
 \qquad D_H=|\det G|.
 \tag{PG1}
```

Each entry of $`G`$ is an integer: in an integral basis of
$`\Lambda`$, the $`A_i`$ are integer matrices. Its determinant
is a nonzero integer by the nondegeneracy hypothesis.
The exterior-power inner product and orthogonality of $`J`$ give

```math
 1\le D_H
 =\left|\left\langle
      \bigwedge_{i=1}^r JA_i,\,
      \bigwedge_{i=1}^r A_i
    \right\rangle\right|
 \le\mathcal H^2.
 \tag{PG2}
```

Let $`P`$ be the $`\tau`$-orthogonal projector onto
$`\mathfrak h_{\mathbb R}`$, along its $`\tau`$-orthogonal
complement. Its explicit formula is
```math
 P(X)=\sum_{i,j=1}^r A_i(G^{-1})_{ij}
                       \mathop{\mathrm{Tr}}(A_jX).
```
The adjugate formula proves $`D_HP(\mathcal A)\subset\mathcal A`$.

To bound its physical norm, choose a Frobenius-orthonormal matrix
$`U:\mathbb R^r\to\mathcal V`$ with image
$`\mathfrak h_{\mathbb R}`$, and put $`K=U^{\mathsf T}JU`$.
Then
```math
 P=UK^{-1}U^{\mathsf T}J,\qquad
 |\det K|=D_H/\mathcal H^2.
```
All singular values of $`K`$ are at most one. Its smallest
singular value is therefore at least their product
$`D_H/\mathcal H^2`$. Consequently

```math
 \|P\|_{{\rm F}\to{\rm F}}
       \le\mathcal H^2/D_H\le\mathcal H^2.
 \tag{PG3}
```

There is no factor depending on $`r`$ in (PG2)--(PG3).

For application to a reductive algebraic subgroup of
$`\mathrm{GL}(E)`$, the trace restriction is nondegenerate.
One can check this after passing to a complex maximal torus.
The weights of the faithful representation span its rational
character space, so the trace form on the real span of the
cocharacters is a positive-definite sum of weight squares.
Opposite root spaces pair nontrivially: for a coroot $`H_\alpha`$
and root vectors with $`[E_\alpha,E_{-\alpha}]=H_\alpha`$,
invariance gives
$`2\tau(E_\alpha,E_{-\alpha})=\tau(H_\alpha,H_\alpha)>0`$.
All other root-space pairs are orthogonal except opposite roots.
This uses the same [classical characteristic-zero root decomposition
as the saved Salem subgroup argument](salem-balanced-root-dynamics.md#2-all-connected-rational-subgroups-containing-c); no assertion for arbitrary
nonreductive subgroups is made.

## 2. Grassmann proximity implies exact normalization

Let $`C`$ be multiplication by $`\alpha`$.
In the physical Cartan frame,
$`\|C\|_{\rm op},\|C^{-1}\|_{\rm op}\le M`$.
Write $`S=\mathop{\mathrm{Ad}}C`$ on $`\mathcal V`$.
Then $`S`$ preserves $`\tau`$ and the lattice $`\mathcal A`$,
and $`\|S\|,\|S^{-1}\|\le M^2`$.
The trace projector onto $`S\mathfrak h_{\mathbb R}`$ is
$`Q=SPS^{-1}`$. Put $`A=\mathcal H^2/D_H\ge1`$; then
$`\|P\|\le A`$ and $`\|Q\|\le M^4A`$.

Define the Grassmann gap by
$`\epsilon=\|\Pi_{\mathfrak h}-\Pi_{S\mathfrak h}\|_{{\rm F}\to{\rm F}}`$,
where the $`\Pi`$'s are the ordinary Frobenius-orthogonal
projectors. Because
$`\ker P=J(\mathfrak h^\perp)`$ and
$`\ker Q=J((S\mathfrak h)^\perp)`$, the ordinary gap between
these two kernels is also exactly $`\epsilon`$.
For $`v\in\mathfrak h`$, approximation by $`S\mathfrak h`$
gives
$`\|(I-Q)v\|\le(1+\|Q\|)\epsilon\|v\|`$.
For $`w\in\ker P`$, approximation by $`\ker Q`$ gives
$`\|Qw\|\le\|Q\|\epsilon\|w\|`$.
Apply these to
$`P-Q=(I-Q)P-Q(I-P)`$:

```math
 \|P-Q\|
 \le\epsilon\bigl((1+\|Q\|)\|P\|
                         +\|Q\|(1+\|P\|)\bigr)
 \le4M^4\frac{\mathcal H^4}{D_H^2}\epsilon.
 \tag{PG4}
```

The [saved ambient-adjoint transference estimate (FT10)–(FT11)](cartan-dynamics-interface.md#5-the-ambient-adjoint-endomorphism-lattice) applies to
$`D_H(Q-P)\in\mathop{\mathrm{End}}_{\mathbb Z}(\mathcal A)`$.
If $`Q-P\ne0`$, it has norm at least $`1/(D_H n^3M^4)`$.
Keeping the same determinant in (PG4) therefore gives

```math
 \epsilon<\frac{D_H}{4n^3M^8\mathcal H^4}
 \quad\Longrightarrow\quad
 S\mathfrak h=\mathfrak h.
 \qquad
 \text{In particular, }\quad
 \epsilon<\frac1{4n^3M^8\mathcal H^4}
 \text{ suffices.}
 \tag{PG5}
```

If $`\mathfrak h=\mathop{\mathrm{Lie}}H`$ for a connected
rational algebraic subgroup $`H`$, equality of Lie algebras
implies $`CHC^{-1}=H`$ in characteristic zero. Indeed the
intersection has the full Lie algebra and thus full dimension
in each connected subgroup. The arithmetic rounding itself did
not require the input to be Salem.

## 3. The Salem balanced-root consequence

Now let the input be Salem, and let $`H`$ be a proper connected
reductive rational subgroup of $`SO(E,Q)`$. Use the balanced
short-root generator $`N_v`$ from the [saved subgroup
classification and its exact-normalizer corollary](salem-balanced-root-dynamics.md#3-one-direction-with-a-uniform-lie-algebra-angle). The latter says that
$`CHC^{-1}=H`$ forces

```math
 \frac{\mathop{\mathrm{dist}}_{\rm F}
          (N_v,\mathop{\mathrm{Lie}}H(\mathbb R))}
      {\|N_v\|_{\rm F}}\ge\frac1{\sqrt2}.
 \tag{PG6}
```

Therefore proximity of that normalized distance to a value
strictly less than $`1/\sqrt2`$ is incompatible with (PG5)'s
near-normalization hypothesis. Actual compact holonomy phases
may be used as in the saved balanced-root statement; arbitrary
full compact rotations are not inserted.

For example, if an actual focusing argument supplied
$`\mathcal H\le R^a`$, $`\epsilon\le R^{-b}`$, and $`M\le B_0`$,
the explicit sufficient rounding condition is

```math
 R^{\,b-4a}>4n^3B_0^8.
 \tag{PG7}
```

No cited dynamics theorem is asserted here to supply these two
estimates, their covariance under the arithmetic return, or an
inequality $`b>4a`$. The wedge height in (PG1) is the physical
covolume of the saturated Lie lattice, not a maximum coefficient
height in a chosen rational basis. Its comparison to an external
theorem's height must be established separately.

This is a quantitative supporting step toward the existing
near-normalizer alternative. It provides neither a uniform
Cartan discrepancy bound nor a Lehmer or Salem gap.
On 2026-11-30 the coordinating and independent mathematical
reviewers passed the actual (PG1)–(PG7) draft, including the
improved determinant-retaining fourth-power threshold, the trace
nondegeneracy argument and the full-reciprocal versus Salem scope.
Both reviewers also passed the final integrated repository proof,
dependency links and README summary. Scoped Markdown and whitespace
checks passed. This is a reviewed written argument; no numerical or
Lean verification is claimed.
