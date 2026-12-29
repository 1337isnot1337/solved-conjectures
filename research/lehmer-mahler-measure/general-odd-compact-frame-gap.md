# A rank-independent gap for odd integral compact frames

For a nondegenerate odd-prime quadratic module of level $`p^a`$, every positive eigenvalue of the zero-vector compact Gram is at least $`p^{-10a}`$, independently of rank and source multiplicity. Exact zero eigenvalues are retained.

Together with the rank-eight comparison, this bounds the original cyclic Rallis factor whenever an extreme Jordan layer has rank at least eight. The opposite extreme has no rank restriction. An interior anchor with a nonintegral complement, dyadic factors, the original determinant cost and the curve-source norm remain outside this result. No Mahler gap is proved.

## 1. Statement and compact normalization

Let $`p`$ be odd and let $`\mathscr D`$ be a nondegenerate finite quadratic $`p`$-module of level $`p^a`$, $`a\ge1`$. Write its odd-prime diagonalization as

```math
\begin{aligned}
 \mathscr D&=\bigoplus_i\mathbb Z/p^{b_i}\mathbb Z,
 \qquad q(x)=\sum_i\frac{u_ix_i^2}{p^{b_i}},
 \\ 1&\le b_i\le a,\quad \max_i b_i=a,\quad
     u_i\in\mathbb Z_p^\times,
 \\ E&=\sum_i b_i,\qquad |\mathscr D|=p^E.
\end{aligned}
```

Unimodular lattice directions do not change this discriminant module. Let $`\rho`$ be its unitary finite Weil representation of $`K=\mathrm{SL}_2(\mathbb Z_p)`$, let $`e=e_0`$ be its unit zero vector, and use first-slot-linear inner products. For any unitary $`K`$-representation $`R`$, set

```math
\mathcal G_{\mathscr D}(R)
 =\int_K\langle\rho(k)e,e\rangle R(k)\,dk,
\qquad\mathrm{vol}(K)=1.
\tag{GF1}
```

The rank-independent estimate is

```math
\mathrm{spec}(\mathcal G_{\mathscr D}(R))
 \subseteq\{0\}\cup[p^{-10a},\infty).
\tag{GF2}
```

The operator is positive by compact averaging and evaluation. If $`\mathscr D`$ is trivial, $`a=0`$ and the operator is the projection onto $`R^K`$, with positive gap one.

Put $`I_j=K_0(p^j)`$ and $`H_j=K(p^j)`$. The zero line has $`I_a`$-character

```math
\eta(i)=\left(\frac{\alpha}{p}\right)^E,
\qquad i=\begin{pmatrix}\alpha&\beta\\\gamma&\delta\end{pmatrix}.
\tag{GF3}
```

Use this character on each $`I_j`$, $`j\ge1`$. The [QH compact-Hecke calculation](quadratic-compact-hecke-spectrum.md#3-an-anti-involution-fixes-the-entire-algebra) proves that $`F_j=\mathrm{Ind}_{I_j}^K\eta`$ has exactly $`2j`$ inequivalent irreducible constituents, each once. The actual cyclic module $`C=\mathrm{span}\rho(K)e`$ is a quotient of $`F_a`$. If $`e`$ has squared projection norm $`w_\tau`$ on a constituent of dimension $`d_\tau`$, [Schur averaging](quadratic-compact-hecke-spectrum.md#4-the-actual-cyclic-coefficient-module-and-compact-gram) gives the only nonzero eigenvalue $`w_\tau/d_\tau`$ on each matching contragredient copy in $`R`$. It suffices to bound those ratios. The convolution is not asserted to be scalar on an entire $`K`$-type.

## 2. A lower bound for every represented quadratic fiber

For any homogeneous integral quadratic form $`Q`$ in $`m`$ variables over $`\mathbb Z_p`$, including degenerate forms, and any represented $`t\bmod p^a`$, normalized Haar satisfies

```math
\Pr[Q(x)=t\bmod p^a]\ge p^{-2a}.
\tag{GF4}
```

The number of variables is unrestricted. We prove the claim by induction on $`a`$, with $`a=0`$ immediate. Diagonalize $`Q`$ over $`\mathbb Z_p`$ and split $`Q=Q_0+pQ_1`$, where $`Q_0`$ is its unit-coefficient block of rank $`r`$. If $`r=0`$, representation forces $`p\mid t`$; divide by $`p`$ and use induction without measure loss.

A nonsingular fiber of a nondegenerate rank-$`r`$ quadratic form over $`\mathbb F_p`$ contains at least $`p^{r-2}`$ nonsingular points whenever nonempty. In rank one a nonsingular represented value has two roots. In rank two, a split form is equivalent to $`xy`$: a nonzero value has $`p-1`$ points and zero has $`2(p-1)`$ nonsingular points. An anisotropic binary form is a nonzero scalar times the norm from $`\mathbb F_{p^2}`$; its nonzero fibers have $`p+1`$ points, while zero has no nonsingular point.

For $`r\ge3`$ there is an isotropic vector: two square-coefficient sets, each of cardinality $`(p+1)/2`$, have a sum representing every field element. Apply this to the negative of a third diagonal coefficient, obtaining an isotropic vector with third coordinate one. Split off a hyperbolic plane. In coordinates $`xy+Q'(z)`$, take $`x\ne0`$ and solve for $`y`$ for each $`z`$. This gives $`(p-1)p^{r-2}`$ nonsingular points in every fiber.

If $`Q_0(x_0)=t\bmod p`$ has a nonsingular solution, there are therefore at least $`p^{r-2}`$ of them. For each choice of all the other variables, nonsingular Hensel lifting gives probability at least

```math
\frac{p^{r-2}p^{(r-1)(a-1)}}{p^{ra}}
 =p^{-a-1}\ge p^{-2a}
```

of the unit-block choices solving $`Q_0=t-pQ_1\bmod p^a`$. Averaging the other variables proves GF4 in this case.

Otherwise the represented residue is zero and the unit block is a single line or an anisotropic binary form; the preceding count excludes every other nonzero unit block. All its residue-zero coordinates vanish. Restrict these $`r\le2`$ coordinates to $`p\mathbb Z_p`$, at cost $`p^{-r}\ge p^{-2}`$, put $`x_0=py`$, and divide by $`p`$. A represented original solution supplies one for

```math
pQ_0(y)+Q_1(x_1)=t/p\bmod p^{a-1}.
```

Induction gives probability at least $`p^{-2}p^{-2(a-1)}`$. This proves GF4, including zero diagonal entries and arbitrarily many lower layers.

Apply it to $`Q=p^aq`$. Uniform $`\mathbb Z_p`$ coordinates reduce to uniform $`x\in\mathscr D`$ for $`Q\bmod p^a`$, since coordinate $`i`$ is periodic modulo $`p^{b_i}`$. Every nonempty exact-value fiber of $`q`$ in $`p^{-a}\mathbb Z_p/\mathbb Z_p`$ consequently has probability at least $`p^{-2a}`$. A nonempty union of such fibers has the same lower bound.

## 3. The two new compact types at each depth

For $`j\ge2`$, the fiber-constant inclusion $`F_{j-1}\to F_j`$ is isometric after normalization. Its orthogonal complement has exactly two irreducible constituents by QH. Because $`\eta`$ factors modulo $`p`$, the restriction of $`H_{j-1}/H_j`$ to that complement is untwisted.

The map

```math
\mathbb P^1(\mathbb Z/p^j\mathbb Z)
 \longrightarrow\mathbb P^1(\mathbb Z/p^{j-1}\mathbb Z)
```

has $`p`$-point fibers. The additive group $`H_{j-1}/H_j=\mathfrak{sl}_2(\mathbb F_p)`$ acts on each by translations. In an affine slope coordinate $`x`$, its translation functional, up to coordinate convention, is

```math
\begin{pmatrix}a&b\\c&-a\end{pmatrix}
 \longmapsto b+2ax-cx^2.
```

At infinity use the other chart. The $`p-1`$ nonconstant Fourier characters on the fiber are nonzero multiples of that functional. Across the $`p+1`$ projective residue points, these are precisely the $`p^2-1`$ nonzero nilpotent covectors of $`\mathfrak{sl}_2(\mathbb F_p)`$, identified with matrices using the nondegenerate trace pairing.

There are two $`\mathrm{SL}_2(\mathbb F_p)`$-orbits, distinguished by the square class of a nonzero nilpotent parameter. Conjugate a rank-one nilpotent to $`\left(\begin{smallmatrix}0&\nu\\0&0\end{smallmatrix}\right)`$; diagonal conjugation changes $`\nu`$ by a square. Its centralizer has $`2p`$ elements, so each orbit has $`(p^2-1)/2`$ elements.

Each projective residue point has $`p^{j-2}`$ lifts at depth $`j-1`$. Thus each nonzero nilpotent character occurs with multiplicity $`p^{j-2}`$ in the new space. The sums of character spaces over the two orbits are nonzero, disjoint and invariant under $`K`$. Since the new space has exactly two irreducibles, those orbit spaces are precisely the two irreducibles. Their common dimension is

```math
d_j=\frac{(p^2-1)p^{j-2}}2\lt p^j.
\tag{GF5}
```

This applies to either $`\eta`$. It presumes no irreducibility of a noncompact induced representation. New spaces at distinct depths have different principal-congruence conductor and cannot coincide.

## 4. Zero-vector weights as quadratic probabilities

Let $`v_j=P_{H_j}e`$ and $`B_j=\|v_j\|^2`$, with probability averaging. The groups $`H_j`$ are normal in $`K`$. For $`1\le j\le a`$, the equality $`I_j=H_jI_a`$ shows that $`v_j`$ has $`I_j`$-character $`\eta`$; its cyclic module is a quotient of $`F_j`$.

For $`j\ge1`$, Gauss decomposition in $`H_j`$ gives

```math
B_j=\Pr_x[p^jq(x)=0\text{ in }\mathbb Q_p/\mathbb Z_p].
\tag{GF6}
```

Indeed write the element as a lower unipotent of parameter $`c/\alpha\in p^j\mathbb Z_p`$, a diagonal unit $`\alpha\equiv1\bmod p^j`$, and an upper unipotent. The upper group fixes $`e`$, the diagonal zero-line scalar is one, and the [exact lower coefficient](mixed-depth-rallis-gap.md#3-an-exact-compact-gram-estimate-for-an-integral-complement) is

```math
\langle\rho(\bar n(z))e,e\rangle
 =|\mathscr D|^{-1}\sum_x\psi(-zq(x)).
```

The lower parameter is uniform on $`p^j\mathbb Z_p`$ for this integral. Gauss coordinates preserve product Haar up to a constant because $`\alpha`$ is a unit; normalize to probability. Averaging imposes exactly GF6. In particular $`B_1\ge p^{-2a}`$ by GF4, since the event contains $`q(x)=0`$.

For $`j\ge2`$ and $`u\in\mathbb Z_p`$, the same calculation on the coset $`\bar n(p^{j-1}u)H_j`$ gives

```math
\langle\rho(\bar n(p^{j-1}u))v_j,v_j\rangle
 =|\mathscr D|^{-1}
   \sum_{x:\,p^jq(x)\text{ integral}}
     \exp\!\left(-\frac{2\pi i u[p^jq(x)]}{p}\right).
\tag{GF7}
```

The brackets denote residue modulo $`p`$, independent of the representative of $`q`$ since $`j\ge1`$. Normality and idempotence of $`P_{H_j}`$ justify the use of $`v_j`$ in both slots.

The vector $`v_j`$ is fixed by the upper and diagonal subgroups of $`H_{j-1}/H_j`$: $`e`$ is fixed by upper unipotents and by diagonals congruent to one modulo $`p`$, and $`P_{H_j}`$ commutes with $`K`$. Its only possible characters of this additive Lie algebra are therefore multiples of the lower-coordinate functional. The zero character projects it onto $`v_{j-1}`$. For every nonzero parameter, Fourier inversion of GF7 identifies the squared projection norm with the probability of the corresponding nonzero residue $`[p^jq(x)]`$. The two nilpotent square-class orbits from Section 3 thus give exactly

```math
w_{j,\pm}=
\Pr\!\left[
 \begin{array}{l}
 q(x)\text{ has exact denominator }p^j,
 \\ \text{its leading unit is in the specified square class}
 \end{array}\right].
\tag{GF8}
```

A sign or dual-convention change merely exchanges the two names. Each present type has positive weight, and its event contains a represented exact $`q`$-fiber. GF4 and GF5 yield

```math
\frac{w_{j,\pm}}{d_j}\ge
 \frac{p^{-2a}}{p^j}\ge p^{-3a},
\qquad2\le j\le a.
\tag{GF9}
```

For an absent type the event is empty; its original zero is retained.

## 5. The two low-depth types and cancellation

The remaining contribution comes from the $`I_1`$-character vector $`v_1=P_{H_1}e`$. Put $`B=B_1`$. Its long-cell coefficient is exactly

```math
z=\langle\rho(w)v_1,v_1\rangle
   =\gamma_{\mathscr D}p^{-E/2},\qquad
|\gamma_{\mathscr D}|=1,\quad
\gamma_{\mathscr D}^2=\eta(-1).
\tag{GF10}
```

The coset $`wH_1`$, or $`H_1w`$, lies in the chart $`n(s)wI_a`$, with its right diagonal unit congruent to one modulo $`p`$. Its normalized Fourier coefficient is the constant in GF10, so averaging leaves it unchanged. This uses the actual Gauss scalar. Also $`B\in p^{-E}\mathbb Z`$ by GF6.

The [level-one two-cell calculation](consecutive-depth-rallis-gap.md#3-the-elementary-evaluation-gram-including-ranks-zero-one-and-two) gives

```math
\mathcal G_{\mathrm{low}}
 =\frac{BI+pzh_1}{p+1}
\tag{GF11}
```

on the matching $`I_1`$-character space, and zero off it. Here $`h_1`$ is the normalized twisted average of $`I_1wI_1`$. The measures are $`\mathrm{vol}(I_1)=1/(p+1)`$ and $`\mathrm{vol}(I_1wI_1)=p/(p+1)`$.

When $`\eta`$ is trivial, the two $`h_1`$ eigenvalues are $`1,-1/p`$. When $`\eta`$ is nontrivial quadratic, they are $`\pm\zeta/\sqrt p`$, with $`\zeta^2=\eta(-1)`$. These are the [saved level-one relations](elementary-prime-rallis-gap.md#3-two-normalized-iwahori-operators):
$`h_1^2=((p-1)/p)h_1+I/p`$ in the first case, and $`h_1^2=\eta(-1)I/p`$ in the second.

For even $`E`$, the possible low-depth values are

```math
\frac{B+pz}{p+1},\qquad\frac{B-z}{p+1},
\qquad z=\pm p^{-E/2}.
```

For odd $`E`$, they are

```math
\frac{B\pm p^{-(E-1)/2}}{p+1}.
\tag{GF12}
```

The phases cancel because $`\gamma_{\mathscr D}\zeta`$ is a sign. These are frame eigenvalues, not projection weights: they must not be divided again by an irreducible dimension. Compact averaging makes them nonnegative. Exact zeros remain, and a source lacking a type simply does not use its value.

If $`E\le4a+4`$, all numerators belong to $`p^{-E}\mathbb Z`$. Every positive value is at least

```math
\frac1{(p+1)p^E}\ge p^{-E-2}
 \ge p^{-4a-6}\ge p^{-10a}.
\tag{GF13}
```

Here $`a\ge1`$ and $`p+1\le p^2`$. If $`E>4a+4`$, the largest perturbation of $`B`$ in those numerators obeys

```math
p|z|=p^{1-E/2}\lt p^{-2a-1}\le B/p.
```

The values are then at least

```math
\frac{(1-1/p)B}{p+1}
 \ge p^{-2a-2}\ge p^{-10a},
\tag{GF14}
```

using $`(p-1)/(p(p+1))\ge p^{-2}`$ for $`p\ge3`$. GF9 and GF13--GF14 prove GF2 on every matching type, hence on arbitrary Hilbert direct sums with all multiplicities.

## 6. Consequence for the original Rallis comparison

Let $`Q`$ have even rank at least ten, and suppose a smallest or largest Gram-valuation layer has rank at least eight. Put $`A=a_{\max}-a_{\min}`$. If $`A=0`$, the normalized module is trivial and the rank-eight comparison gives gap at least $`5/6`$.

If $`A\ge1`$, extract eight unimodular lines after scaling at that extreme. At the smallest extreme, the complement is integral with quadratic level at most $`p^A`$. At the largest, its dual is integral and [MD's exact Fourier conjugacy](mixed-depth-rallis-gap.md#5-anchoring-at-the-largest-jordan-layer) gives the same compact Gram spectrum. GF2 and the two-sided MD comparison yield

```math
\text{nonzero scalar Rallis gap}\ \ge\frac56p^{-10A}.
\tag{GF15}
```

The [exact SG scaling](consecutive-depth-rallis-gap.md#2-exact-even-rank-scaling) and [SH inverse congruence](scalar-hecke-rallis-form.md#3-congruence-and-the-direction-of-the-gap-comparison) transfer this bound to the original cyclic Rallis factor, retaining its original kernel. The opposite extreme need not have rank at least three. The stronger cyclic estimate remains available in its special case.

This argument does not automatically apply to an interior anchor: its complement has mixed-sign Gram levels. The [one-complete-factor comparison](interior-anchor-rallis-gap.md) handles an extreme rank of at least three; the [open-orbit continuation](mixed-compact-frame-gap.md) removes that restriction and controls every odd rank-eight anchor, including two small extremes. The dyadic factor, marked curve-source norm and original determinant cost remain separate obligations.

For maximal trace lattices, [the saved depth bound](elementary-prime-rallis-gap.md#7-trace-lattice-arithmetic-and-the-unresolved-depth) gives $`A\le1+\lfloor\log_p n\rfloor`$. The [bad-radical estimate](rallis-good-rank-coercivity.md#6-exact-finite-test-and-arithmetic-size-of-the-remaining-support) $`R\le n^{10/3}M(P)^6`$ shows that the product of inverse GF15 gaps over applicable primes is at most

```math
(6/5)^bR^{10}n^{10b}
 =\exp(O((\log n)^2))
```

at a fixed Mahler ceiling. This concerns the actual product's positive support, using the saved commuting local-factor setup. Remaining prime kernels, other local factors and the global determinant and curve obligations are unchanged.

## Written-proof review

The coordinating researcher wrote the complete proof. The Mahler and five-flow researchers independently read and passed the entire actual GF1--GF15 file, including the two nilpotent orbit dimensions, exact probability weights, represented-fiber bound and low-depth cancellation. Both reopened the saved comparison and Hecke dependencies. Their shared suggestion to state $`I_j=H_jI_a`$ explicitly has been incorporated.

The only finite representation-theory input beyond the saved elementary-depth formulas is QH's complete double-coset and anti-involution proof, also actually read and passed by both independent reviewers and the coordinating researcher. The coordinating and five-flow researchers then read the complete saved proof and all package navigation changes; both final saved-file reviews passed. The author checked all local proof links and scoped Markdown. No numerical experiment, formal verification or global period bound is claimed.
