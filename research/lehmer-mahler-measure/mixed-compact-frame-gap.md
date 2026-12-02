# A mixed compact-frame gap from the open projective orbit

At an odd prime, any rank-eight Jordan layer supplies an explicit lower bound for the original cyclic Rallis factor above its exact kernel, without an extreme-layer condition. For valuation spread $`A`$, the bound is $`(5/6)p^{-10A-1}`$. A maximal trace lattice of even rank at least 36 always has such a layer at every odd prime. The total inverse cost over its odd bad primes is subexponential at a fixed Mahler ceiling.

The proof extends the [one-complete-factor comparison](interior-anchor-rallis-gap.md) using the open orbit of ordered projective points and exact compact projectors. It retains all zero eigenspaces and source multiplicities. Lower ranks, the dyadic factor, the original determinant cost and the curve-source norm still require separate estimates. No Mahler gap is proved.

## 1. Normalized induced modules and the exact open orbit

Let $`p`$ be odd, $`K=\mathrm{SL}_2(\mathbb Z_p)`$, $`a,b\ge1`$, $`I_j=K_0(p^j)`$ and $`N_j=p^{j-1}(p+1)`$. Let $`\eta_+,\eta_-`$ be trivial or quadratic zero-line characters, factoring modulo $`p`$. Put

```math
F_a=\mathrm{Ind}_{I_a}^K\eta_+,\qquad
F_b=\mathrm{Ind}_{I_b}^K\eta_-.
```

Use orthonormal coset bases over $`X_j=\mathbb P^1(\mathbb Z/p^j\mathbb Z)`$. Character phases are attached to these bases; their rank-one coordinate projections depend only on the projective point. Each $`\delta_x`$ has norm one. The distinguished vectors $`\delta_+,\delta_-`$ correspond to the first-column line $`(1,0)`$, and $`w\delta_-`$ to $`(0,1)`$.

The $`K`$-orbit of this ordered pair is exactly

```math
\begin{aligned}
 O&=\{(x,y)\in X_a\times X_b:
       x\bmod p\ne y\bmod p\},
 \\ |O|&=N_ap^b=p^{a+b-1}(p+1).
\end{aligned}\tag{OG1}
```

Two projective columns with distinct reductions have unit determinant. Choose lifts, scale one by that unit's inverse, and obtain a determinant-one matrix with the prescribed projective columns modulo $`p^a`$ and $`p^b`$. The stabilizer is $`J=I_a\cap wI_bw^{-1}`$, with the product line character. Thus the orbit synthesis from the unit coset basis of $`\mathrm{Ind}_J^K`$ of that character is an isometry $`S`$ onto the coordinate subspace spanned by $`O`$. Put $`Q_O=SS^*`$.

Let $`C_+,C_-`$ be the actual zero-vector cyclic modules of arbitrary integral nondegenerate quadratic $`p`$-modules $`\mathscr D_+,\mathscr D_-`$ of levels $`p^a,p^b`$. Their orbit synthesis maps

```math
T_+:F_a\longrightarrow C_+,\quad T_+\delta_+=e_+,
\qquad
T_-:F_b\longrightarrow C_-,\quad T_-\delta_-=e_-
```

are surjective equivariant maps. Let $`P_+,P_-`$ be their support projections, the orthogonal complements of their kernels, and set
$`W=P_+F_a\otimes P_-F_b`$.
[QH](quadratic-compact-hecke-spectrum.md#3-an-anti-involution-fixes-the-entire-algebra) makes each induced module multiplicity-free. Each support projection is therefore the sum of some low-depth types and some new types at subsequent depths. Completeness is not assumed.

Write $`\lambda_+,\lambda_-`$ for the smallest possible positive compact coefficient eigenvalues of the zero vectors. The [IA1 synthesis normalization](interior-anchor-rallis-gap.md#1-a-coefficient-spectrum-lemma-for-a-finite-orbit) gives

```math
\begin{aligned}
 \sigma_{\min}(T_+|_{P_+F_a})^2&=N_a\lambda_+,
 \\ \sigma_{\min}(T_-|_{P_-F_b})^2&=N_b\lambda_-.
\end{aligned}\tag{OG2}
```

[GF](general-odd-compact-frame-gap.md#1-statement-and-compact-normalization) proves $`\lambda_+\ge p^{-10a}`$ and $`\lambda_-\ge p^{-10b}`$. The maps are invertible only on their supports; omitted compact types remain omitted.

We prove the induced-module projection bound

```math
\mathrm{spec}(P_WQ_OP_W|_W)
 \subseteq\{0\}\cup[1/(p+1),1].
\tag{OG3}
```

It holds for any sums $`P_+,P_-`$ of irreducible constituents, independently of the arithmetic choices selecting them.

## 2. High-depth projectors preserve residue fibers

Write $`N=p+1`$ and let $`B_x`$ be the coordinate projection onto the fiber over $`x\in X_1=\mathbb P^1(\mathbb F_p)`$. There are normalized fiber-constant inclusions $`F_j\to F_A`$, $`1\le j\le A`$, for the same character, obtained by pullback of sections. They are isometric and equivariant; character phases factor through level one. In particular $`F_1`$ has a unit basis vector for each residue point.

For $`j\ge2`$, the orthogonal complement of $`F_{j-1}`$ in $`F_j`$ has exactly two irreducibles by QH. The [GF5 proof](general-odd-compact-frame-gap.md#3-the-two-new-compact-types-at-each-depth) gives

```math
\text{each new-type projector, lifted to }F_A,
\text{ commutes with every }B_x.
\tag{OG4}
```

Indeed $`H_{j-1}/H_j=\mathfrak{sl}_2(\mathbb F_p)`$ acts by translations on each $`p`$-element fiber of $`X_j\to X_{j-1}`$, and the character is trivial on this group. Its nonconstant fiber Fourier characters are nonzero nilpotent covectors. The two square-class orbits give precisely the two new irreducibles: the orbit sums are invariant, nonzero and disjoint, while QH supplies exactly two constituents. Their projections operate separately on each fiber, hence preserve residue fibers. Pullback to level $`A`$ and its adjoint average only within fibers of $`X_A\to X_j`$, also preserving residues.

The projector onto the whole $`F_1`$ preserves residue fibers too. Thus $`F_A`$ decomposes into $`F_1`$ and its individual high-depth irreducibles by projectors commuting with every $`B_x`$. The selected cyclic space decomposes into selected high irreducibles and a selected low subspace $`L\subseteq F_1`$, which is zero, one low irreducible or all of $`F_1`$.

Since

```math
Q_O=I-\sum_{x\in X_1}B_x\otimes B_x,
```

its compression to $`W`$ has no cross terms between these high/low blocks. This uses OG4 and the statement for the whole $`F_1`$; it does not assume that a partial low projector commutes with $`B_x`$.

## 3. Blocks with a high-depth factor

On a block with two selected high irreducibles, $`Q_O`$ commutes with both type projections. Its restriction is a projection, so every positive eigenvalue is one, with its kernel retained.

On a block with one high irreducible $`H`$ and a low subspace $`L`$, split $`H`$ into its residue fibers $`H_x=B_xH`$. On $`H_x\otimes L`$, the compressed operator is

```math
I_{H_x}\otimes
 \left(I_L-|P_L\delta_x\rangle\langle P_L\delta_x|\right).
\tag{OG5}
```

Here $`\delta_x`$ is the unit level-one coordinate vector. Since $`P_L`$ commutes with $`K`$, which acts transitively by unitary monomial matrices,

```math
\|P_L\delta_x\|^2=\frac{\dim L}{N}
```

for every $`x`$. If $`0<\dim L<N`$, the possible eigenvalues are one and $`1-\dim L/N\ge1/N`$. If $`\dim L=N`$, they are zero and one; $`L=0`$ supplies no block. This proves OG3 on high/high and high/low blocks, without bounding the dimension of $`H`$ or its source multiplicity.

## 4. The level-one quadratic projectors and their phases

For trivial character, $`F_1`$ is the permutation representation on $`X_1`$. Its projectors are

```math
P_1=\frac1N\boldsymbol1\boldsymbol1^*,\qquad
P_{\rm St}=I-P_1,
\tag{OG6}
```

of ranks one and $`p`$. QH gives their irreducibility, without a new noncompact representation-theory input.

For nontrivial quadratic character, choose line representatives

```math
v_x=(x,1)\quad(x\in\mathbb F_p),\qquad
v_\infty=(1,0).
```

Let $`\chi`$ be the quadratic character, extended by $`\chi(0)=0`$, and set $`M_{xy}=\chi(\det(v_x,v_y))`$. This matrix commutes with the induced action: if $`gv_x=t_{g,x}v_{gx}`$, preservation of determinants supplies the two character factors from the monomial basis change. Its diagonal is zero and all other entries belong to $`\{1,-1\}`$.

One has $`M^*=\chi(-1)M`$ and $`MM^*=pI`$. Every row has squared norm $`p`$. Distinct rows are orthogonal: transitivity on ordered distinct lines, up to unit phases, reduces to infinity and zero, for which the sum is $`\sum_{z\in\mathbb F_p}\chi(-z)=0`$ and the infinity term is zero.

Choose $`|\zeta|=1`$ with $`\zeta^2=\chi(-1)`$. Then

```math
\begin{aligned}
 A&=\frac{M}{\zeta\sqrt p},\qquad A^*=A,\quad A^2=I,
 \\ A_{xx}&=0,\qquad A_{xy}^2=\frac{\chi(-1)}p
       \quad(x\ne y).
\end{aligned}
```

It has trace zero. The two irreducible projectors, each of rank $`N/2`$, are

```math
P_\sigma=\frac{I+\sigma A}{2},\qquad \sigma\in\{1,-1\}.
\tag{OG7}
```

Changing the choice of $`\zeta`$ exchanges their names. When two quadratic modules occur, use the same coordinate gauge: their inducing characters agree, and their possibly different selected constituents are recorded by $`\sigma`$.

## 5. The entire low/low block

Let $`P,Q`$ be the selected level-one projectors, possibly full or zero. In $`F_1^+\otimes F_1^-`$, let $`D`$ be the diagonal-coordinate space spanned by $`\delta_x\otimes\delta_x`$, with isometric synthesis $`J_D`$. The compressed open-orbit operator is

```math
I_W-ZZ^*,\qquad Z=(P\otimes Q)J_D.
```

Its diagonal-coordinate Gram is the entrywise product

```math
Z^*Z=P\circ Q,\qquad
(P\circ Q)_{xy}=P_{xy}Q_{xy}.
\tag{OG8}
```

This is Hermitian and positive. With a nontrivial product character, the diagonal-coordinate space carries that induced character; the chosen gauge keeps OG8 exact.

If either projector is full, $`P\circ Q`$ is diagonal, with entries $`\dim(\text{other})/N`$. The compression has possible eigenvalues one and $`1-\dim(\text{other})/N`$. Full/full has an exact zero, and every positive value is at least $`1/N`$. A zero factor gives no block.

For proper nonzero projectors, direct multiplication of OG6--OG7 gives:

| Selected pair | Possible eigenvalues of the diagonal-coordinate Gram |
| --- | --- |
| $`1,1`$ | $`1/N,\ 0`$ |
| $`1,\mathrm{St}`$ | $`1/N,\ 0`$ |
| $`\mathrm{St},\mathrm{St}`$ | $`p/N,\ (p-1)/N`$ |
| $`1,P_\sigma`$ | $`1/N,\ 0`$ |
| $`\mathrm{St},P_\sigma`$ | $`(p+1)/(2N),\ (p-1)/(2N)`$ |
| $`P_\sigma,P_\tau`$ | $`(1+s)/4,\ (p-s)/(4p)`$, where $`s=\sigma\tau\chi(-1)\in\{1,-1\}`$ |

These are the values denoted OG9; zeros can have additional multiplicity. In the last row, the diagonal is $`1/4`$ and every off-diagonal entry is $`s/(4p)`$. The trivial line has eigenvalue $`(1+s)/4`$, and its orthogonal complement has $`(p-s)/(4p)`$. This retains the quadratic phase. For the penultimate row the Gram is $`(pI-\sigma A)/(2N)`$; for $`1,P_\sigma`$ it is $`P_\sigma/N`$.

Every value in OG9 is at most $`p/N<1`$. The nonzero spectra of $`ZZ^*`$ and $`Z^*Z`$ coincide, so every proper low/low block has positive gap at least $`1/N`$ and no kernel. Combining all blocks proves OG3, including every exact kernel from the other cases.

## 6. The mixed coefficient spectrum without completeness

Put $`B=T_+\otimes T_-`$ and $`v=e_+\otimes\rho_-(w)e_-`$. The orbit synthesis for $`v`$ from the unit coset basis of $`\mathrm{Ind}_J^K`$ is exactly $`BS`$. Its restriction $`B|_W`$ is invertible, with squared smallest singular value at least $`N_aN_b\lambda_+\lambda_-`$. The kernel of $`B`$ on the whole tensor product is $`W^\perp`$.

The positive singular values of $`P_WS`$ are the square roots of the positive eigenvalues of $`P_WQ_OP_W`$. OG3 therefore gives

```math
\sigma_{\min}^{+}(BS)^2
 \ge\frac{N_aN_b\lambda_+\lambda_-}{p+1}.
```

No lower bound for a proper quotient is used outside its support. The kernel is exactly that of $`P_WS`$; the singular-value inequality is applied after removing that kernel.

By IA1, the possible positive mixed coefficient eigenvalues are those of $`(BS)^*(BS)/|O|`$. Since $`N_aN_b/|O|=(p+1)/p`$, for every unitary compact source

```math
\begin{aligned}
 \mathrm{spec}(\mathcal G_{\rm mix}(R))
 &\subseteq\{0\}\cup[\lambda_+\lambda_-/p,\infty),
 \\ &\subseteq\{0\}\cup[p^{-10(a+b)-1},\infty).
\end{aligned}\tag{OG10}
```

All multiplicities and missing types remain. This proves the mixed bound for arbitrary nondegenerate integral $`\mathscr D_+,\mathscr D_-`$. If one is trivial, use GF or its full Fourier conjugate instead.

## 7. Any odd rank-eight anchor and the trace-lattice range

Let $`Q`$ have even rank $`n\ge10`$ and $`p`$ be odd. Suppose some Jordan layer has rank at least eight. If it is an extreme layer, GF gives original cyclic gap $`(5/6)p^{-10A}`$, where $`A`$ is the total valuation spread; at $`A=0`$ the gap is at least $`5/6`$.

For an interior layer, apply [SG scaling](consecutive-depth-rallis-gap.md#2-exact-even-rank-scaling) and extract exactly eight unimodular lines. The complement is even-rank. As in [IA's partial Fourier transfer](interior-anchor-rallis-gap.md#5-transfer-to-an-interior-rank-eight-anchor), its original compact vector becomes $`e_+\otimes\rho_-(w)e_-`$, with levels $`p^a,p^b`$ and $`a+b=A`$. These compact pieces can individually have odd rank; only their finite $`K`$-actions enter OG10. The noncompact comparison retains even-rank factors.

The [MD6 comparison](mixed-depth-rallis-gap.md#2-a-rank-eight-comparison-on-any-unitary-representation), OG10 and [SH inverse congruence](scalar-hecke-rallis-form.md#3-congruence-and-the-direction-of-the-gap-comparison) yield

```math
\text{positive gap of the original cyclic Rallis factor}
 \ \ge\frac56p^{-10A-1}.
\tag{OG11}
```

The original kernel, source image and determinant normalization are unchanged. There is no extreme-rank restriction. This local statement is independent of real signature; it does not extend Salem compact-curve geometry to other signatures.

For maximal trace lattices, [the different bound](elementary-prime-rallis-gap.md#7-trace-lattice-arithmetic-and-the-unresolved-depth) gives $`A\le1+\lfloor\log_p n\rfloor`$. If $`\mathcal B`$ is a set of applicable odd bad primes, $`b=|\mathcal B|`$ and $`R=\prod_{p\in\mathcal B}p`$, the inverse product is at most

```math
(6/5)^bR^{11}n^{10b}
 =\exp(O((\log n)^2))
\tag{OG12}
```

at a fixed Mahler ceiling, using the [RC radical bound](rallis-good-rank-coercivity.md#6-exact-finite-test-and-arithmetic-size-of-the-remaining-support) $`R\le n^{10/3}M(P)^6`$. Extreme and zero-spread cases have stronger bounds and may use this common weaker budget. It concerns the commuting product's positive support and asserts no injectivity.

There are at most $`2+\lfloor\log_p n\rfloor`$ Gram valuation layers. A rank-eight layer therefore exists whenever
$`n>7(2+\lfloor\log_p n\rfloor)`$.
In particular this holds at every odd prime for every even $`n\ge36`$: for $`36\le n<81`$ the right side is at most 35; for $`3^k\le n<3^{k+1}`$, $`k\ge4`$, the inequality $`3^k>7(k+2)`$ follows by induction.

Thus OG11 covers all odd maximal-trace factors in those ranks, above their exact kernels. The separate [complete dyadic argument](complete-dyadic-rallis-gap.md) supplies the factor at two in even rank at least 66 and combines it with OG12 into an explicit global lower norm on the cyclic source. The original determinant cost and marked curve-source norm remain. Smaller ranks are outside these local theorems; the same continuation records an elementary positive Mahler floor for bounded degree.

## Written-proof review

The author wrote and reread the complete orbit, projector, phase, singular-value and normalization proof. The coordinating and five-flow researchers independently read the whole actual OG1--OG12 draft and passed it. They checked high-depth projector locality, all low-pair Gram values including both quadratic phases, exact kernels, the support-only synthesis comparison, the orbit-index cancellation, and the rank-36 arithmetic consequence. The saved QH/GF/IA/MD/SG/SH dependencies were actually read; no new external theorem is imported.

The coordinating and five-flow researchers then read the entire saved proof and all four navigation changes; both final saved-file reviews passed. The author checked scoped Markdown, source bytes and all eleven local proof targets. No numerical test, formal verification or resolution of Lehmer's conjecture is claimed.
