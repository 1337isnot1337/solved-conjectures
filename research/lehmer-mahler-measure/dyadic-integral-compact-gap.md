# Low dyadic compact weights from a fixed orbit Gram

For an honest integral dyadic Weil action of quadratic level dividing $`2^a`$, with $`a\ge3`$, every positive compact coefficient eigenvalue is at least $`2^{-32768a}`$, independently of rank and source multiplicity. Exact zero eigenvalues are retained.

The proof combines the [deep-type probability formula](dyadic-deep-compact-types.md) with a low-type comparison and a fixed cyclotomic orbit Gram. A [mixed-frame continuation](dyadic-honest-mixed-frame-gap.md) handles two honest integral factors; the [metaplectic extension](genuine-dyadic-compact-gap.md) also treats genuine integral factors with their cover phases. The [odd-indicator continuation](complete-dyadic-rallis-gap.md) completes the original dyadic Rallis gap in maximal-trace even rank at least 66. The determinant cost and curve-period estimate remain separate.

## 1. Exact hypotheses and normalization

Put

```math
\begin{aligned}
 K&=\mathrm{SL}_2(\mathbb Z_2),\qquad
 H_j=\ker(K\longrightarrow\mathrm{SL}_2(\mathbb Z/2^j)),
 \\ I_j&=K_0(2^j),\qquad
 w=\begin{pmatrix}0&-1\\1&0\end{pmatrix},
 \\ n(t)&=\begin{pmatrix}1&t\\0&1\end{pmatrix},\qquad
 \bar n(t)=\begin{pmatrix}1&0\\t&1\end{pmatrix}.
\end{aligned}
```

Let $`D`$ be a nondegenerate finite quadratic two-group with $`q(D)\subseteq2^{-a}\mathbb Z_2/\mathbb Z_2`$, where $`a\ge3`$, and write $`|D|=2^E`$. The exponent $`a`$ need not be minimal. Assume its standard unitary finite Weil action $`\rho`$ is honest on $`K`$. Its unit zero vector $`e=e_0`$ is assumed to have $`I_a`$-character $`\eta`$, where $`\eta`$ on diagonal units is real quadratic, possibly trivial, of conductor dividing eight. These are the same explicit honest-action hypotheses as DT; an individually odd metaplectic factor is not included.

Use first-slot-linear Hermitian products and probability Haar on every compact subgroup when its coefficient operator is considered. The normalized generators give

```math
\begin{aligned}
 \rho(n(t))e_x&=\psi(tq(x))e_x,\qquad t\in\mathbb Z_2,
 \\ \rho(w)e&=\gamma_D\,2^{-E/2}\sum_{x\in D}e_x,
 \qquad \gamma_D^8=1,
 \\ \langle\rho(\bar n(t))e,e\rangle
 &=2^{-E}\sum_{x\in D}\psi(-tq(x)).
\end{aligned}
\tag{DL1}
```

Here $`\psi`$ has conductor $`\mathbb Z_2`$; identifying its values on $`2^{-6}\mathbb Z_2/\mathbb Z_2`$ with powers of $`\zeta_{64}`$ fixes an embedding in $`\mathbb C`$. The eighth-root assertion is the ordinary local Weil-index fact, not an arithmetic claim about the rank: [Kudla, *Notes on the Local Theta Correspondence* (1996)](https://www.math.utoronto.ca/skudla/castle.pdf), printed page 13 and I.4 Lemma 4.1 on page 17. The generator conventions are those of the [even-rank scaling calculation](consecutive-depth-rallis-gap.md#2-exact-even-rank-scaling); see Kudla II.4, pages 38--39.

For any unitary $`K`$-representation $`R`$, define

```math
\mathcal G_D(R)
 =\int_K\langle\rho(k)e,e\rangle R(k)\,dk.
\tag{DL2}
```

Compact averaging makes this positive. We will prove that all its positive eigenvalues contributed by constituents trivial on $`H_6`$ are at least

```math
2^{-32768a}.
\tag{DL3}
```

Every matching source multiplicity is retained. As usual for a finite coefficient representation, the possible positive eigenvalues form a finite set even when $`R`$ has infinite multiplicity.

## 2. The fixed low quotient is multiplicity-free

Let $`F_6=\mathrm{Ind}_{I_6}^K\eta`$ with unit coset basis. Its dimension is

```math
N_6=[K:I_6]=3\cdot2^5=96.
\tag{DL4}
```

We need no classification or count of its irreducibles. Every $`I_6`$ double coset has a representative $`w`$ or $`\bar n(z)`$, including $`z=0`$. Indeed the right-projective charts have representatives $`n(s)w`$, $`s\bmod64`$, and $`\bar n(z)`$, $`z\in2\mathbb Z_2/64\mathbb Z_2`$; left upper unipotents reduce the first chart to $`w`$.

The anti-involution

```math
\theta\begin{pmatrix}\alpha&\beta\\\gamma&\delta\end{pmatrix}
 =\begin{pmatrix}\delta&\beta\\\gamma&\alpha\end{pmatrix}
```

preserves $`I_6`$ and its character, because $`\alpha\delta\equiv1\bmod64`$ there and $`\eta(u^{-1})=\eta(u)`$. It fixes the displayed representatives. Thus every supported $`\eta`$-biequivariant double-coset function is fixed by $`\theta`$. A double coset failing character compatibility supports only the zero function. Reversal of convolution therefore makes the entire Hecke algebra commutative. Finite unitary decomposition and Frobenius reciprocity give

```math
F_6\text{ is multiplicity-free},\qquad
\dim \tau^{I_6,\eta}\le1
\quad\text{for every irreducible }K\text{-type }\tau.
\tag{DL5}
```

Set $`v=P_{H_6}e`$, with probability averaging. If $`a\ge6`$, then $`I_6=H_6I_a`$; if $`a\le6`$, then $`e`$ is already fixed by $`H_6`$ and has the $`I_6`$-character. In either case $`v`$ is an $`I_6`$-character vector, and its cyclic span is a quotient of $`F_6`$. A constituent of the original cyclic module has nonzero $`H_6`$-invariants exactly when all of it is $`H_6`$-trivial, since $`H_6`$ is normal. Projection to $`v`$ thus retains exactly the original low-type components, with their original squared weights.

## 3. Exact coefficients of the projected vector

For $`r\bmod64`$, put

```math
p_r=\Pr_{x\in D}[q(x)=r/64\text{ in }\mathbb Q_2/\mathbb Z_2],
\qquad B=\sum_{r\bmod64}p_r.
\tag{DL6}
```

Gauss decomposition in $`H_6`$ writes an element as a lower unipotent with parameter uniformly distributed in $`64\mathbb Z_2`$, a diagonal unit congruent to one modulo 64, and an upper unipotent. The last two factors fix $`e`$. The Gauss coordinates preserve product Haar up to a constant, removed by probability normalization. Since $`H_6`$ is normal, its projection commutes with $`K`$. Applying DL1 and averaging the lower parameter gives

```math
\|v\|^2=B,\qquad
\phi_v(\bar n(z))
 :=\langle\rho(\bar n(z))v,v\rangle
 =\sum_{r\bmod64}p_r\zeta_{64}^{-zr}
\quad(z\in\mathbb Z_2).
\tag{DL7}
```

In particular $`B>0`$, since $`q(x)=0`$ is represented. The [DP finite quadratic-fiber lemma](dyadic-quadratic-fiber-bound.md#5-finite-quadratic-two-groups-and-the-remaining-weight-problem) gives $`B\ge2^{-3a}`$, and every positive individual $`p_r`$ is at least $`2^{-3a}`$.

There is also an exact long-cell coefficient, with no averaging loss:

```math
z_0:=\phi_v(w)=\gamma_D\,2^{-E/2}.
\tag{DL8}
```

To verify it, write $`h=(\begin{smallmatrix}\alpha&\beta\\\gamma&\delta\end{smallmatrix})\in H_6`$. The lower-left entry of $`wh`$ is $`\alpha\equiv1\bmod64`$. For any matrix $`g=(\begin{smallmatrix}A&B'\\c&D'\end{smallmatrix})`$ with $`c`$ a unit, the exact Bruhat factorization is

```math
g=n(A/c)\begin{pmatrix}c^{-1}&0\\0&c\end{pmatrix}
       w n(D'/c).
```

The outer upper factors fix $`e`$, while the diagonal zero-line scalar is $`\eta(c^{-1})`$. For $`g=wh`$ it is one. Hence $`\langle\rho(wh)e,e\rangle=\gamma_D2^{-E/2}`$ for every $`h\in H_6`$. Normality and idempotence of $`P_{H_6}`$ prove DL8.

The vector $`v`$ is fixed by all integral upper unipotents. Consequently $`\phi_v(n(s)w)=z_0`$, and on the full unit-lower-left cell its modulus is $`|z_0|`$; the remaining right $`I_6`$ character is a sign. All coefficients $`\phi_v(k)`$, $`k\in K`$, therefore belong to the fixed field $`\mathbb Q(\zeta_{64})`$: each is, up to a sign, either the Fourier sum in DL7 or the number in DL8.

## 4. A probability lower bound on an Iwahori coefficient

Consider $`I_1=K_0(2)`$ and define its probability coefficient operator

```math
\mathcal A_1(R)=\int_{I_1}\phi_v(g)R(g)\,dg,\qquad
\mathcal A_K(R)=\int_K\phi_v(g)R(g)\,dg.
\tag{DL9}
```

The right cosets of $`I_6`$ in $`I_1`$ are represented by
$`\bar n(2u)`$, $`u\bmod32`$. The orbit synthesis map sending the unit coset vector to $`\rho(\bar n(2u))v`$ has a circulant Gram. By DL7 its eigenvalues are

```math
32(p_r+p_{r+32}),\qquad r\bmod32.
```

The [orbit-Gram/Schmidt lemma IA1](interior-anchor-rallis-gap.md#1-a-coefficient-spectrum-lemma-for-a-finite-orbit) divides these eigenvalues by the index 32. Although $`v`$ is not necessarily a unit vector, that lemma applies unchanged by homogeneity, or by normalizing $`v`$ and multiplying both operators by $`B`$. Thus every possible positive eigenvalue of $`\mathcal A_1`$ is at least

```math
\delta:=2^{-3a}.
\tag{DL10}
```

We also have the exact positive comparison

```math
0\le\mathcal A_K(R)\le\mathcal A_1(R).
\tag{DL11}
```

Indeed, for $`J_v:u\mapsto u\otimes v`$, these are $`J_v^*P_KJ_v`$ and $`J_v^*P_{I_1}J_v`$ in the matching tensor convention; $`P_K\le P_{I_1}`$. This uses neither unit length of $`v`$ nor an extension of $`\eta`$ to $`I_1`$.

Both operators are supported on the $`I_6`$-character subspace. On each irreducible $`K`$-type this subspace has dimension at most one by DL5; on arbitrary copies the same scalar operator is repeated. Write $`\lambda,\beta`$ for their respective scalars on such a line. They are nonnegative, $`\lambda\le\beta`$, and $`\beta>0`$ implies $`\beta\ge\delta`$. In particular a zero $`\beta`$ cannot produce a small new positive $`\lambda`$.

## 5. Large discriminant cardinality: direct comparison

The subgroup $`I_1`$ has probability mass $`1/3`$ inside $`K`$. Its complement, of mass $`2/3`$, is exactly the unit-lower-left cell. Hence DL8 gives

```math
\left\|\mathcal A_K-\frac13\mathcal A_1\right\|
\le\frac23\,2^{-E/2}.
\tag{DL12}
```

If $`E>6a+4`$, then $`2^{-E/2}<\delta/4`$. For every line with $`\lambda>0`$, DL11 forces $`\beta\ge\delta`$, and DL12 gives

```math
\lambda\ge\frac{\delta}{3}-\frac23\,2^{-E/2}
>\frac{\delta}{6}.
\tag{DL13}
```

The exact zero space remains unrestricted. This case uses cardinality only to make one explicit long-cell coefficient small.

## 6. Bounded cardinality exponent: a fixed cyclotomic Gram

Suppose now $`E\le6a+4`$. Choose the 96 right-coset representatives $`g_i`$ for $`K/I_6`$, with the unit induced basis and compatible $`\eta`$ phases. Let $`T:F_6\to\mathrm{span}\rho(K)v`$ send $`\delta_i`$ to $`\rho(g_i)v`$. The matrix

```math
M=\frac1{96}T^*T
\tag{DL14}
```

is an orbit Gram, not a matrix obtained by an additional subgroup average. IA1 states exactly that its nonzero eigenvalues are the possible positive values of $`\mathcal A_K(R)`$. With column-vector matrices and first-slot-linear products its entries are exactly $`M_{ij}=\langle\rho(g_j)v,\rho(g_i)v\rangle/96=\phi_v(g_i^{-1}g_j)/96`$.

All entries lie in $`F_0=\mathbb Q(\zeta_{64})`$, of degree 32. Set

```math
D_0=96\cdot2^E.
\tag{DL15}
```

Every entry of $`D_0M`$ is an algebraic integer. For a lower-chart entry this follows from $`2^Ep_r\in\mathbb Z`$ in DL7. For a long-chart entry it follows from
$`2^Ez_0=\gamma_D2^{E/2}`$, since $`\gamma_D\in\mu_8`$ and $`\sqrt2`$ are algebraic integers in $`F_0`$. The character signs do not change integrality.

For every embedding $`\sigma:F_0\to\mathbb C`$, every row of $`\sigma(M)`$ has absolute row sum at most one. A conjugate lower-chart coefficient is a Fourier sum with the same nonnegative rational numbers $`p_r`$, so its modulus is at most $`B\le1`$. A conjugate long-chart coefficient has modulus exactly $`2^{-E/2}\le1`$, including when $`E`$ is odd. Every entry has the divisor 96 and each row has 96 entries. Thus every eigenvalue of every conjugate matrix has modulus at most one.

If $`\lambda\ne0`$ is an eigenvalue of $`M`$, then $`D_0\lambda`$ is an algebraic integer of degree at most

```math
96[F_0:\mathbb Q]=3072.
```

Every conjugate of $`\lambda`$ is an eigenvalue of one of the conjugate matrices, and hence has modulus at most one. The nonzero integral norm of $`D_0\lambda`$ has absolute value at least one. Bounding all factors except the chosen positive $`\lambda`$ therefore proves

```math
\lambda\ge D_0^{-3072}
 \ge2^{-3072(E+7)}
 \ge2^{-32768a}.
\tag{DL16}
```

For the last step, $`E\le6a+4`$ and $`a\ge3`$ give
$`3072(E+7)\le3072(6a+11)\le32768a`$. This is an explicit algebraic-height argument in a fixed 96-dimensional matrix and a fixed field; finite dimensionality by itself would not supply the bound.

## 7. Consequence and exact remaining scope

The bound in DL13 is stronger than $`2^{-32768a}`$ for $`a\ge3`$, so the two cases prove DL3 for every low type. All low weights are the original zero-vector weights by Section 2.

The [deep-type proof DT](dyadic-deep-compact-types.md#3-actual-zero-vector-weights) gives a lower bound $`2^{-4a-1}`$ for every positive coefficient eigenvalue coming from a type of depth at least seven. Combining the two disjoint type ranges proves, under exactly the honest integral hypotheses of Section 1,

```math
\mathrm{spec}(\mathcal G_D(R))
\subseteq\{0\}\cup[2^{-32768a},\infty)
\quad\text{for every unitary }K\text{-source }R.
\tag{DL17}
```

Every absent type, original zero eigenvalue and arbitrary source multiplicity is retained. Taking $`a=\max(3,a_{\mathrm{level}})`$ allows modules of smaller level. A trivial module also has the elementary projection description directly.

This is a compact statement. The [DA rank-nine extraction](dyadic-rallis-anchor.md#1-extracting-an-even-rank-eight-summand) supplies an even rank-eight anchor and compares an original dyadic scalar Rallis operator to a compact Gram, but an interior anchor can leave a mixture of integral and Fourier-transformed pieces. Those pieces can each be odd and genuine even when their tensor product is honest. DL17 itself assumes an honest action. The [separate cover proof](genuine-dyadic-compact-gap.md) extends it and the mixed-vector comparison to genuine integral factors; the [odd-indicator proof](complete-dyadic-rallis-gap.md) then gives the original dyadic Rallis gap in maximal-trace even rank at least 66. The global determinant cost and curve-source bound remain.

## Written-proof and source record

The author wrote and reread the complete exact-coefficient, Iwahori, low-type, positivity and fixed-field argument. The actual Kudla PDF was read at printed pages 13 and 17 for the eighth-root assertion, in addition to the previously checked generator conventions at pages 38--39. DP and IA1 are the separately reviewed probability and orbit-Gram inputs; DT is used only for DL17. The coordinating and three-flow researchers independently read and passed the complete actual DL1--DL17 proof. Both also read the actual Kudla eighth-root passages. They checked the projected coefficients, probability comparison, zero-space guard, fixed-field denominator and conjugate bounds, and the exact honest integral scope.

The coordinating and three-flow researchers also independently read and passed the complete saved proof and its navigation changes. Exact saved-file hashes and all local dependency targets were checked. No numerical experiment or formal verification is claimed.
