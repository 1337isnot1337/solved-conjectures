# Németh–Seberry–Shu conjecture

For a prime $`p`$, let $`V(p)`$ be the number of distinct values of $`\mathop{\mathrm{per}}(C)`$ over all $`p\times p`$ binary circulant matrices $`C`$. Németh, Seberry and Shu conjectured that $`V(p)=O(p)`$ ([original paper, p. 171](https://documents.uow.edu.au/~jennie/WEBPDF/071_1979.pdf#page=1); Conjecture 27 in the [Cheon–Wanless survey](https://users.monash.edu.au/~iwanless/papers/permsurveyLAA.pdf)).

**Theorem.** There are an absolute constant $`c>0`$ and a threshold $`N`$ such that $`V(p)\ge cp^2`$ for every prime $`p\ge N`$. Hence $`V(p)/p\to\infty`$ along the primes, and the conjecture is false.

Lean checks every step of this proof. The table at the end names the Lean theorem for each step, and [FORMALIZATION.md](FORMALIZATION.md) records the receipt. The proof uses row sums close to $`p`$, where the permanent estimate follows from a finite rook expansion. The [original written disproof](../../docs/nss/original-disproof.md) cites the McCullagh–Divoux–Wang permanent asymptotic for row sums between $`p/3`$ and $`2p/3`$. The [written quadratic refinement](../../docs/nss/quadratic-refinement.md) proves linearly many values for every row sum in that range. Lean also verifies this per-row bound for sufficiently large prime orders via [`dense_permanent_families`](../../lean/Conjectures/NemethSeberryShuCoreInjection.lean); see the [middle-density theorem and replay receipt](FORMALIZATION.md#middle-density-per-row-theorem).

## Setup

Fix an odd prime $`p`$ and $`S\subseteq\mathbb Z/p\mathbb Z`$ with $`|S|=k\ge1`$. Let $`C=C_p(S)`$ have entries $`C_{ij}=\mathbf 1_{\{j-i\in S\}}`$. Every binary circulant of order $`p`$ has this form. Reversing the orientation replaces $`S`$ by $`-S`$, so it does not change $`V(p)`$. Put $`\rho=k/p`$ and $`D=C/k`$, let $`J`$ be the matrix with every entry $`1/p`$, and let $`B=D-J`$. The normalized permanent and the determinant factor are

```math
P(S)=\frac{p^p}{p!}\mathop{\mathrm{per}}(D)=\frac{p^p}{p!\,k^p}\mathop{\mathrm{per}}(C),
\qquad
\Delta(S)=\det(I-B^TB)^{-1/2}.
```

Let $`\zeta=e^{2\pi i/p}`$, $`\lambda_0=0`$ and $`\lambda_\ell=k^{-1}\sum_{s\in S}\zeta^{\ell s}`$ for $`\ell\ne0`$. Then $`\lambda_{-\ell}=\overline{\lambda_\ell}`$, and Fourier inversion gives

```math
B_{ij}=\frac1p\sum_{\ell\ne0}\lambda_\ell\,\zeta^{\ell(i-j)}.
```

The characters diagonalize $`B`$ with eigenvalues $`\lambda_\ell`$, so $`B^TB`$ has eigenvalues $`|\lambda_\ell|^2`$. With Parseval's identity this gives

```math
\sum_{\ell\ne0}|\lambda_\ell|^2=\rho^{-1}-1,
\qquad
\det(I-B^TB)=\prod_{\ell\ne0}\bigl(1-|\lambda_\ell|^2\bigr).
```

Write $`K_p`$ for the set of integers $`k`$ with

```math
1-\frac1{8192}\le\frac kp\le1-\frac1{16384}.
```

For $`p\ge65536`$ it contains at least $`p/32768`$ integers. Let $`\varepsilon=1/4096`$ and $`\eta=1/64`$, so that $`\varepsilon=\eta^2`$.

## 1. Near-full rows

**Lemma 1.** Let $`|S|=k\in K_p`$. Every entry of $`B`$ is $`1/k-1/p`$ or $`-1/p`$, so $`|B_{ij}|\le1/p`$. Every row and column of $`B`$ sums to zero. Every absolute row or column sum of $`B`$ equals $`2(1-\rho)\le\varepsilon`$. Finally $`|\lambda_\ell|\le2(1-\rho)\le\varepsilon`$ for every $`\ell`$; the proof uses only the consequence $`|\lambda_\ell|\le1/2`$.

*Proof.* The entry bound uses $`k\ge p/2`$. A row of $`B`$ has $`k`$ entries $`1/k-1/p`$ and $`p-k`$ entries $`-1/p`$, so it sums to zero and its absolute sum is $`2(1-k/p)`$; columns are the same. For $`\ell\ne0`$ the full character sum vanishes, so $`|\lambda_\ell|=k^{-1}\bigl|\sum_{s\notin S}\zeta^{\ell s}\bigr|\le(1-\rho)/\rho\le2(1-\rho)`$. $`\square`$

## 2. The rook expansion

For $`m\ge0`$, the rook coefficient

```math
r_m=\frac1{m!}\sum_{\substack{x,y:[m]\to\mathbb Z/p\mathbb Z\\x,y\ \mathrm{injective}}}\ \prod_{t=1}^mB_{x(t),y(t)}
```

is the sum, over placements of $`m`$ nonattacking rooks, of the product of the covered entries of $`B`$. In $`\mathop{\mathrm{per}}(J+B)`$, choose the entries taken from $`B`$. A placement of $`m`$ rooks extends to $`(p-m)!`$ permutations, and the other entries contribute $`p^{-(p-m)}`$. Therefore

```math
P(S)=\sum_{m=0}^pw_{p,m}r_m,\qquad w_{p,m}=\frac{p^m(p-m)!}{p!}.
```

The matrix with entries $`\mathbf 1_{\{x(s)=x(t)\}}`$ has determinant one if $`x`$ is injective and zero otherwise. Its expansion is the signed sum over permutations $`\sigma`$ with $`x\circ\sigma=x`$. Doing the same for $`y`$ with a permutation $`\tau`$ gives

```math
r_m=\frac1{m!}\sum_{\sigma,\tau\in S_m}\mathop{\mathrm{sgn}}(\sigma)\mathop{\mathrm{sgn}}(\tau)H(\sigma,\tau),
\qquad
H(\sigma,\tau)=\sum_{\substack{x\circ\sigma=x\\y\circ\tau=y}}\ \prod_{t=1}^mB_{x(t),y(t)},
```

where $`x`$ and $`y`$ now range over all maps $`[m]\to\mathbb Z/p\mathbb Z`$. If $`\sigma`$ fixes $`t`$, the label $`x(t)`$ occurs only in the factor $`B_{x(t),y(t)}`$. Summing over it gives a column sum of $`B`$, which is zero. A fixed point of $`\tau`$ gives a row sum in the same way. Only pairs of derangements contribute.

## 3. Bounds on the rook coefficients

Let $`\sigma`$ and $`\tau`$ be derangements with $`a`$ and $`b`$ cycles, and put $`d=m-a-b`$. Every cycle has length at least two, so $`d\ge0`$. The maps $`x`$ and $`y`$ are constant on cycles, so they have $`a`$ and $`b`$ free labels. Fix the labels of $`x`$. For each cycle of $`\tau`$, bound one of its factors by the absolute row sum when summing over that cycle's label, and bound every other factor by $`1/p`$. Summing over the $`p^a`$ choices for $`x`$ gives $`|H(\sigma,\tau)|\le p^{-d}\varepsilon^b`$. Exchanging the roles of the labels gives $`p^{-d}\varepsilon^a`$, so

```math
|H(\sigma,\tau)|\le p^{-d}\eta^{a+b}.
```

Let $`T(m,a)`$ be the number of derangements of $`[m]`$ with $`a`$ cycles. Ordering the cycles and fixing their lengths $`j_1,\ldots,j_a\ge2`$ gives $`m!/\prod_ij_i`$ ordered cycle lists. Dividing by $`a!`$, bounding each $`1/j_i`$ by $`1/2`$ and counting at most $`2^m`$ compositions gives $`T(m,a)\le2^{m-a}m!/a!`$. Since $`(a+b)!/(a!\,b!)\le2^{a+b}`$ and $`m!/(a+b)!\le m^d`$,

```math
\frac{T(m,a)\,T(m,b)}{m!}\le4^mm^d.
```

The pairs with cycle numbers $`(a,b)`$ therefore contribute at most $`4^m(m/p)^d\eta^{m-d}`$ to $`|r_m|`$.

Let $`b_m`$ be the part of $`r_m`$ with $`d=0`$, so $`b_0=1`$. The condition $`d=0`$ forces $`a=b=m/2`$, so $`\sigma`$ and $`\tau`$ are fixed-point-free involutions. Hence $`b_m=0`$ for odd $`m`$, all signs are $`+1`$ in even degree, and $`|b_m|\le4^m\eta^m=16^{-m}`$. If $`m\le p/64`$ and $`d\ge1`$, using $`m/p\le\eta`$ on $`d-1`$ factors bounds the contribution by $`64(m/p)16^{-m}`$. There are at most $`(m+1)^2`$ pairs $`(a,b)`$, so

```math
|r_m-b_m|\le(m+1)^2\,\frac{64m}p\,16^{-m}\qquad(m\le p/64).
```

## 4. The pairing terms

Let $`\sigma`$ and $`\tau`$ be fixed-point-free involutions of $`[2r]`$. Expand every factor of $`H(\sigma,\tau)`$ by Fourier inversion, assigning a nonzero frequency $`\ell_t`$ to each position $`t`$. Summing over the common row label of a pair $`\{t,\sigma(t)\}`$ gives $`p`$ if $`\ell_{\sigma(t)}=-\ell_t`$ and zero otherwise. The pairs of $`\tau`$ and the column labels behave the same way. The $`2r`$ factors of $`p`$ cancel the $`p^{-2r}`$ from the expansion, so

```math
H(\sigma,\tau)=\sum_{\substack{\ell:[2r]\to\mathbb Z/p\mathbb Z\setminus\{0\}\\ \ell\circ\sigma=-\ell,\ \ell\circ\tau=-\ell}}\ \prod_{t=1}^{2r}\lambda_{\ell_t}.
```

Since $`p`$ is odd, the nonzero frequencies split into $`(p-1)/2`$ classes $`c=\{\ell,-\ell\}`$; write $`|\lambda_c|`$ for their common modulus. Exchange the sums. For a frequency assignment, a compatible involution matches each frequency with its negative. One exists only if each class $`c`$ has the same number $`r_c`$ of labels of each sign, and then there are $`\prod_cr_c!`$ of them, for $`\sigma`$ and for $`\tau`$ independently. The product of the $`\lambda_{\ell_t}`$ is $`\prod_c|\lambda_c|^{2r_c}`$. For given multiplicities $`(r_c)`$ with $`\sum_cr_c=r`$ there are $`(2r)!/\prod_c(r_c!)^2`$ assignments. The factorials cancel, and

```math
b_{2r}=\sum_{\substack{r_c\ge0\\\sum_cr_c=r}}\ \prod_c|\lambda_c|^{2r_c}.
```

The Lean proof fixes one pairing first and counts the second by permutations inside the frequency classes, which gives the same identity. Every $`|\lambda_c|\lt1`$. Summing the geometric series, and pairing conjugate frequencies in the determinant, gives

```math
\sum_{m\ge0}b_m=\prod_c\bigl(1-|\lambda_c|^2\bigr)^{-1}=\det(I-B^TB)^{-1/2}=\Delta(S).
```

Each factor is at least one, so $`\Delta(S)\ge1`$.

## 5. The permanent estimate

**Proposition 2.** There is an absolute constant $`C_0`$ such that $`|P(S)-\Delta(S)|\le C_0/p`$ for every prime $`p\ge3`$ and every $`S`$ with $`|S|\in K_p`$.

*Proof.* Split the degrees at $`p/64`$.

For $`m\le p/64`$, the weight $`w_{p,m}=\prod_{j\lt m}p/(p-j)`$ is a product of factors in $`[1,2]`$, and $`p/(p-j)-1\le2j/p`$. Telescoping gives $`0\le w_{p,m}-1\le(2m^2/p)2^m`$. Write $`w_{p,m}r_m-b_m=w_{p,m}(r_m-b_m)+(w_{p,m}-1)b_m`$ and apply Section 3:

```math
|w_{p,m}r_m-b_m|\le\frac{66(m+1)^4}{p}\,8^{-m}\qquad(m\le p/64).
```

These bounds sum to $`O(1/p)`$.

For $`p/64\lt m\le p`$, choose the rows of a rook placement and bound the sum over its columns by the absolute row sums. This gives $`|r_m|\le\binom pm\varepsilon^m`$. Using $`m^m/m!\le e^m\lt4^m`$,

```math
|w_{p,m}r_m|\le\frac{(p\varepsilon)^m}{m!}\le\left(\frac{4p\varepsilon}m\right)^m\le16^{-m}.
```

Also $`|b_m|\le16^{-m}`$ in every degree. Since $`64m/p\ge1`$ beyond $`p/64`$, each of the two tails is at most $`(64/p)\sum_mm16^{-m}\lt64/p`$. There are no rook placements beyond degree $`p`$, so

```math
P(S)-\Delta(S)=\sum_{m\le p/64}\bigl(w_{p,m}r_m-b_m\bigr)+\sum_{p/64\lt m\le p}w_{p,m}r_m-\sum_{m>p/64}b_m=O(1/p)
```

uniformly in $`S`$. $`\square`$

Since $`\Delta(S)\ge1`$, both $`P(S)`$ and $`\Delta(S)`$ are at least $`1/2`$ once $`p\ge2C_0`$, and the logarithm is 2-Lipschitz there. So there are constants $`D_0`$ and $`N_0`$ with

```math
|\log P(S)-\log\Delta(S)|\le\frac{D_0}p\qquad(p\ge N_0,\ |S|\in K_p).
```

## 6. Two separated supports in each row

Put $`h(x)=-\log(1-x)-x=\sum_{n\ge2}x^n/n`$. Lemma 1 gives $`|\lambda_\ell|^2\le1/4`$. Taking logarithms in the determinant formula and using Parseval's identity,

```math
\log\Delta(S)=\frac12\bigl(\rho^{-1}-1\bigr)+\frac12\sum_{\ell\ne0}h\bigl(|\lambda_\ell|^2\bigr).
```

Fix $`k\in K_p`$ and an amplitude $`a\in\{a_0,a_1\}`$, where $`a_0=1/262144`$ and $`a_1=1/131072=2a_0`$. Include each residue $`s`$ independently with probability $`\rho+2a\cos(2\pi s/p)`$, which lies in $`(0,1)`$. The expected Fourier coefficients $`\sum_s\Pr(s\in S)\zeta^{\ell s}`$ are $`k`$ at $`\ell=0`$, $`pa`$ at $`\ell=\pm1`$, and zero elsewhere. Hoeffding's inequality for the real and imaginary parts, with a union bound over the $`2p`$ real modes, gives a realization whose coefficients are all within $`2\sqrt{p\log p}`$ of these means. The size is the zeroth coefficient. So at most $`2\sqrt{p\log p}`$ insertions or deletions make it exactly $`k`$, and each changes every coefficient by at most one. The resulting support $`S_a`$ has $`|S_a|=k`$. Dividing by $`k\ge p/3`$,

```math
\bigl|\lambda_{\pm1}-a/\rho\bigr|\le12\sqrt{\log p/p},\qquad
|\lambda_\ell|\le12\sqrt{\log p/p}\quad(\ell\ne0,\pm1).
```

The modes $`\pm1`$ contribute $`h(|\lambda_1|^2)`$. This is within $`O(\sqrt{\log p/p})`$ of $`h((a/\rho)^2)`$, because $`h`$ is Lipschitz on $`[0,1/4]`$. For the other modes, $`0\le h(x)\le x^2`$ on $`[0,1/2]`$, so their sum is at most $`\max_\ell|\lambda_\ell|^2\cdot(\rho^{-1}-1)=O(\log p/p)`$. Uniformly in $`k\in K_p`$,

```math
\log\Delta(S_a)=\Phi(\rho,a)+o(1),\qquad
\Phi(\rho,a)=\tfrac12\bigl(\rho^{-1}-1\bigr)+h\bigl((a/\rho)^2\bigr).
```

For $`0\le x\le y\lt1`$, $`h'(t)=t/(1-t)\ge x`$ on $`[x,y]`$, so $`h(y)-h(x)\ge x(y-x)`$. With $`x=(a_0/\rho)^2`$ and $`y=(a_1/\rho)^2=4x`$,

```math
\Phi(\rho,a_1)-\Phi(\rho,a_0)\ge3x^2=\frac{3a_0^4}{\rho^4}\ge3a_0^4=:g.
```

So for every sufficiently large prime $`p`$ and every $`k\in K_p`$ there are supports $`S_k`$ and $`T_k`$ of size $`k`$ with $`\log\Delta(T_k)-\log\Delta(S_k)\ge g/2`$.

## 7. Linearly many values in each row

Let $`|S|=k\in K_p`$ and $`T=(S\setminus\{u\})\cup\{v\}`$ with $`u\in S`$ and $`v\notin S`$. Each $`\lambda_\ell`$ changes by at most $`2/k`$. Write $`x_\ell=|\lambda_\ell(S)|^2`$ and $`y_\ell=|\lambda_\ell(T)|^2`$. Both lie in $`[0,1/4]`$. The two moduli sum to at most one, so $`|x_\ell-y_\ell|\le2/k`$. Since $`h'(t)\le2t`$ on $`[0,1/4]`$, $`|h(x_\ell)-h(y_\ell)|\le2\max(x_\ell,y_\ell)|x_\ell-y_\ell|`$. The Parseval term is the same for $`S`$ and $`T`$, so

```math
|\log\Delta(S)-\log\Delta(T)|\le\frac2k\sum_{\ell}\bigl(x_\ell+y_\ell\bigr)=\frac4k\left(\frac pk-1\right)\le\frac{24}p,
```

using $`p\le3k`$ in the last step. By Section 5, one exchange changes $`\log P`$ by at most $`L/p`$, where $`L=24+2D_0`$. The gap of Section 6 becomes $`\log P(T_k)-\log P(S_k)\ge g/2-2D_0/p\ge g/4`$ for large $`p`$.

Go from $`S_k`$ to $`T_k`$ by repeatedly exchanging an element outside $`T_k`$ for an element of $`T_k`$. For each threshold $`t`$ between the endpoint values, the first support on this path with $`\log P\ge t`$ has $`\log P\in[t,t+L/p]`$. Thresholds $`2L/p`$ apart therefore give distinct values. Fix an integer $`W\ge8L/g`$. Since $`\lfloor p/W\rfloor\cdot2L/p\le2L/W\le g/4`$, this gives $`\lfloor p/W\rfloor`$ supports of size $`k`$ with distinct values of $`\log P`$. For fixed $`k`$, $`P(S)`$ is a fixed positive multiple of $`\mathop{\mathrm{per}}(C_p(S))`$, so these supports have distinct permanents.

## 8. Counting across rows

The permanent of $`C_p(S)`$ counts the permutations $`\pi`$ of $`\mathbb Z/p\mathbb Z`$ with $`\pi(i)-i\in S`$ for all $`i`$. Conjugation by translations preserves this set, and its orbits have size one or $`p`$. A fixed permutation commutes with $`i\mapsto i+1`$, so it is a translation by an element of $`S`$. Hence $`\mathop{\mathrm{per}}(C_p(S))\equiv|S|\pmod p`$, the binary case of [Brualdi–Newman, Theorem 3.2](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn3p159_A1b.pdf). Distinct $`k\in K_p`$ lie in $`[0,p)`$, so they are distinct residues modulo $`p`$. The families of Section 7 for different rows therefore share no value. For every sufficiently large prime $`p`$, in particular $`p\ge\max(65536,W)`$,

```math
V(p)\ge\left\lfloor\frac pW\right\rfloor\,|K_p|\ge\frac p{2W}\cdot\frac p{32768}=\frac{p^2}{65536\,W}.
```

This proves the theorem with $`c=1/(65536W)`$. Then $`V(p)/p\ge cp\to\infty`$, so no bound $`V(p)\le Bp`$ holds for all large primes. $`\square`$

## Lean correspondence

All names are in the namespace `NemethSeberryShu`. In Lean, $`V(p)`$ is `primePermanentCount`, $`C_p(S)`$ is `binaryCirculant`, $`K_p`$ is `nearFullRowSums`, $`B`$ is `centeredCirculant`, $`\lambda_\ell`$ is `centeredFourier`, $`\log\Delta(S)`$ is `logDeterminantCorrection`, $`\log P(S)`$ is `normalizedLogPermanent`, $`r_m`$ is `rookCoefficient`, $`b_m`$ is `pairingRookCoefficient`, $`w_{p,m}`$ is `rookNormalization`, $`h`$ is `logModeCorrection` and $`\Phi`$ is `permanentLogProfile`.

| Step | Lean theorems | Modules |
| --- | --- | --- |
| Setup | `centeredCirculant_fourier_entry`, `centeredFourier_parseval`, `centeredCirculant_det`, `nearFullRowSums_card_lower` | [AlternativePairContraction](../../lean/Conjectures/NemethSeberryShuAlternativePairContraction.lean), [Profile](../../lean/Conjectures/NemethSeberryShuProfile.lean), [Determinant](../../lean/Conjectures/NemethSeberryShuDeterminant.lean), [NearFull](../../lean/Conjectures/NemethSeberryShuNearFull.lean) |
| 1. Near-full rows | `nearFullRowDensity`, `nearFull_circulant_entry_bound`, `centeredCirculant_sum_eq_zero`, `nearFull_circulant_absolute_sums`, `nearFull_centeredFourier_bound` | [NearFull](../../lean/Conjectures/NemethSeberryShuNearFull.lean) |
| 2. Rook expansion | `normalized_permanent_eq_sum_rookCoefficient`, `injective_rook_sum_eq_contractions`, `rookContraction_eq_zero_of_left_fixed`, `rookContraction_eq_zero_of_right_fixed` | [RookCoefficients](../../lean/Conjectures/NemethSeberryShuRookCoefficients.lean), [RookInclusionExclusion](../../lean/Conjectures/NemethSeberryShuRookInclusionExclusion.lean) |
| 3. Rook coefficient bounds | `abs_rookContraction_le`, `rookDerangementsByCycles_pair_card_div_le`, `rook_defect_term_le`, `abs_pairingRookCoefficient_le`, `abs_rookCoefficient_sub_pairing_le` | [RookContractionBound](../../lean/Conjectures/NemethSeberryShuRookContractionBound.lean), [RookCycleCount](../../lean/Conjectures/NemethSeberryShuRookCycleCount.lean), [RookRateBounds](../../lean/Conjectures/NemethSeberryShuRookRateBounds.lean), [RookComparison](../../lean/Conjectures/NemethSeberryShuRookComparison.lean) |
| 4. Pairing terms | `rookContraction_pairing_fourier`, `pairingRookCoefficient_odd`, `pairingRookCoefficient_even`, `centeredCirculant_det_eq_pairing_square`, `hasSum_pairingRookCoefficient` | [AlternativePairContraction](../../lean/Conjectures/NemethSeberryShuAlternativePairContraction.lean), [AlternativePairCoefficient](../../lean/Conjectures/NemethSeberryShuAlternativePairCoefficient.lean), [PairingGeometric](../../lean/Conjectures/NemethSeberryShuPairingGeometric.lean), [PairingGeometricSeries](../../lean/Conjectures/NemethSeberryShuPairingGeometricSeries.lean) |
| 5. Permanent estimate | `rookNormalization_bounds`, `abs_normalized_rook_error_le`, `normalized_rook_tail_le`, `normalized_permanent_sub_pairing_tsum_le`, `nearFull_permanentDeterminant_rate`, `nearFullLogPermanentDeterminantRate_of_prefactor` | [RookRateBounds](../../lean/Conjectures/NemethSeberryShuRookRateBounds.lean), [RookCoefficients](../../lean/Conjectures/NemethSeberryShuRookCoefficients.lean), [RookUniformEstimate](../../lean/Conjectures/NemethSeberryShuRookUniformEstimate.lean), [NemethSeberryShu](../../lean/Conjectures/NemethSeberryShu.lean), [NearFullCountingPrefactor](../../lean/Conjectures/NemethSeberryShuNearFullCountingPrefactor.lean) |
| 6. Separated supports | `logDeterminantCorrection_eq_sum_mode`, `exact_row_fourier_sampling_of_admissible`, `uniform_logDeterminant_profile_of_admissible`, `logModeCorrection_sub_lower`, `nearFull_logDeterminant_endpoints` | [SwapLipschitz](../../lean/Conjectures/NemethSeberryShuSwapLipschitz.lean), [FourierSampling](../../lean/Conjectures/NemethSeberryShuFourierSampling.lean), [AsymptoticReduction](../../lean/Conjectures/NemethSeberryShuAsymptoticReduction.lean), [Quadratic](../../lean/Conjectures/NemethSeberryShuQuadratic.lean), [NearFull](../../lean/Conjectures/NemethSeberryShuNearFull.lean) |
| 7. Values in each row | `centeredFourier_exchange_bound`, `logModeCorrection_lipschitz_weighted`, `logDeterminantCorrection_dense_exchange_bound`, `exchange_distinct_values_nat_div`, `nearFull_permanent_families` | [SwapLipschitz](../../lean/Conjectures/NemethSeberryShuSwapLipschitz.lean), [ExchangeCount](../../lean/Conjectures/NemethSeberryShuExchangeCount.lean), [NemethSeberryShu](../../lean/Conjectures/NemethSeberryShu.lean) |
| 8. Counting | `permanent_modEq_card`, `row_family_count`, `nearFull_permanent_count`, `quadratic_lower_bound`, `tendsto_permanentCount_div_prime`, `no_eventual_linear_bound` | [Congruence](../../lean/Conjectures/NemethSeberryShuCongruence.lean), [NemethSeberryShu](../../lean/Conjectures/NemethSeberryShu.lean) |
