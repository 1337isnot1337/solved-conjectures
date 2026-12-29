# The quaternary cyclic source as a rank-controlled local system

**Reviewed research, 2026-12-01.** This extends the [compact-frame local-system argument](orthogonal-orbit-local-system.md) to the actual normalized quaternary Salem construction. The geometric cost is the rank of the orthogonal orbit of one literal Schwartz function. No source-Gram dimension or new Rallis norm is inserted. Arithmetic base density and source energy remain separate.

## 1. Actual source, lattice and period

Retain [ST's cyclic source](spectral-trimming-and-cyclic-source.md#4-a-cyclic-source-with-an-exact-adjoint-preimage) and [NT's normalized lattice](diagonal-auxiliary-plane-optimization.md#8-a-canonical-fractional-ideal-at-three). The field $`F`$ has degree $`d`$, $`E/F`$ is Salem quadratic, and
```math
 I_3=\prod_{v\mid3}\mathfrak p_v^{-\lfloor v(3)/2\rfloor},
 \qquad R_3=3^dN(I_3)^2.
```
Put
```math
 \begin{aligned}
 L&=O_E\perp O_F\perp I_3,
 \\ K_0&=\mathop{\mathrm{Stab}}_{SO(W)(\mathbb A_f)}(\widehat L),
 \\ \Psi&=\phi_f\otimes1_{\widehat O_F}\otimes1_{\widehat I_3},
 \\ K_\Psi&=\{k\in K_0:\sigma(k)\Psi=\Psi\},
 \\ C&=\mathop{\mathrm{span}}\rho(SL_2(\widehat O_F))\Psi.
 \end{aligned}
 \tag{QL1}
```
These are literal self-dual Schwartz realizations. Any common nonzero normalization of $`\Psi`$ leaves all orbit ranks unchanged. The group $`K_0`$ is the full specified lattice stabilizer, not an asserted maximal compact or maximal quaternion-order subgroup. The orthogonal action $`\sigma`$ and modular Weil action $`\rho`$ commute. Thus $`K_\Psi`$ fixes all of $`C`$.

Let $`h\in P_CS_2`$, so $`P_Ch=h`$, using ST's physical weight-two source and evaluation-dual projection. Require $`T^*h=q`$, where
```math
 Tf=f\otimes\Theta_1\otimes\Theta_{3,I_3},\qquad q=Q_\Phi.
```
Such an $`h`$ exists: ST proves $`T^*q_\Psi=q`$ and $`q_\Psi=P_Cq_\Psi`$. Let $`\omega=\Omega_{\rm phys}(h)`$. It is a smooth closed scalar one-form at level $`K_\Psi`$, with
```math
 \int_\gamma\omega=2,\qquad
 \ell(\gamma)=L_*=\log\beta.
 \tag{QL2}
```
All source and target conventions are those of QA, NT and ST, including the classical-to-adelic factor two and the full special-orthogonal probability measure. Write $`N_\omega=\|\omega\|_{\rm prob}^2`$. The period makes $`\omega`$ nonzero. No change of source, local zeta matrix or Hilbert norm is implicit in the orbit construction.

## 2. A single-Schwartz quotient bounds the realized orbit rank

Let $`V_\Psi=\mathop{\mathrm{span}}\{\sigma(k)\Psi:k\in K_0\}`$ and $`r_\Psi=\dim V_\Psi`$. The compact orbit is finite because $`\Psi`$ has an open stabilizer in $`K_0`$. In particular,
```math
 r_\Psi\le I_\Psi:=[K_0:K_\Psi].
 \tag{QL3}
```
Write the [actual conjugate-source contraction](critical-ternary-rallis-interface.md#2-the-genuine-source-vector-contraction-and-spectral-blocks) in an orthonormal basis $`c_i`$ of $`C`$ as
```math
 w_h=\sum_i\overline{h_i}\otimes c_i.
```
Every $`c_i`$ is $`P_i\Psi`$ for some fixed finite linear combination $`P_i`$ of modular compact operators. Define on $`V_\Psi`$ the linear map
```math
 L_h(v)=\sum_i\overline{h_i}\otimes P_i v.
 \tag{QL4}
```
The operators $`P_i`$ act on the common Schwartz realization and commute with $`\sigma(K_0)`$. Consequently $`L_h`$ is $`K_0`$-equivariant and $`L_h(\Psi)=w_h`$. No uniqueness of the $`P_i`$ is needed: any fixed choices define this map and prove its image statement. Thus
```math
 L_h(V_\Psi)=\mathop{\mathrm{span}}
       \{(1\otimes\sigma(k))w_h:k\in K_0\}.
```
The theta map is linear on this conjugate-source tensor and is $`K_0`$-equivariant. Therefore
```math
 r_\omega:=\dim\mathop{\mathrm{span}}\{R(k)\omega:k\in K_0\}
 \le\dim\mathop{\mathrm{span}}K_0w_h
 \le r_\Psi\le I_\Psi.
 \tag{QL5}
```
This includes every automorphic multiplicity already present in $`h`$. No factor $`\dim C`$, rank of the source Gram, or norm of $`L_h`$ appears. The map bounds dimension, not energy.

Equivalently, [coordinate evaluation on the cyclic invariant source](cyclic-riesz-energy-frame.md#1-the-actual-cyclic-invariant-source) has an adjoint onto that actual source. Writing the invariant tensor as $`E^*u`$, compact averaging and theta covariance give $`\Omega(E^*u)=\Omega(u,\Psi/\|\Psi\|)`$ with fixed $`u`$. Both arguments give the same rank inequality and preserve the original product Haar; neither bounds the inverse evaluation norm.

## 3. Exact compact-frame normalization on the realized form space

Let $`V=\mathop{\mathrm{span}}K_0\omega`$ with its original probability inner product, $`e=\omega`$, $`r=r_\omega`$, and $`\tau`$ the unitary $`K_0`$ action. Products are linear in their first slot; $`K_0`$ Haar has mass one. Set
```math
 Sx=\int_{K_0}\langle x,\tau(k)e\rangle\tau(k)e\,dk,
 \qquad \|x\|_{\rm fr}^2=\langle S^{-1}x,x\rangle.
 \tag{QL6}
```
The positive operator $`S`$ commutes with $`\tau`$ and is invertible on $`V`$, since $`e`$ is cyclic there. Its invariant frame metric satisfies
```math
 \begin{aligned}
 \|e\|_{\rm fr}^2&=\mathop{\mathrm{tr}}(S^{-1}S)=r,
 \\ \|\lambda\|_{{\rm fr},*}^2
   &=\int_{K_0}|\lambda(\tau(k)e)|^2\,dk
 \end{aligned}
 \tag{QL7}
```
for every linear functional $`\lambda`$ on $`V`$. The second identity extends to cotangent-valued evaluation by summing in a real orthonormal coframe; there is no extra dimension-three factor.

Define the $`V^*`$-valued one-form by literal evaluation, $`\boldsymbol\omega(z)(v)=v(z)`$. For an $`F`$-rational $`g`$ with finite component in $`K_0`$, automorphy gives
```math
 (g_\infty^*\boldsymbol\omega)(z)(v)
       =\boldsymbol\omega(z)(\tau(g_f^{-1})v).
 \tag{QL8}
```
This is a flat unitary bundle on the actual $`K_0`$ quotient. Its image is finite: the normal core of $`K_\Psi`$ in $`K_0`$ fixes every orbit vector. Each coordinate form is closed, so $`\boldsymbol\omega`$ is covariantly closed. Pointwise QL7 and probability right invariance give the exact identities
```math
 \|\boldsymbol\omega\|_{{\rm fr},*}^2
     =\int_{K_0}|R(k)\omega|^2\,dk,
 \qquad \|\boldsymbol\omega\|_{\rm prob}^2=N_\omega.
 \tag{QL9}
```
The original scalar probability energy is not multiplied by $`r_\Psi`$ or the number of source coordinates. No eigenvalue estimate for $`S`$ or inverse-frame bound is required.

Let $`X_0`$ be the principal time-oriented hyperbolic three-orbifold at level $`K_0`$, with physical volume $`V_0`$ and full probability mass $`m_0`$. Put $`\mathcal V_0=V_0/m_0`$. Positivity of the other components gives
```math
 \|\boldsymbol\omega\|_{X_0,\mathrm{phys}}^2
       \le\mathcal V_0N_\omega.
 \tag{QL10}
```
The old marked density is $`\mathcal V_\Psi=I_\Psi\mathcal V_0`$. If the old principal component has generic geometric covering degree $`j`$ over $`X_0`$, its physical volume is $`jV_0`$ and its probability mass is $`(j/I_\Psi)m_0`$. This retains finite covers, orbifold weights and every adelic component; it does not identify genus volumes or assume orthogonal strong approximation.

## 4. The full axis normalizer at the larger level

Let $`\Gamma_0`$ be the $`F`$-rational group at $`K_0`$ preserving the primary negative-line component. [QG's block argument](quaternary-km-norm-and-volume.md#7-the-integral-rotational-kernel) uses lattice stability alone: an oriented-axis stabilizer is $`m_b\perp R`$, where $`b`$ is a primary-positive norm-one unit of $`O_E`$ and $`R`$ preserves $`O_F\perp I_3`$ for $`u^2+3v^2`$. Thus $`b=\beta^j`$. The auxiliary rotation group is
```math
 C_0=SO(u^2+3v^2,O_F\perp I_3),\qquad
 w_0=|C_0|=
 \begin{cases}
 2,&\sqrt3\notin F,
 \\ 4,&\sqrt3\in F.
 \end{cases}
 \tag{QL11}
```
The literal count is [NT11](diagonal-auxiliary-plane-optimization.md#12-the-changed-rotational-guard-and-the-remaining-target): $`R`$ has entries $`(a,-3b;b,a)`$, with integral $`a`$ and $`a^2+3b^2=1`$. All conjugates of $`a`$ have modulus at most one, so its nonzero integral norm forces $`a=\pm1`$ and $`b=0`$. If $`a=0`$, then $`b=\pm1/\sqrt3`$. These two additional rotations exist exactly when $`\sqrt3\in F`$, in which case $`I_3=(1/\sqrt3)O_F`$. Therefore
```math
 (\Gamma_0)_{\mathcal A,\mathrm{oriented}}
      =\beta^{\mathbb Z}\times C_0.
```
At $`K_0`$ an axis reverser must be retained. In fact $`(-\iota)`$ on $`E`$, together with $`\mathop{\mathrm{diag}}(-1,1)`$ on the auxiliary plane, preserves $`L`$, has total determinant one, preserves primary time and reverses the axis. Its square is the identity. Consequently
```math
 \nu=[(\Gamma_0)_{\mathcal A}:\beta^{\mathbb Z}]
       =2w_0\le8.
 \tag{QL12}
```
Any reverser differs from this one by an oriented-axis element, so this count is exact. An intermediate compact containing $`K_\Psi`$ would have a possibly smaller normalizer degree, at most eight. There is no winding factor: the translation part is precisely $`\beta^{\mathbb Z}`$.

The scalar period-two reversal exclusion at $`K_\Psi`$ does not apply at $`K_0`$: a reverser or rotation may act nontrivially in the coefficient fiber. The frame norm, rather than the scalar pairing, descends under these unitary actions. But $`\beta_f`$ fixes $`e=\omega`$, since $`\beta\in K_\Psi`$. Thus $`e`$ is parallel on the oriented cyclic tube, has squared frame norm $`r`$, and the scalar pairing $`\boldsymbol\omega(e)`$ has period two there.

## 5. Embedded H3 tube and the rank-for-level substitution

For $`L_*\le1/10`$, the [QG4--QG6 complex Jørgensen argument](quaternary-km-norm-and-volume.md#8-disjoint-tubes-for-these-pure-hyperbolics) separates radius-one tubes of distinct translated $`\beta`$ axes. Its only requirements are discreteness and the pure translation, so it applies to $`\Gamma_0`$ without scalar reversal exclusion. More generally use any $`R`$ for which these tubes are disjoint.

One may use the [arithmetic radius](arithmetic-collars-and-theta-energy.md#2-exact-collar-and-the-rank-one-centralizer)
```math
 R=\mathop{\mathrm{arcosh}}
       \frac{\sinh(ad/2)}{\sinh(L_*/2)},\qquad
 0\lt L_*\lt ad,
 \tag{QL13}
```
with FM5's fixed $`a`$ for $`\mathbb H^3`$. The adjoint trace field of $`\Gamma_0`$ is still $`F`$: every trace lies in $`F`$, while $`\beta`$ has adjoint trace $`2+2(\beta+\beta^{-1})`$ and the original Salem $`\alpha=\beta^k`$ gives the reverse field inclusion. FM's uniform-lattice Margulis proof therefore applies at $`K_0`$ with the same fixed-dimensional constants. The normalizer quotient of either chosen tube embeds in $`X_0`$, with cyclic-cover degree $`\nu`$.

The oriented cyclic tube has metric
```math
 dr^2+\cosh^2r\,ds^2+\sinh^2r\,d\theta^2.
```
In its flat trivialization $`e`$ is parallel and fixed under $`\beta`$ holonomy. The scalar form $`\eta=\boldsymbol\omega(e)`$ is closed, periodic and has core integral two. The [actual closed-form tube calculation](closed-one-form-period-tubes.md#1-the-cyclic-tube-with-rotational-holonomy) gives
```math
 \|\eta\|_{\rm cyclic\ tube}^2\ge\frac{4A_3(R)}{L_*},
 \qquad A_3(R)=2\pi\log\cosh R.
```
Pointwise dual Cauchy--Schwarz gives
```math
 |\eta|^2\le\|e\|_{\rm fr}^2
       \|\boldsymbol\omega\|_{{\rm fr},*}^2
       =r\|\boldsymbol\omega\|^2.
```
The norm of $`\boldsymbol\omega`$ is invariant under the full normalizer, so its cyclic-tube integral is $`\nu`$ times the embedded quotient integral. Together with QL10 this proves
```math
 L_*\ge\frac{4A_3(R)}{\nu r_\omega\mathcal V_0N_\omega}
      \ge\frac{4A_3(R)}{\nu r_\Psi\mathcal V_0N_\omega}.
 \tag{QL14}
```
At the scalar level $`K_\Psi`$, the corresponding denominator is $`w_\Psi I_\Psi\mathcal V_0N_\omega`$, where $`w_\Psi\le4`$ is the actual oriented rotational kernel and reversal is excluded. At the bundle level it is $`\nu r_\omega\mathcal V_0N_\omega`$, with $`\nu\le8`$. All normalizer and cover factors remain. There is no automatic improvement if the realized orbit has full index dimension, but no inverse evaluation-Gram factor is hidden.

## 6. Exact source energy and the remaining arithmetic cost

For the same physical $`h`$, ST2 is unchanged:
```math
 N_\omega=2\pi^{d-1}a_I\langle\mathscr Rh,h\rangle,
 \qquad
 a_I=\frac1{2^dD_F\sqrt{R_3}\sqrt{D_E}M_{\mathfrak m}}.
 \tag{QL15}
```
Here $`\mathscr R`$ is the actual positive global operator, not a separately positive local factor. Define the dimensionless exact source energy
```math
 E_h=\frac{D_F\sqrt{R_3}\langle\mathscr Rh,h\rangle}
                    {\|q\|_{\rm phys}^2}.
 \tag{QL16}
```
The vector $`q`$ is nonzero by its actual period, and $`E_h`$ is finite and positive for admissible $`h`$. Let $`C_H`$ be any proved physical coefficient constant with
```math
 \|q\|^2\le\|\Phi\|^2D_F^{-1/2}C_H^d.
```
Saved HB6 supplies $`C_H=255/j_1`$. A sharper independently proved band constant can be substituted without changing the frame argument. Then
```math
 N_\omega\le\left(\frac\pi2\right)^{d-1}
       \frac{\rho_{\mathfrak m}C_H^dE_h}
            {R_3D_F^{5/2}\sqrt{D_E}}.
 \tag{QL17}
```
This is NT's inequality with $`R_{\max}`$ replaced by $`E_h`$. ST's spectral-overlap condition would give $`E_h\le\lambda/\eta`$; cyclic existence alone does not. Choosing the explicit Riesz preimage $`q_\Psi`$ does not automatically recover the auxiliary-adjoint norm gain. The [scalar energy identity and adapted cusp-width loss](cyclic-riesz-energy-frame.md#5-whittaker-transport-does-not-bound-its-global-riesz-mass) remain consistent with QL16--QL17.

Let $`V_{\max}`$ be NT10's maximal-quaternion-order volume and put $`J_0=\mathcal V_0/V_{\max}`$. Retaining the reviewed bounded-Mahler arithmetic factors, NT10 becomes
```math
 \begin{aligned}
 r_\Psi\mathcal V_0N_\omega
 &\le8\pi e^{35}\rho_{\mathfrak m}
       (r_\Psi J_0E_h)\gamma_H^d\exp(o_B(d)),
 \\ \gamma_H&=\frac{C_H\sqrt3}{32\pi^3\sqrt{58.6}}.
 \end{aligned}
 \tag{QL18}
```
If $`B_H\gamma_H\lt1`$, a bound $`r_\Psi J_0E_h\le B_H^d\exp(o_B(d))`$ for a suitable admissible cyclic source suffices by the same short-period argument, with the fixed $`\nu\le8`$ retained in QL14. The earlier HB/NT constants permit $`B_H=8`$. The [elliptic-band bound](elliptic-hilbert-band.md#5-the-same-coefficient-source-and-the-stronger-sufficient-budget) proves $`C_H\lt820/3`$ and $`\gamma_H\lt1/16`$, so $`B_H=16`$ suffices. This changes only the numerical budget; the product bound remains unproved.

The full lattice stabilizer replaces the extra scalar-fixing index by the single-Schwartz orbit rank. Its comparison with a maximal quaternion order, $`J_0`$, remains a separate arithmetic problem. ST13 supplies only
```math
 r_\Psi\le I_\Psi\le4^{16d}R_E^{16}.
```
The [literal dyadic-orbit theorem](dyadic-orbit-rank.md) sharpens the rank to
$`r_\Psi\le16^d\exp(o_B(d))`$ for this same function and lattice,
including relatively ramified dyadic places. Combining it with EB10 and
QL18 shows that the remaining sufficient estimate is
```math
 J_0E_h\le\exp(o_B(d))
```
for a suitable admissible cyclic source. This estimate is unproved;
the rank theorem does not bound either factor. No source-Gram dimension,
automorphic multiplicity or probability-to-physical conversion is removed
by a dimension heuristic. The construction remains Salem-only, with no
new full reciprocal-signature curve.

## Written-proof review

The five-flow researcher derived and read the complete QL1--QL18 proof using the saved LS, QA/NT/ST, QG, tube and arithmetic-collar conventions. The coordinating and tensor researchers independently read the entire actual draft and relevant saved interfaces and passed its mathematical review. They checked the single-Schwartz equivariant quotient, compact frame and evaluation dual, original probability energy, finite-cover density, full rotation/reversal factor, scalar tube period and variable coefficient budget. The coordinating review requested the explicit hypothesis $`h\in P_CS_2`$, which is now stated in Section 1. No quantitative bound for the remaining rank, density or source energy is inferred. No new external theorem or numerical test is used. The author, coordinating reviewer and tensor reviewer then read the complete saved proof and navigation and passed it, including the explicit cyclic-source hypothesis and dual-frame norm in QL9.
