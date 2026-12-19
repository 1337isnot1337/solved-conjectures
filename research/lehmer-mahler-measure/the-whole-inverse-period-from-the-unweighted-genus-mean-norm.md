# The whole inverse period from the unweighted genus-mean norm

Let $`D`$ be the absolute discriminant of an even-degree Salem trace field $`F`$, let $`d=[F:\mathbb Q]`$, and fix a ceiling $`B`$ on the Salem number. Assume $`d,D^{1/d}\to\infty`$, the definite quaternion algebra is split at every finite place, and every dyadic place is absolutely unramified and splits or is unramified in the Salem extension. Use the principal binary label, the probability mean over the full proper quaternion genus, and the prescribed real weight-three types. For **every** fixed $`0<e<1`$ there is $`c=c(B,e)>0`$ such that
```math
  \frac{\mathcal E_{\mathrm{inv}}}{8S/3}=\mathcal P+O_{B,e}(D^{-c}),
  \qquad
  0\le\frac{\mathcal E_{\mathrm{inv}}}{8S/3}-V_{D^e}
                      \ll_{B,e}D^{-c}.                                  \tag{GN1}
```
Here $`\mathcal P`$ is the entire modeled pure binary energy (CW5), including its odd radical factors and the signed orientations at the split primes. The number $`V_U`$ is the physical squared projection norm from all scalar Fourier tests through padded effective ideal norm $`U`$. Equation (GN10) sharpens the two error bounds to $`D^{-1/2+o(1)}`$ and $`D^{-\min(e,1/2)+o(1)}`$, respectively. They cover arbitrary parity at the odd relatively ramified places. It uses the global norm of the unweighted genus multiplication operator and holds independently of the signed tube comparison. [Pure energy and finite windows CW1–CW8](the-complete-scalar-fourier-window-of-the-principal-period.md). [Physical projection and its units JI9](joint-petersson-interpolation-up-to-the-trace-discriminant.md#physical-energy-in-the-intervening-rows).

## Putting both unweighted norms in the same units

Write $`h=|C_E|`$, let $`L`$ be the primitive relative-unit period, and take $`u_1=\sqrt h\,\mathbf1_{a=1}`$ of norm one. Denote the physical mean synthesis in the original level by $`T_{\mathrm{gen}}`$. Right translation by the dyadic diagonal of (DI2) is unitary. Denote this unitary by $`J`$, and write the translated scalar Rallis operator as $`r_* A_{\mathrm{ph}}`$, where $`r_*>0`$ is the common scalar extracted in the raw convention of (CW4). Use $`A_{\mathrm{mod}}`$ for the same finite convolution on the Whittaker direct sum. The synchronized normalizations are
```math
  s_*^2=\frac{3h L^2}{4S C_{\mathrm{vol}}r_*},\qquad
  z=s_* J T_{\mathrm{gen}}u_1,\qquad
  f=A_{\mathrm{ph}}^{\dagger\,1/2}z,\qquad
  \|f\|^2=\frac{\mathcal E_{\mathrm{inv}}}{8S/3}.                       \tag{GN2}
```
Here the dagger square root denotes the positive inverse square root on the range. These formulas follow directly from (RC1). Changing the convention for an extracted scalar changes $`s_*`$ and the two finite operators together. [Physical volume, scalar norm and inverse RC1](the-fractional-cusp-of-the-ramified-salem-period.md). [Unitary transport DI2–DI3](the-exact-dyadic-tangent-weight-in-the-principal-inverse-period.md#an-entire-compact-in-a-translated-scalar-frame).

Let $`p`$ be the ordinary finite Whittaker Riesz vector of the pure covector of $`z`$. Thus its evaluation keeps the zero quaternion vector in the Fourier coefficient and retains the binary period with its phases. Let $`P_{\mathrm{all}}`$ be the positive operator of unrestricted pure row Grams in the unweighted genus-mean theorem (7), in its original $`hL`$ units. Then
```math
       \|p\|^2=\frac{s_*^2}{hL}
                    \langle P_{\mathrm{all}}u_1,u_1\rangle .           \tag{GN3}
```
To check (GN3), in a fractional chart $`m(t)k`$ let $`a_{\eta,t}(k)`$ be the literal pure coefficient before the scaling $`s_*`$, with the real factor $`Y^{3/2}\exp(-2\pi\sum_\sigma|\eta_\sigma|y_\sigma)`$ removed. Here $`Y=\prod_\sigma y_\sigma`$ and $`\mathfrak t=(t)`$. In the unscaled ordinary norm the contribution of a rational squareclass and level is
```math
 \frac{(4\pi)^{-2d}}{2V_{\mathrm{src}}\sqrt D}\,
 \frac{(N\mathfrak t)^2}{|N\eta|^2}\int_K |a_{\eta,t}(k)|^2\,dk,
 \qquad V_{\mathrm{src}}=\frac{D^{3/2}\zeta_F(2)}{\pi^d}.
```
Indeed unipotent Parseval gives horizontal volume $`(N\mathfrak t)^2/\sqrt D`$, quotient by the rational center contributes $`1/2`$, and unrestricted integration over the unit orbit gives $`|N\eta|^{-2}(4\pi)^{-2d}`$. This is the coefficient weight in (HB3) and (LGM4), with $`N\mathfrak a_c=(N\mathfrak t)^2/D`$. It also is the ordinary norm dual to the normalized lowest-weight waves (PC2), with the finite measure $`q^{2j}dk`$ at $`t_v=\pi_v^j`$. Picking one representative of $`\eta`$ modulo rational squares and keeping all its diagonals counts the same orbits as picking the ordinary cusp class and keeping positive indices modulo unit squares. Indeed the pairs are taken modulo $`(\eta,\mathfrak t)\mapsto(b^2\eta,b^{-1}\mathfrak t)`$, with exactly the residual rational central signs. The compact sheet integral is the whole average, also after refining a horizontal period permuted by units. The unrestricted ordinary Whittaker norm is invariant under finite right translation, including $`J`$, since the finite quotient measure on $`N\backslash G`$ is right invariant. The right translate transports the complete pure coefficient, including the compact value of the rotated quaternion seed at zero. [Unfolded pure coefficient weights EGM4–EGM5](global-genus-mean-mass-from-eisenstein-unfolding.md#the-pairing-and-its-right-hand-line). [Horizontal and finite-sheet normalization LGM3–LGM4](critical-low-frequency-mass-of-the-genus-mean.md#pure-binary-rows-and-their-multiplicities-across-cusps). [Same archimedean waves and rational center JI2–JI3](joint-petersson-interpolation-up-to-the-trace-discriminant.md#joint-cutoff-on-each-finite-cartan-shell).

The ordinary vector $`p`$ is already in the joint compact range $`P`$ of (CW1). At good places the seed is spherical. At the bad places the normalized compact coefficient of the seed is the reproducing projection, so applying $`P_v`$ returns the seed itself. One can see the latter assertion by taking its inner product with each compact translate and using the idempotent compact convolution. Applying the separate pure evaluation to this equality gives $`p=Pp`$. This uses only linearity in the seed and hence applies before any mixed terms are added. It follows from (CW5) that $`\|p\|^2\le\|A_{\mathrm{mod}}\|\mathcal P\le C_B^d`$.

The unweighted theorem (7) compares $`hL T_{\mathrm{gen}}^*T_{\mathrm{gen}}`$ with $`P_{\mathrm{all}}`$ in operator norm, with error at most $`D^{-1/2+o_B(1)}\|hL T_{\mathrm{gen}}^*T_{\mathrm{gen}}\|`$. By (EGM1) this last norm is at most $`C_B^d\Lambda_0`$. The embedded first rows on the principal input already contribute at least $`\Lambda_0`$ to $`\langle P_{\mathrm{all}}u_1,u_1\rangle`$: in (FSH1) the principal label belongs to $`H`$, the multiplicity is at least one, and the unrestricted pure norm includes the retained gamma region. In particular $`s_*^2\Lambda_0/(hL)\le\|p\|^2`$, without dividing by a small finite character or by the order of the binary class group. Combining with (GN3) gives
```math
            \left|\|z\|^2-\|p\|^2\right|\le D^{-1/2+o_B(1)}.            \tag{GN4}
```
This is an unweighted *whole-space* estimate on the physical side. [Global unweighted pure Gram, equation (7)](global-period-energy-from-the-maximal-cusp-term.md#an-arithmetic-approximation-to-the-whole-genus-mean-gram). [Genus norm EGM1](global-genus-mean-mass-from-eisenstein-unfolding.md). [Principal label in FSH1–FSH2](two-torsion-in-the-first-cusp-frequency.md).

## Transferring the inverse using the forward convolution

On the physical lowest-weight space as well as in the Whittaker model one has
```math
          C_B^{-d}P\preceq A\preceq C_B^d P.                            \tag{GN5}
```
For the physical assertion, finite temperedness on the chosen cuspidal types gives spherical recurrence eigenvalues in $`[-2,2]`$. The good multiplier and its inverse in (GW2) are each $`1+O(q^{-2})`$, bounded above and away from zero with product losses at most $`\zeta_F(2)^{O(1)}`$. At odd relative ramification the bounds (WF3) hold on each physical tempered representation for the compact range, with endpoints $`1-1/q`$ and $`(1+1/q)^2/(1-1/q)`$. Keeping the raw scalar $`2/(q^2-1)`$ costs at most a fixed power of $`R=N\mathfrak d_{E/F}=\exp(o_B(d))`$ in the two-sided product. At two, (DI3) is exactly a positive scalar times a projection. Keeping its scalar $`1/[q(q+\epsilon_v)]`$ costs at most $`C^d`$, since $`\prod_{v\mid2}q=2^d`$. Factors already extracted are omitted from these products. The same local statements on the tempered induced Whittaker space give the model assertion. The vector $`z`$ belongs to the physical positive range by (RC1). [Physical and model tempered bounds WF3](the-unit-whittaker-fiber-at-every-odd-ramified-salem-place.md#controlling-the-range-of-the-square-root). [Good multiplier GW2](the-good-spherical-factors-in-the-principal-inverse-period.md#a-single-spherical-place). [Blasius, Theorem 1](https://arxiv.org/abs/math/0511007). [Temperedness used in the shell estimates JI4](joint-petersson-interpolation-up-to-the-trace-discriminant.md#summing-the-finite-shells).

Fix $`e`$ in (GN1) and take $`X=D^\epsilon`$ for a sufficiently small fixed $`0<\epsilon<\min(e,1/8)`$. Choose $`v`$ in the window $`X_X`$ to solve the compressed model inverse problem for $`p`$. The squared model energy of this solution is $`\mathcal P_X`$. The pure truncation in (DR9), included in $`X_X`$ as in the lower bound of (CW8), gives $`0\le\mathcal P-\mathcal P_X\le D^{-c_0}`$ for some $`c_0>0`$. More explicitly, the split-ideal and radical-depth truncations at $`D^{\epsilon/2}`$ cost $`\exp(o_B(d))D^{-\epsilon/2+o_B(1)}`$ in modeled squared energy; the padding and compact change of levels fit in $`D^\epsilon`$. Decreasing $`\epsilon`$ also suffices for the polynomial error bounds there. Projection in the model energy inner product gives the **exact** identity
```math
  \big\| A_{\mathrm{mod}}^{-1/2}p-A_{\mathrm{mod}}^{1/2}v\big\|^2
                  =\mathcal P-\mathcal P_X .
```
Consequently $`\|v\|\le C_B^d`$ and $`\|p-A_{\mathrm{mod}}v\|\le C_B^d D^{-c_0/2}`$. [Modeled truncation and physical tests DR8–DR9](the-full-pure-window-for-radical-and-dyadically-split-salem-rows.md#beyond-the-first-mixed-norm-by-averaging-the-quaternion-coefficient). [Inclusion in the ordinary cusp window CW8](the-complete-scalar-fourier-window-of-the-principal-period.md#consequence-for-the-radical-tangent).

Take the common forward convolution $`A_{\le T}`$ of Cartan cost at most $`T=D^{1/8}`$ (one may use the preceding dyadic endpoint). By (JI4) the operator error is $`\le C_B^d T^{-1/2}`$ on both the model and the physical lowest types, by summing the dyadic tail with exponent $`-1/2`$. Compress on both sides by $`P`$ if necessary, which has cost one. Write $`w=A_{\mathrm{mod},\le T}v`$. Each term of local tree displacement at most $`2j_v`$ shifts an Iwasawa valuation by at most $`j_v`$, preserves the rational Fourier character, and has cost $`\prod q_v^{j_v}\le T`$. Thus $`w\in X_Y`$ with $`Y=XT^2\le D^{3/8}`$. With $`\mathcal L`$ the ordinary Petersson Riesz synthesis of the normalized waves, finite right equivariance gives
```math
         \mathcal L w=A_{\mathrm{ph},\le T}\mathcal L v .
```
Indeed the two finite actions on each Fourier coefficient commute with integration over the rational unipotent quotient. Taking adjoints gives this equality for the matching right-convolution conventions. Compact Haar averaging and each retained Cartan piece preserve finite support in the stated enlarged window. Shared rational squareclasses and fractional diagonals are accounted for by that window. [Finite shell norms and supports JI3–JI5](joint-petersson-interpolation-up-to-the-trace-discriminant.md#summing-the-finite-shells).

On $`X_Y`$ one has $`\|\mathcal L^*\mathcal L-I\|\le C_B^d Y/D`$, where the left side denotes the compressed difference. To see this use (JI2–JI3) at cost one with gamma inverse moment of order one. The cutoff physical and modeled waves have the same squared norm by disjointness. Their squared orthogonal remainders are each at most $`C^d(Y/D)\|w'\|^2`$. Undo the level multiplier $`a_1=1+O(C^dY/D)`$ and use the self-adjoint quadratic form bound. One also has $`\langle z,\mathcal Lw\rangle=(p+m)(w)`$ with $`|m(w)|\le C_B^d(Y/D)^{3/2}\|w\|`$, by (JI6) and (GN5). In particular $`\|\mathcal L v\|,\|w\|\le C_B^d`$. Expanding the ordinary physical squared distance and using (GN4) gives
```math
 \begin{aligned}
 \|z-\mathcal Lw\|^2
 &=\|z\|^2-2\mathop{\mathrm{Re}}(p+m)(w)+\|\mathcal Lw\|^2
 \\ &=\|p-w\|^2+O_B\big(D^{-1/2+o_B(1)}+ C_B^d Y/D\big).
 \end{aligned}                                                         \tag{GN6}
```
The norm on the second line is in the ordinary Whittaker direct sum. Its first term is bounded by $`C_B^d(D^{-c_0}+T^{-1})`$ by the two model approximations. Restoring the physical forward-convolution tail changes the distance by at most $`C_B^d T^{-1/2}`$. Equation (GN5) therefore gives, with a possibly smaller $`c>0`$,
```math
       \big\|f-A_{\mathrm{ph}}^{1/2}\mathcal L v\big\|^2
                      \ll_{B,e}D^{-c}.                                  \tag{GN7}
```
Here all inverse operations are on the positive range. This bounds the distance to the actual tested span on $`X_X`$. On that span the variational optimum equals $`\mathcal P+O_{B,e}(D^{-c'})`$ by (CW8), using its proof with the same small exponent, or directly by the modeled truncation above and (JI1), (JI6). Monotonicity and $`X\le D^e`$ prove both assertions of (GN1). [Physical mixed norm JI6](joint-petersson-interpolation-up-to-the-trace-discriminant.md#mixed-coefficients-at-the-same-cutoff).

## The remaining difference from the signed mass

Under the additional geometric hypotheses of (JI8), suppose the second invariant tangent has nonempty odd radical ideal $`\mathfrak e_1`$ whose primes all have even parity. With $`b_1=N\mathfrak e_1`$, (GN1) and (JI8) now give the *whole-period* discrepancy
```math
       \frac{\mathcal M(g_*)}{2S}
        -\frac{\mathcal E_{\mathrm{inv}}}{8S/3}
       = b_1^{-2}\big(1-K(\mathfrak e_1)+o_B(1)\big),
       \qquad K(\mathfrak e_1)\le1/85.                                 \tag{GN8}
```
Indeed $`b_1\le R=\exp(o_B(d))`$ and a fixed discriminant-power error is $`o_B(b_1^{-2})`$. Thus allowing every Fourier index in the physical scalar space still leaves this geometric difference. Its sign is consistent with the one-sided inequality (SF12). On any sequence where these hypotheses hold, a contradiction based on saturating that comparison would require a further arithmetic or geometric input. The estimates allow smaller mixed effects, including the physical norm-five contribution in the nonnorm case. A degree-independent lower bound on Salem numbers or general Mahler measure remains open. [Signed comparison JI8–JI10](joint-petersson-interpolation-up-to-the-trace-discriminant.md#what-a-larger-scalar-test-must-detect). [Mixed norm-five increment BR1–BR2](the-physical-increment-of-the-first-mixed-salem-row.md).

## Exponential accuracy at an exponential cutoff

One can also make the cutoff exponential in the degree. For each fixed $`K_0>0`$ there is a fixed $`A=A(B,K_0)>1`$ such that, eventually,
```math
  0\le \frac{\mathcal E_{\mathrm{inv}}}{8S/3}-V_{A^d}
                                      \le e^{-K_0d}.                    \tag{GN9}
```
Indeed use the **model** truncation (DR4) at $`Z=a^d`$, with $`a>e^{K_0+1}`$ fixed. At each primitive ideal and radical support retain the same depths $`Y'\le\tfrac12\sqrt{Z/(bQ)}`$ as in (DR4). The squared loss on the retained summands and the completely discarded tail sum to $`Z^{-1+o_{B,a}(1)}`$ by its Rankin estimate: $`Z^{1/\log(3d)}=\exp(o_a(d))`$ and the product of the ramified factors costs $`\exp(o_B(d))`$. These row spans fit in $`X_{A^d}`$ after the compact and padding factors $`C_B^d`$ of (CW8) are included. In the physical calculation on that window the mixed norm and the relative Gram error are each $`D^{-c'+o_{B,a}(1)}`$ for a fixed $`c'>0`$ by (JI1), (JI6). Inserting a unit model maximizing vector in the physical quotient therefore gives $`V_{A^d}\ge\mathcal P-a^{-d+o_{B,a}(d)}-D^{-c'+o_{B,a}(1)}`$, decreasing $`c'`$ to absorb the bounded exponential size of its evaluation if necessary. Equation (GN1) now proves (GN9). This argument does not use physical purity of the chosen rows at $`Z>5^d`$.

## A rate from the model solutions at several cutoffs

The power in the whole-energy comparison can be taken explicitly on the discriminant scale. For each fixed $`0<e<1`$,
```math
 \left|\frac{\mathcal E_{\mathrm{inv}}}{8S/3}-\mathcal P\right|
      \le D^{-1/2+o_B(1)},\qquad
 0\le \frac{\mathcal E_{\mathrm{inv}}}{8S/3}-V_{D^e}
      \le D^{-\min(e,1/2)+o_{B,e}(1)}.                                \tag{GN10}
```

For any fixed $`0<b<1`$ the model truncation in (DR4) gives
$`\mathcal P-\mathcal P_{D^b}\le D^{-b+o_B(1)}`$, with the degree limit taken at fixed $`b`$. To obtain this bound choose $`Z=D^b/C_B^d`$ in the model and enlarge $`C_B`$ to account for the padded ordinary levels. The relative-depth estimate and the Rankin sum in (DR4) apply for this $`Z`$: $`Z^{1/\log(3d)}=D^{o(1)}`$ and every factor $`\exp(O_B(d))`$ is also $`D^{o(1)}`$. This use of (DR4) is solely about projection of the complete pure functional in its model.

Fix a small $`0<\delta<\min(e,1/4)`$. Put $`a=\min(e,1/2-\delta)`$, $`X=D^a`$ and $`T=\sqrt X`$. Use the model optimizer $`v_x`$ at each cutoff $`x=D^{\min(j\delta,a)}`$, $`1\le j\le\lceil a/\delta\rceil`$. Write $`v_X=\sum_x d_x`$ for its successive increments, starting from zero. Orthogonality of the nested model projections gives
$`\|A_{\mathrm{mod}}^{1/2}d_x\|^2=\mathcal P_x-\mathcal P_{x^-}`$ after the first increment. For the first one use $`\mathcal P\le C_B^d`$. The preceding truncation estimate and (GN5) imply
```math
           \|d_x\|\le D^{\delta/2+o_{B,e,\delta}(1)}x^{-1/2}.
```
Decompose $`A_{\mathrm{mod},\le T}v_X`$ into terms $`w_i`$ obtained by acting on one $`d_x`$ by a dyadic Cartan shell of cost in $`[t,2t)`$. As in (GN6), set $`h_i=4xt^2`$ so that $`w_i\in X_{h_i}`$. Equation (JI4) at exponent $`-1+\delta`$ gives
```math
 1\le h_i\le4X^2\le D^{1-\delta},\qquad
 \|w_i\|\le D^{O(\delta)+o_{B,e,\delta}(1)}h_i^{-1/2}.
```
There are $`O_{e,\delta}(\log D)`$ such terms. Write $`D^{O(\delta)+o(1)}`$ for the loss in this argument; the coefficient of $`\delta`$ is absolute and the degree limit is taken first. By (JI6) and (GN5) each mixed evaluation is at most this loss times $`h_i^{-1/2}(h_i/D)^{3/2}\le D^{-1/2}`$. For a pair of terms set $`H=\max(h_i,h_j)`$. Both are in $`X_H`$. The ordinary Gram bound following (GN5) and the smaller ceiling's being at least one give
```math
  \left|\langle\mathcal Lw_i,\mathcal Lw_j\rangle
                    -\langle w_i,w_j\rangle\right|
     \le D^{O(\delta)+o(1)}H^{-1/2}(H/D)
     \le D^{-1/2+O(\delta)+o(1)} .
```
These bounds remain valid after summation. In (GN6) the squared model residual before forward truncation is at most $`D^{-a+o(1)}`$. The squared forward truncation errors on both spaces are at most $`D^{o(1)}T^{-2+2\delta}\le D^{-a+O(\delta)+o(1)}`$. Using (GN4) and the physical inverse bound now gives
```math
      \big\|f-A_{\mathrm{ph}}^{1/2}\mathcal L v_X\big\|^2
          \le D^{-a+O(\delta)+o(1)} .
```
Taking the degree limit and then $`\delta\downarrow0`$ proves the tail in (GN10).

For the first assertion keep the same increments and take, for example, $`e=3/4`$. The exact physical energy equals
```math
  2\mathop{\mathrm{Re}}(p+m)(v_X)-G(v_X,v_X)
              +\big\|f-A_{\mathrm{ph}}^{1/2}\mathcal L v_X\big\|^2.
```
The corresponding model expression without the residual is exactly $`\mathcal P_X`$. The mixed part at $`v_X`$ is bounded by $`C_B^d(X/D)^{3/2}`$. For each pair of increments apply (JI1) with exponent $`3/4<64/71`$ on their common window of upper ceiling $`H`$. By (GN5), and since the smaller ceiling is at least one, the error of the weighted Gram is at most $`D^{O(\delta)+o(1)}H^{-1/2}(H/D)^{3/4}\le D^{-1/2+O(\delta)+o(1)}`$. This also bounds the sum over pairs. The model tail at $`X`$ and the last physical squared distance both satisfy the required exponent after $`\delta\downarrow0`$. This proves (GN10). The $`o(1)`$ notation gives a bound with any fixed loss in the exponent; it does not supply an effective degree threshold.
