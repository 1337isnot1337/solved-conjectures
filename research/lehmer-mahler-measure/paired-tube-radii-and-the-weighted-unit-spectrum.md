# Tube radii at inverse classes and the weighted unit Fourier modes

Let $`D`$ be the discriminant of the trace field of even degree $`d`$ for a Salem number bounded by $`B`$. Work in the five-dimensional quotient with the quaternion algebra split at all finite places. Along sequences with $`d\to\infty`$ and $`D^{1/d}\to\infty`$, every system of simultaneous disjoint open tubes satisfies
```math
 \sup_a\sum_i\pi_i\exp(s_{a,i}+s_{a^{-1},i})\le C_B^dD^{3/2}.       \tag{IR1}
```
Here $`a`$ indexes the binary class, $`\pi_i`$ is proper quaternion probability, and omitted records have radius zero. The same radius is used on coincident geometric axes. In particular, all protected unit-ideal Fourier modes of the adapted cusp together, allowing arbitrary radii and all binary and quaternion inputs, have normalized weighted Gram norm at most $`C_B^d(\kappa'/L)D^{-1/2}`$. Here $`L`$ is the primitive translation length and $`\kappa'`$ is the finite compact mass of the adapted cusp. For inversion-invariant radii the estimate extends to every protected frequency of that cusp. [Tube convention and weights ER3](explicit-returns-of-the-principal-salem-axis.md). [Adapted cusp and protected windows PF1–PF13](protected-fourier-modes-on-the-principal-packet.md).

## A moment bound from two lengths

Fix $`a`$ and write $`S_i=s_{a,i}+s_{a^{-1},i}`$. When the direct perpendicular of length $`\Delta`$ in IB1 occurs, disjointness gives $`S_i\le\Delta`$ if both radii are positive. This also applies to coincident geometric labels because the two lifts are distinct. If just the target is selected, its self-return at $`2\Delta`$ in IB2 gives $`s_{a,i}\le\Delta`$. If just the partner is selected, conjugating the construction by the lattice isometry $`(-\mathrm{bar})\perp\mathrm{Id}`$ gives the same doubled self-return on that partner. This isometry maps the respective proper full-level stabilizers onto each other and preserves their binary axes. Thus the sum estimate holds for every choice of radii. [Direct and doubled perpendiculars IB1–IB2](returns-between-inverse-binary-classes.md).

For a cutoff $`H`$ with $`A_B^dD\le H\le D^4`$, IB3 supplies a direct length at most $`\mathop{\rm arcosh}H`$ except on a set of probability at most $`C_B^d D^{3/2}/H`$ in the fixed fiber. The length may depend on $`a,H`$. At $`H_0=(C'_B)^dD^3`$ the exception set is empty in every fiber. For $`U_i=e^{S_i}`$, take $`H=u/2`$ and use $`e^{\mathop{\rm arcosh}H}\le 2H`$. Increasing the constant to cover smaller $`u`$ gives
```math
 \Pr_i(U_i>u)\le\min(1,K/u),\qquad U_i\le 2H_0,
 \qquad K=C_B^dD^{3/2}.                                              \tag{IR2}
```
Indeed $`H_0\le D^4`$ eventually, and the trivial bound applies up to $`u=2A_B^dD`$. Integrating the tail gives $`\mathbb E_i U_i\le K(1+\log(2H_0))`$. The trace polynomial discriminant bound gives $`\log D=O_B(d\log(2d))`$, so an increase in the base of $`C_B^d`$ absorbs this logarithmic factor. This proves IR1, uniformly in the fixed binary class. [Exact-norm and all-atom estimates IB3](returns-between-inverse-binary-classes.md). [Trace polynomial discriminant LF2](relative-lvalue-damping.md).

Since the physical tube factor satisfies $`0\le A_5(s)\le\pi^2\sinh^2 s`$, IR1 bounds $`\mathbb E_i\sqrt{A_5(s_{a,i})A_5(s_{a^{-1},i})}`$ by the same expression with an adjusted constant. If the two radii coincide, this is the expected tube factor on that class. In particular it bounds that expectation on every binary class satisfying $`a^2=1`$, for every admissible assignment. [Physical tube integral AX6](integral-norm-plane-projections-and-explicit-collars.md).

## Which Fourier modes see this bound

Use either protected window $`\mathscr W`$ of PF2–PF3 and its common retained quaternion set $`\mathscr A`$. In particular the window $`N\eta<5^d`$ works on the whole packet. Write $`\mathcal G_{\mathscr W}`$ for $`hL`$ times the input Gram of those modes in the adapted cusp, in the probability metric of PF11. Define $`D_A`$ by the physical diagonal entries $`A_5(s_{a,i})`$. The averaging map $`J`$ from PF11 satisfies
```math
 (JD_AJ^*)_{ab}=\mathbf1_{a=b}\sum_{i\in\mathscr A}\pi_i A_5(s_{a,i}). \tag{IR3}
```
The matrix on binary coordinates between $`J^*`$ and $`J`$ in $`\mathcal G_{\mathscr W}`$ has norm at most $`g_E B_{\rm ad}\zeta_F(2)^4/\zeta_F(4)`$ by PF12–PF13. Here $`g_E\le2`$, and PF6 gives $`B_{\rm ad}\le C^d(\kappa'/L)D^{-2}`$. Also $`\zeta_F(2)\le\zeta(2)^d`$. Thus IR1 and IR3 give
```math
 \|D_A^{1/2}\mathcal G_{\mathscr W}D_A^{1/2}\|
      \le C_B^d(\kappa'/L)D^{-1/2}                                    \tag{IR4}
```
whenever $`s_{a,i}=s_{a^{-1},i}`$ for all labels. With arbitrary radii the same estimate holds after compression to binary inputs supported on $`a^2=1`$.

For the unit-ideal rows, every contributing binary class satisfies $`a^2=1`$. Indeed a represented totally positive unit $`\eta=x\bar x`$ with $`x\in I_a`$ gives $`(x)I_a^{-1}=O_E`$, since this integral ideal has relative norm the unit ideal. Then $`I_a^2=(x^2/\eta)O_E`$ and $`x^2/\eta`$ has relative norm one. This is precisely the identity criterion in the norm-one ideal class group. PF13 identifies the binary matrix of the unit-ideal Gram as $`g_E B_{\rm ad}`$ times the coordinate projection to the unit-representing classes $`C_U`$. For nonempty $`\mathscr A`$ its weighted norm is therefore exactly
```math
 \|D_A^{1/2}\mathcal G_{(1)}D_A^{1/2}\|
      =g_E B_{\rm ad}\max_{a\in C_U}\sum_{i\in\mathscr A}\pi_i A_5(s_{a,i})
      \le C_B^d(\kappa'/L)D^{-1/2}.                                  \tag{IR5}
```
The estimate covers asymmetric selections and arbitrary inputs. For nonunit frequencies on classes with $`a\ne a^{-1}`$, IR1 controls a product of the two tube factors. Bounding each class average individually would extend IR4 to unrestricted radii. The total period covariance also includes unprotected modes and other cusps. [Exact unit matrix PF13](protected-fourier-modes-on-the-principal-packet.md#5-joint-bound-over-every-binary-class). [Binary ideal labels JP2](joint-binary-quaternion-packet.md).

## An eigenvalue tail independent of packet rank

Order the eigenvalues of the normalized positive window Gram in decreasing order, extending them by zeros. For each $`0<\eta<1`$ and integer $`m\ge1`$,
```math
 \sum_{j>m}\lambda_j\le C_{B,\eta}^d(\kappa'/L)D^{-\alpha}m^{-1+\eta},
 \qquad
 \lambda_m\le C_{B,\eta}^d(\kappa'/L)D^{-\alpha}m^{-2+\eta}.           \tag{IR6}
```
Take $`\alpha=2`$ for the unweighted protected window on all inputs. Take $`\alpha=1/2`$ for each weighted restriction in IR4–IR5, including the unit-ideal rows with arbitrary admissible radii. The number of binary or quaternion records does not enter this bound. For every $`\gamma>0`$ we have $`C_{B,\eta}^d\le D^\gamma`$ once the root discriminant is sufficiently large, so the weakened power $`D^{-\alpha+\gamma}`$ gives a bound uniform in degree.

Fix $`0<\epsilon<1`$. Each integral ideal $`\mathfrak n`$ has at most $`2^{d-1}`$ totally positive generators modulo base-unit squares. If it has one such generator, the others differ from it by a totally positive unit. These units form a torsion-free group of rank $`d-1`$ whose squares are base-unit squares. The absolute row sum bound in PF12 gives
```math
 \|M_{\mathfrak n}\|_{\rm HS}^2\le 2^{d-1}\,4\tau_F(\mathfrak n)^2/L^2. \tag{IR7}
```
At $`X\ge1`$, rows with $`N\mathfrak n\le X`$ have rank at most their number, bounded by $`2^{d-1}X^{1+\epsilon}\zeta_F(1+\epsilon)\le C_\epsilon^d X^{1+\epsilon}`$. For the other rows the weight in PF7 is bounded by its value at norm one times $`N(\mathfrak n)^{-2}`$. The squared-divisor Euler product in PF9 gives
```math
 \sum_{N\mathfrak n>X}\frac{\tau_F(\mathfrak n)^2}{N(\mathfrak n)^2}
 \le X^{-1+\epsilon}\frac{\zeta_F(1+\epsilon)^4}{\zeta_F(2+2\epsilon)}
 \le C_\epsilon^d X^{-1+\epsilon}.                                   \tag{IR8}
```
For unweighted inputs $`JJ^*=qI`$ with $`q\le1`$. In each weighted case the trace of a positive binary Gram transported by $`JD_A^{1/2}`$ is at most its trace times the largest applicable entry of IR3. For the unit rows only entries on $`C_U`$ occur. Thus IR7, IR8 and PF6 bound the trace from rows above $`X`$ by $`C_{B,\epsilon}^d(\kappa'/L)D^{-\alpha}X^{-1+\epsilon}`$. Summing instead over all ideals bounds the total trace by $`C_{B,\epsilon}^d(\kappa'/L)D^{-\alpha}`$.

The variational principle bounds the sum of the eigenvalues beyond the rank of the low rows by the trace in the remaining rows. For $`m\ge C_\epsilon^d`$ take $`X=(m/C_\epsilon^d)^{1/(1+\epsilon)}`$. For smaller $`m`$ use the total trace and increase the exponential constant. Choose $`\epsilon`$ with $`(1-\epsilon)/(1+\epsilon)\ge1-\eta`$. This gives the tail sum in IR6. At least $`m/2`$ eigenvalues beyond $`\lfloor m/2\rfloor`$ are at least $`\lambda_m`$ when $`m\ge2`$, and the total trace covers $`m=1`$. This proves the individual bound. Extending this estimate to the full period operator requires estimates on the unprotected modes and other cusps. [Fourier factorization and ideal matrices PF6–PF13](protected-fourier-modes-on-the-principal-packet.md).
