# Collar moments and the spectrum of the physical Salem period

Let $`F`$ be the trace field of a Salem number at most $`B`$, with even trace degree $`d`$ and discriminant $`D`$. Work in the five-dimensional model with quaternion algebra split at all finite primes. Assume $`d,D^{1/d}\to\infty`$ in the asymptotic bounds. For any admissible collection of disjoint tubes let $`W_i=A_5(s_i)`$ be the weight of the principal binary record with quaternion label $`i`$, zero for omitted axes. Let $`S_1`$ be the normalized centered principal synthesis of (GB1), with either the ordinary or the inverse scalar Rallis normalization. Then the positive output operator $`K=S_1D_WS_1^*`$ satisfies, unconditionally and uniformly in the choice of the tubes,

```math
 \mathrm{tr}(K^{3/2})\le D^{5/4+o_B(1)},\qquad
 \lambda_j(K)\le D^{5/6+o_B(1)}j^{-2/3}.                             \tag{CM1}
```

Thus at most $`D^{5/4+3\epsilon/2+o_B(1)}`$ eigenvalues exceed $`D^{-\epsilon}`$. For $`0<\epsilon<1/6`$ this is a power-saving fraction of the $`D^{3/2+o_B(1)}`$ principal rank. The same count with an additive one holds after restoring the quaternion genus mean. The largest eigenvalue can still lie among the surviving directions. [Principal synthesis and normalization](period-energy-on-growing-brandt-norm-ideals.md). [Unweighted bound and admissible disjoint collars](the-centered-period-on-large-disjoint-geodesic-tubes.md). [Principal rank BP3](brandt-projectors-in-the-principal-period-adjoint.md#attainable-projectors-and-the-two-component-bound).

## From geometric volume to a bound on physical singular values

The quaternion probability of an oriented record is $`\pi_i=(2M^2w_i)^{-1}`$, where $`M=D^{3/2+o_B(1)}`$ and $`w_i\le2\max(60,16d^2)^2`$. The volume bound (CV1) on the geometric packet pulls back to this probability because the tube weights agree under reversal. It gives $`\sum_i\pi_i W_i^{3/2}\le D^{2+o_B(1)}`$. Consequently **in ordinary counting measure on the physical input**,

```math
                    \sum_i W_i^{3/2}\le D^{5+o_B(1)}.                \tag{CM2}
```

In particular there is no class-number multiplier for summing over the fine spinor genera. For the unweighted map write $`\sigma^2=\|S_1\|^2\le D^{-5/2+o_B(1)}`$. The nonzero eigenvalues of $`K`$ are those of $`D_W^{1/2}S_1^*S_1D_W^{1/2}\preceq\sigma^2D_W`$. The ordered eigenvalues are therefore bounded by $`\sigma^2`$ times the ordered weights, by the variational principle. Raising these scalar bounds to the power $`3/2`$ and summing proves (CM1). Restoring the mean changes $`S_1D_W^{1/2}`$ by a map of rank at most one. Singular-value interlacing gives the asserted change in the counting bound. Hölder and the principal rank bound also give $`\mathrm{tr}(K)\le D^{4/3+o_B(1)}`$. [Critical ball-volume moment CV1](critical-volume-moment-of-principal-collars.md). [Proper mass and stabilizers QRC1–QRC3](ordinary-counts-and-stabilizers-of-quaternion-records.md).

There is an explicit finite reduction for the largest eigenvalue **for each prescribed assignment**, in addition to the ordered tail. Let $`G=S_1^*S_1`$ in the orthonormal point basis for the actual quaternion probability. Given $`t>0`$, keep the coordinates $`Y=\{i:\sigma^2 W_i>t\}`$, or use a known upper bound for $`\sigma^2`$ in this definition. Form the principal submatrix

```math
                   G_Y^W=(\sqrt{W_iW_j}\,G_{ij})_{i,j\in Y}.
```

With the actual $`\sigma^2`$, or the bound $`D^{-5/2+o_B(1)}`$ just used, (CM2) gives $`|Y|\le D^{5/4+o_B(1)}t^{-3/2}`$. The discarded positive output Gram has norm at most $`t`$. The retained output Gram has the same nonzero eigenvalues as $`G_Y^W`$. Completing the ordered lists with zeros gives

```math
              0\le\lambda_j(K)-\lambda_j(G_Y^W)\le t
                       \quad\text{for every }j .                      \tag{CM3}
```

In particular a principal witness at any fixed degree-exponential level $`c^d`$ is detected on at most $`D^{5/4+o_B(1)}`$ actual records with relative error tending to zero, by taking $`t=c^d/d`$. The matrix retains the off-diagonal correlations between these individual geodesics. Its entries and the compatible choice of their radii can matter even when the diagonal weights are known.

## Optimizing the leading eigenvalue over disjoint collars

The approximation in (CM3) also gives a finite test when the radii are variables. On the principal slice group coincident oriented labels into their geometric records. For each such record $`i`$ let $`\Delta_{ii}`$ be the least distance between two distinct lifts of its geodesic. For distinct records $`i,j`$, let $`\Delta_{ij}`$ be the least distance between their lifts in a common component, using infinity when there is no common component. The axes are ultraparallel. The distances below any fixed cutoff form a finite list modulo stabilizers by proper discontinuity and compactness of one period on either geodesic. At each record (MR1)–(MR2) give a self-return of distance cosine at most $`H_*=C_B^dD^3P_1`$, where $`P_1\le C_B^d`$ is the principal normal norm used there. Thus it suffices to know the self and cross distances up to $`\mathop{\mathrm{arcosh}}H_*`$ for all sufficiently large fields in the family. A larger cross distance cannot constrain two radii already bounded by their individual self-returns. [Self-returns on every individual record](multiplicities-of-self-returns-at-small-binary-ideal-norm.md). [Finiteness and geometric stabilizers](common-perpendiculars-and-normal-directions.md#simultaneous-collars-from-self-returns-alone).

For any chosen support $`Y`$ of geometric records form the compact polytope

```math
     0\le r_i\le \Delta_{ii}/2,\qquad
                     r_i+r_j\le\Delta_{ij}\quad(i\ne j,\ i,j\in Y).
```

Omit every record outside $`Y`$. Distances in this polytope include skew perpendiculars as well as parallel-tangent ones. Every vector in the polytope gives disjoint open tubes, and every admissible assignment belongs to the polytope of its positive support. Write $`\widetilde Y`$ for all oriented labels over $`Y`$ and repeat each radius at its corresponding labels.

For a fixed error $`t>0`$, use an upper bound $`m(t)`$ for the right side of $`(\sigma^2/t)^{3/2}\sum_i W_i^{3/2}`$ uniform over assignments, as supplied by (CM2). Let $`L_t`$ be the maximum of $`\lambda_1(G_{\widetilde Y}^{W(r)})`$ over the vertices of these polytopes with $`|\widetilde Y|\le m(t)`$, including the empty choice with value zero. Then

```math
                 L_t\le\sup_W\|S_1D_WS_1^*\|\le L_t+t,
 \qquad m(t)\le D^{5/4+o_B(1)}t^{-3/2}.                               \tag{CM7}
```

Indeed (CM3) first discards all smaller weights from any assignment, giving one of the indicated supports with loss at most $`t`$. On that support the top eigenvalue as a function of the radii is convex. The Rayleigh variational principle expresses the operator norm as the supremum over unit outputs of sums of $`A_5(r_i)`$ with fixed nonnegative coefficients. The derivative $`2\pi^2\sinh^3(r)/\cosh(r)`$ of $`A_5(r)`$ is nonnegative and increasing. Thus a maximum on the compact polytope occurs at a vertex. Each of these vertices gives an actual admissible assignment, proving the other inequality.

The vertices themselves are given by contact equations. In the graph on $`Y`$, retain the pairs with $`r_i+r_j=\Delta_{ij}`$ and pin a vertex when $`r_i=0`$ or $`2r_i=\Delta_{ii}`$. A feasible point is a polytope vertex exactly when each connected component is pinned somewhere or contains an odd cycle. The homogeneous equations propagate a perturbation with alternating signs along edges. A pin or an odd cycle forces the perturbation to vanish on its component; a bipartite component without pins has a nonzero alternating perturbation that is feasible in both directions for a sufficiently small step. This proves the test and gives the radii from alternating sums of actual distances. Formula (CM7) concerns the optimum itself; it still requires the arithmetic period Gram and the short-distance data for the particular field.

## A volume bound for each set of binary and spinor labels reached from one tangent

The critical moment extends to individual arithmetic families on the full packet. Fix a timelike normal $`Fn`$ from (CR1), of norm $`s`$, content $`\mathfrak b`$ and primitive norm ideal $`\mathfrak q=(s)\mathfrak b^2`$. At each of its $`r`$ split primes choose a side. For each vector of choices $`\epsilon\in\{0,1\}^r`$ this gives a primitive ideal $`\mathfrak l_\epsilon`$ and the **actual representative** $`J_\epsilon=(n)\mathfrak b\mathfrak l_\epsilon^{-1}`$ of a norm-one binary class. Use these representatives even when two have the same class. Let $`C_0`$ be the group of fine quaternion spinor classes. On pairs $`(\epsilon,a)\in\{0,1\}^r\times C_0`$ consider the subgroup generated by

```math
 (e_p,[p^{v_p(\mathfrak q)}])\ \text{at a split prime},\qquad
 (0,[p])\ \text{at a ramified prime of }\mathfrak q.
```

Here $`e_p`$ switches the corresponding choice. For every coset $`O`$ of this subgroup and **every disjoint assignment on the full packet**,

```math
 \frac{c(\mathfrak q)}{|O|}
      \sum_{(\epsilon,a)\in O}
           \mathbb E_{i\mid a}\, V_4(s_{J_\epsilon,i})\le1,\qquad
 \frac{c(\mathfrak q)}{|O|}
      \sum_{(\epsilon,a)\in O}
           \mathbb E_{i\mid a}\, A_5(s_{J_\epsilon,i})^{3/2}
                  \le\frac{3\pi}{2}.                                  \tag{CM4}
```

The constant $`c(\mathfrak q)`$ is the one-line density (CR6) and $`V_4`$ is hyperbolic four-ball volume. Both expectations use the conditional proper record probability on the indicated spinor class. [Exact line densities](counting-coplanar-returns-from-every-binary-label.md#density-summed-over-all-normal-directions). [Spinor shifts, choice probabilities and the rational boost](binary-and-spinor-labels-of-coplanar-salem-returns.md).

To prove this, fix the representatives $`J_\epsilon`$ and the common spacelike tangent line perpendicular to $`n`$ in $`E`$. At a target keep exactly the incoming planes from this one normal. Their feet are distinct points of the same perpendicular four-space. Each point lies on its source axis. The open four-ball of the assigned source radius about that point lies in the source tube, so these balls are disjoint. The unit tangent lies in every source plane. All these statements hold at an omitted target as well.

Let the targets range uniformly over the states in $`O`$ and, in each state, with proper conditional quaternion probability. Decorate each endpoint with its choice vector, which prevents identifying occurrences of the same binary class coming from different choices. This marked family is reversible, including for self-returns. In the parametrization of (JS2) the boost takes $`n`$ to $`wn+2sb`$, fixes the tangent and has inverse taking $`n`$ to $`wn-2sb`$. In the reverse coordinates the new vector is $`-b`$ and the same height chooses the same subset of primes to switch. The pulled-back lattice at each place is either the original one or its reflection in $`b`$, so $`-b`$ meets the required content there. This restores the initial choice vector. A fixed normal foot removes pure target translations, and dividing by its quaternion stabilizer order counts the resulting arcs with reciprocal pair stabilizer. Swapping endpoints preserves this stabilizer; the common normalization of each fine spinor class is the same. This proves detailed balance for the decorated family. [Oriented stabilizers](joint-binary-quaternion-packet.md#2-joint-axes-on-the-actual-compact-quotient). [Reversal for a general rational normal on one class](sphere-packing-in-binary-classes-of-small-effective-norm.md#a-symmetric-family-on-the-same-binary-class).

For fixed field the unweighted count on this normal at every individual target, divided by $`V_4(R)`$ for distance cutoff $`R`$, tends to $`c(\mathfrak q)`$. The full limiting count stays in $`O`$ by (JS2). Thus by detailed balance the count weighted at the source by any fixed $`u_{\epsilon,i}\ge0`$ has limiting density $`c(\mathfrak q)|O|^{-1}\sum_O\mathbb E_{i\mid a}u_{\epsilon,i}`$. Finitely many actual records occur at the fixed field, which justifies weighting this limit even for very uneven source radii.

Take $`u_{\epsilon,i}=V_4(s_{J_\epsilon,i})`$. Integrate the positive radial harmonic function $`g(t)=\int_t^\infty\sinh^{-3}v\,dv`$ over the disjoint balls with center distances between a fixed $`r_0>\max s_{J,i}`$ and $`R`$. Its integral over each equals its value at the center times the ball volume. The union lies in the ball of radius $`R+\max s_{J,i}`$. After radial integration by parts and division by $`R`$, use $`g(t)\sinh^3t\to1/3`$ and $`V_4(t)/\sinh^3t\to2\pi^2/3`$. The resulting upper bound for the weighted density is one, proving the first inequality. The pointwise inequality $`A_5(t)^{3/2}\le(3\pi/2)V_4(t)`$ gives the second. This takes the height limit separately in each field and yields (CM4) with the displayed exact constant. [Harmonic integration for unequal radii](critical-volume-moment-of-principal-collars.md#summing-the-volumes-of-the-unequal-balls).

## Which other binary classes have a small spectral tail

Averaging (CM4) over cosets gives the distribution of all $`2^r`$ choices with uniform spinor measure. If $`J`$ admits a timelike line with $`Q=N\mathfrak q`$, keep one occurrence of $`J`$ to get

```math
 \mathbb E_i W_{J,i}^{3/2}\le
     \frac{3\pi\,2^r}{2c(\mathfrak q)}
             \le C^d D^2 Q^2.                                         \tag{CM5}
```

In the second inequality use (CR6). Relative to $`c(O_F)`$ the local factor at $`p^e\parallel\mathfrak q`$ is $`2(Np)^{-2e}/(1+(Np)^{-2})`$. The numerator $`2^r`$ is absorbed by the factors of two, and the remaining Euler product is bounded by $`\zeta(2)^d`$. For the principal class and every class in the first-frequency subgroup $`H_2`$, the parity ideal gives a line with $`Q=\exp(o_B(d))`$, by (CR9). Thus each of these classes on its own satisfies (CM1) with the same discriminant exponents.

More generally, take any set $`A`$ of distinct binary classes and let $`P_J`$ be the minimum $`Q`$ over timelike lines at $`J`$. Use the actual restriction of the normalized full centered synthesis to the isometrically included input on $`A`$. Its unweighted norm is bounded by the same full norm in (CTP2). Denote its weighted output Gram by $`K_A`$. Sum the counting-measure version of (CM5) over $`A`$ and apply the variational argument from (CM2). This gives the joint estimate

```math
       \mathrm{tr}(K_A^{3/2})
                \le D^{5/4+o_B(1)}\sum_{J\in A}P_J^2.                 \tag{CM6}
```

The loss in (CM6) is explicit in the binary normal norms. It applies also to nonprincipal classes and to unequal radii on different labels. One may restore the genus mean at a cost of at most $`|A|`$ additional singular values above any given threshold since this part factors through one scalar per binary class. The estimates control a growing part of the actual spectrum. The size of the leading eigenvalue at an admissible choice of radii, needed in the Mahler comparison, remains undetermined.

A stronger trace bound uses the individual quaternion projector estimates. For the same restriction to any $`A`$, one has

```math
              \mathrm{tr}(K_A)\le
                 D^{16/15+o_B(1)}\sum_{J\in A}P_J^{4/3}.             \tag{CM8}
```

In particular this exponent holds on each first-frequency binary class separately, allowing arbitrary choices of the tube radii within and across the spinor components. If $`\sum_{J\in A}P_J^{4/3}\le D^{13/30-\delta}`$ for a fixed $`\delta>0`$, the joint centered contribution has at most $`D^{3/2-\delta+\epsilon+o_B(1)}`$ eigenvalues above $`D^{-\epsilon}`$. This compares with the dimension scale $`D^{3/2+o_B(1)}`$ of the full physical output.

For a fixed binary $`J`$, condition on each spinor class $`b`$ and use the ideal-coordinate model $`Y_b^2`$. The adjoint values on this slice lie in the quaternion evaluation span: pairing with the product by the single binary section preserves every linear relation among quaternion evaluations. This span on $`b`$ is contained in the algebra of exact-norm kernels by the same Fourier expansion as in (BP2). These kernels have constant conditional first moments, so centering places the adjoint in the span of the nonconstant spectral projectors. Moreover the conditional squared norm of the isometrically restricted adjoint is at most twice its global squared norm by (SCV4), hence at most $`D^{-5/2+o_B(1)}`$. These arguments only require row inclusion at $`J`$. [Conditional covariance of the adjoint on each binary label](spinor-component-energy-of-the-quaternion-period.md). [Norm-kernel algebra and its projectors](brandt-projectors-in-the-principal-period-adjoint.md).

Keep the notation $`J_{xy}`$ of (CA7) for the nonnegative diagonal of the projector onto the centered kernel span in ordinary ordered-pair coordinates. The proof of (CA7)–(CA10) gives $`\sum_{xy}J_{xy}^3\le D^{3/2-4/5+o_B(1)}`$ uniformly on each $`b`$. This estimate comes from the maximal-order class sets alone. For the geometric weight on the binary slice $`J`$, the fiber bound (CA8) and (CM5) give $`\mathbb E_b\sum_{xy}W_{J,xy}^{3/2}\le D^{5+o_B(1)}P_J^2`$. Apply Hölder to $`\mathbb E_b\sum_{xy}W_{J,xy}J_{xy}`$, and multiply by the conditional squared norm of the adjoint. The resulting exponent is $`-5/2+(2/3)5+(3/2-4/5)/3=16/15`$. The output Gram for disjoint input slices is a sum of positive operators, so its ordinary trace adds over $`A`$, giving (CM8). The prime estimate entering (CA10) uses the 2026 zero-free and Chebotarev theorems specified there; (CM1)–(CM7) use the geometric moment directly. [Composite ideal amplifiers and physical trace CA7–CA10](composite-ideal-amplifiers-across-determinant-classes.md).
