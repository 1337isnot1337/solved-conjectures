# Individual collars from quaternion coefficients and full-level involutions

Use the full proper, primary-sheet-preserving stabilizer of a Salem record $`I_a\perp M_i`$, an orthogonal integral direct sum of its binary ideal and quaternion norm lattice. Let $`\rho_{a,i}`$ be the supremum of radii of embedded open tubes about this single geodesic, allowing its own pointwise stabilizer in the orbifold. Work with lifts of distinct axes when measuring returns. Every positive original-cusp quaternion Fourier index supplies an explicit upper bound for $`\rho_{a,i}`$ on all records where its coefficient is nonzero. This gives a filtration of the **unsmoothed** period adjoint by coefficient rows for which one can bound the individual collars.

## Doubling any perpendicular

If distinct lifts $`A,B`$ have a common perpendicular of positive length $`t`$, there is a self-return of $`A`$ of length exactly $`2t`$. In the integral decomposition at $`B`$, the transformation $`s_B`$ is the identity on the binary plane and minus the identity on its quaternion complement. It preserves the full lattice, has determinant one and preserves the primary time sheet. At every point of $`B`$ it fixes the tangent and negates all normal vectors. It therefore extends the original perpendicular beyond its foot on $`B`$ by its reflected segment. The two ends lie on $`A`$ and $`s_B A`$, both perpendicular to the extended geodesic. They lie on distinct axes, since a geodesic cannot contain both endpoints of a positive perpendicular to itself. This proves the exact length assertion even for skew tangent directions. In particular the embedded radius of $`A`$ is at most $`t`$ even if the geodesic of $`B`$ is omitted. In a packet of pairwise ultraparallel lifts the radii $`\rho_{a,i}/2`$ are simultaneously feasible, since each of the two individual radii is bounded by the distance of any given pair of distinct lifts. Repeated labels use their individual self-return bounds. [Doubled perpendicular for inverse binary classes](returns-between-inverse-binary-classes.md). [Another self-return from pure translation](transferring-parallel-perpendiculars-to-self-returns.md).

For the principal common-unit-tangent count every incoming center in the marked four-space is the midpoint of the segment from the target center to its image under $`s_B`$. The latter is a genuine center of the original target label, with the same unit tangent. Uniqueness of the midpoint gives the finite-radius injection
```math
                      N_{ii}(2R)\ge N_i(R).                             \tag{ICR1}
```
These are raw center counts, with the origin omitted on both sides. Consequently for every marked component of the principal packet one also has $`c\,\mathbb E_\pi[V_4(\rho_{1,i}/2)\mid s]\le1`$. In this packing only common-unit-tangent centers are used; each positive separation among them has the doubling property. The disjoint open four-balls descend with volumes divided by the respective stabilizers. [Marked component volumes and packing](spectral-tail-of-the-unit-marked-perpendicular-count.md).

For bounded Salem measure and growing trace-field root discriminant, let $`D`$ be the trace-field discriminant and $`d`$ its degree. Apply the same doubling to the entire parallel-tangent count on the principal slice. The event $`\rho_{1,i}>\mathop{\rm arcosh}H`$ requires that this count vanish. Its relative variance bound gives
```math
 \Pr_\pi\{\rho_{1,i}>\mathop{\rm arcosh}H\}
      \le C_{B,K}^{2d}D^{3/2}/H^2,\qquad A_B^dD\le H\le D^K.           \tag{ICR2}
```
In particular the probability is at most $`D^{-1+2\eta+o_B(1)}`$ at $`H=D^{5/4-\eta}`$ for each fixed $`0<\eta<1/4`$. The individual positivity statement of ED1 gives $`\rho_{1,i}\le\mathop{\rm arcosh}(D^{3/2+\epsilon})`$ on every record for each fixed $`\epsilon>0`$ in sufficiently large degree. [Endpoint estimate ED1](endpoint-distribution-of-all-parallel-tangent-perpendiculars.md).

## A same-record return for every represented norm

Put $`y=\lambda-\lambda^{-1}`$ and $`\delta=y^2`$. Let $`t\in O_F`$ be totally positive and suppose $`z\in M_i`$ has $`N_B(z)=t`$. Choose a positive rational integer $`q_a`$ with $`q_aO_E\subset I_a\subset q_a^{-1}O_E`$, taking one in the principal case. The field $`L_t=F(\sqrt{\delta t})`$ has two real places over the primary embedding and is imaginary elsewhere. Its norm-one units have rank one by Dirichlet's unit theorem: the ordinary unit ranks of $`L_t`$ and $`F`$ are $`d`$ and $`d-1`$, and norms contain the squares of base units. Choose the order $`\mathcal O=O_F[\sqrt{\delta t}]`$. There is a norm-one unit
```math
 \epsilon=u+v\sqrt{\delta t}\in\mathcal O,\qquad
 \epsilon\equiv1\bmod 2q_a^2\delta t\,\mathcal O,\qquad \epsilon_0>1 .
```
Indeed, if $`\mathfrak f`$ is a nonzero conductor for this order, a power of an infinite-order relative unit is one modulo $`2q_a^2\delta t\,\mathfrak f`$ by finiteness of the residue group. Take its square or inverse as needed. The least positive $`\ell_a(t)=\log\epsilon_0`$ satisfying these conditions exists by the rank-one unit lattice. [Milne, *Algebraic Number Theory*, Theorem 5.1](https://www.jmilne.org/math/CourseNotes/ANT.pdf#page=87).

On the plane spanned by $`y,z`$ use the transformation
```math
 g(y)=u y+\delta v z,\qquad g(z)=t v y+u z,
 \qquad g|_{\langle y,z\rangle^\perp}=1 .
```
Its determinant is $`u^2-\delta t v^2=1`$ and it preserves the form, whose two coefficients on this plane are $`-\delta,t`$. It fixes the rational vector $`1_E`$. For an integral vector of the principal lattice, its projection onto the plane has coefficients $`\alpha=-B(x,y)/(2\delta)`$ and $`\beta=B(x,z)/(2t)`$, with $`B`$ the full integral polar form. The coefficients of $`(g-1)x`$ are $`(u-1)\alpha+t v\beta`$ and $`\delta v\alpha+(u-1)\beta`$; both belong to $`q_a^2 O_F`$ by the congruence. The inverse replaces $`v`$ by $`-v`$. Hence the map and its inverse preserve the principal lattice and, by the two inclusions for $`I_a`$, the actual lattice $`I_a\perp M_i`$. It preserves the time sheet since $`u_0>1`$.

The future point on the timelike line $`Fy`$ is moved to a point at distance $`\mathop{\rm arcosh} u_0=\log\epsilon_0`$ in the four-space perpendicular to the shared tangent $`1_E`$. These are distinct feet of the original geodesic and its image under an isometry of its own full-level lattice. Therefore
```math
 n_i(t):=\#\{z\in M_i:N_B(z)=t\}>0
       \quad\Longrightarrow\quad \rho_{a,i}\le \ell_a(t)/2 .           \tag{ICR3}
```
This is a genuine self-return at the stated length on every representing record. Its construction requires only $`F,\delta,t,q_a`$ to choose the unit. The relative regulator of the maximal order alone omits the index of the sufficient congruence subgroup used here.

## Which congruence periods can be short?

There is a geometric lower bound for every integral boost on this plane, including one obtained with a weaker sufficient congruence. Write $`L=\log\lambda`$ and let $`\ell`$ be its length. Multiplication by $`\lambda`$ on the original binary plane and this boost preserve the rational three-space spanned by $`1_E,y,z`$ and fix its orthogonal complement pointwise. They generate a discrete subgroup on its primary hyperbolic plane. Indeed the full integral group is discrete at the primary real place since all other real factors are compact, and the inclusion of the subgroup acting trivially on the complement is a closed embedding. The two hyperbolic axes cross orthogonally at the future point on $`Fy`$, so the subgroup is nonelementary. In $`\mathrm{SL}_2(\mathbb R)`$ take the first translation diagonal with entries $`e^{\pm L/2}`$ and the second with diagonal entries $`\cosh(\ell/2)`$ and off-diagonal entries $`\sinh(\ell/2)`$. Direct multiplication gives the commutator trace $`2-4\sinh^2(L/2)\sinh^2(\ell/2)`$. Jørgensen's discreteness inequality yields
```math
                     2\sinh(L/2)\cosh(\ell/2)\ge1.                       \tag{ICR5}
```
This argument also works directly on the rank-three lattice $`O_E\perp\langle t\rangle`$ for every totally positive integral $`t`$ and every Salem trace degree. Taking the generator of the last line as $`z`$ gives the same congruence-unit construction. [Jørgensen, *On Discrete Groups of Möbius Transformations*](https://doi.org/10.2307/2373814).

For the explicit sufficient congruence defining $`\ell_a(t)`$ there are two further arithmetic restrictions. At each compact place $`|u_\sigma|<1`$. Thus the norm divisibility $`2^d q_a^{2d}|N(\delta)|N(t)\mid |N(u-1)|`$ gives
```math
       \sinh^2(\ell_a(t)/2)\ge q_a^{2d}|N(\delta)|N(t).
```
Moreover $`\epsilon`$ is itself a Salem number of degree $`2d`$. The half-trace $`u`$ generates $`F`$ because its unique embedding greater than one cannot have two extensions from a proper totally real subfield. The unit lies outside $`F`$ and generates the quadratic extension over it. Since $`\epsilon\equiv1\bmod 2O_{L_t}`$, RO3 gives $`\ell_a(t)\ge(d/2)\log5`$. This exhibits a degree-scale delay before the explicit unit periods can contribute to the filtration. In the norm-one sector ER1 gives a more economical integral rotation using the half-trace of a Salem power. [Congruence estimate RO3](ramification-weighted-residue-orders.md#a-numerical-gap-when-a-power-returns-modulo-two-everywhere). [Explicit half-trace return ER1](explicit-returns-of-the-principal-salem-axis.md).

## An arithmetic bound for the unsmoothed weighted period

In the finite-dimensional space of quaternion labels with genus probability define $`\Pi_{a,r}`$ as orthogonal projection onto the span of the **uncentered** columns $`(n_i(t))_i`$ for which $`\ell_a(t)\le2r`$. By ICR3 every vector in this space vanishes on individually admissible collars larger than $`r`$. Let $`p_i=(\mathcal T_{\rm c}^*g)_{a,i}`$ be any binary slice of the actual centered period adjoint, and fix any marked quaternion spinor label $`s`$ from SCV1. For $`a\ne1`$ this is conditioning by the quaternion label defined using the principal unit-marking. Equality of the two-test Gram matrices also holds for this slice and for the norm rows; it applies to their joint span. Hence
```math
 \mathbb E_\pi[|p_i|^2\mathbf{1}_{\rho_{a,i}>r}\mid s]
       \le\|(I-\Pi_{a,r})p\|_\pi^2 .                                    \tag{ICR4}
```
The proof restricts $`p-\Pi_{a,r}p`$ to the indicated set and then drops the indicator. For any increasing differentiable tube weight with $`A(0)=0`$, layer-cake integration bounds $`\mathbb E_\pi[A(\rho_{a,i})|p_i|^2\mid s]`$ by the integral of the right side against $`A'(r)\,dr`$. This also bounds every permitted physical assignment below the individual radii. [Cross-chart and coefficient covariance SCV2](spinor-component-energy-of-the-quaternion-period.md). [Explicit projections for selected perpendicular shells](shell-counts-in-the-centered-period-adjoint.md).

For each fixed field the right side eventually vanishes. At the original cusp the scalar quaternion theta functions have constant one and positive-index coefficient rows $`n_i(t)`$, at frequencies $`4t`$ for the actual lattice $`2M_i`$. The Gaussian and normalization are common to the records. If a linear combination annihilates all positive-index coefficients, its holomorphic modular form is constant. The only constant form of positive parallel weight on the congruence subgroup is zero, as seen by applying a lower unipotent with nonzero entry in a sufficiently deep principal level. Thus the constant row and all evaluation vectors lie in the span of the positive norm rows. Strong approximation identifies every chart of this common scalar form with the original connected archimedean quotient. Multiplication by the fixed binary section and pairing with an output preserves such relations. Centering also stays in this span because it contains the constant row. Finitely many positive norm rows therefore suffice for every actual adjoint at this field, and each has finite $`\ell_a(t)`$. The remaining quantitative question is the decay of the residual in ICR4, with its tube weight, as the field and the congruence-unit periods vary.
