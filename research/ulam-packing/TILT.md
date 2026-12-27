# A partial translation and a fourth-order constraint on correlations

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/3036>.
OpenAI Codex developed this argument for the project directed by Cinna Davis.
A separate OpenAI Codex session checked this partial result on
27 December 2026, taking the restricted phase law as given.

Use the setting, conditional product law (1) and compatible space
$`D_M`$ of <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/PLANE-SHIFTS.md>.
Work in one admissible component. Write $`H`$ for the orthogonal
projection onto $`D_M`$ in the direct sum of the six tangent planes.
Take distinct labels $`i,j`$ and denote the four remaining labels by
$`R_*`$. Use the maps $`T_r=P_r|_M`$ from the common plane $`M`$ to the
respective tangent planes, for every label $`r`$. Fix a unit direction
$`e`$ in the plane tangent at $`u_j`$ and $`0<c<1`$. Define there

```math
 L=I-(1-c)ee^{\mathsf T},\qquad
 B_j=I-L^2+L H_{jj} L,\qquad
 \theta=(1-c)/c .
```

For either sign write $`U_r`$ for the corresponding envelope, $`p_r`$
for its gradient at zero, $`q_r`$ for the conditional mean of that
gradient on the restricted phase list at $`r`$, and
$`\Sigma_r=\mathbb E[q_r q_r^{\mathsf T}]`$. Use the trace pairing of
two real matrices $`\langle A,B\rangle=\operatorname{tr}(A^{\mathsf T}B)`$.
Write $`M_i^\pm`$ for the essential supremum of $`U_i(0)`$ for the
sign in use.

Consider a symmetric positive semidefinite block matrix $`D`$ on
the direct sum over $`r\in R_*`$ of the tensor product of the tangent
plane at $`u_r`$ with that at $`u_j`$. The off-diagonal restrictions on
$`D`$ are the following identities, for all distinct $`r,s\in R_*`$
and all $`v\in M`$,

```math
 \left(T_rv\otimes T_jv\right)^{\mathsf T}
 \left(D_{rs}+H_{rs}\otimes ee^{\mathsf T}\right)
 \left(T_sv\otimes T_jv\right)=0 .
\tag{1}
```

Each is an identity of degree four in two real variables, hence
requires checking just five coefficients. The zero matrix need not
satisfy (1). One admissible choice is the restriction of
$`(I-H)\otimes ee^{\mathsf T}`$ to these four labels.

**Claim.** For every such $`D`$, at each sign one has

```math
\begin{aligned}
12\ \ge\ & M_i^\pm+\sum_{r\ne i}\mathbb E U_r(0)
       +\mathbb E[p_j^{\mathsf T} B_j p_j]\\
 &+\sum_{r\in R_*}
 \left(\langle H_{rr},\Sigma_r\rangle
             -\theta\langle D_{rr},\Sigma_r\otimes I\rangle\right).
\end{aligned}
\tag{2}
```

The matrix $`B_j`$ is positive semidefinite, so the term at $`j`$
may also be replaced by $`\langle B_j,\Sigma_j\rangle`$.
Relative to the projection $`H_{jj}`$ the diagonal entry in
direction $`e`$ increases by $`(1-c^2)(1-e^{\mathsf T}H_{jj}e)`$,
the perpendicular diagonal entry stays the same and the mixed
entries are multiplied by $`c`$.

## 1. Two retained fields

Condition on the restricted lists and the full fields at $`i,j`$.
Write $`V_r(y)`$ for the conditional mean given its own list of
$`U_r(y)`$ at $`r\in R_*`$. Almost surely in these data,

```math
 12\ge U_i(y_i)+U_j(y_j)+\sum_{r\in R_*}V_r(y_r)
 \quad(y\in D_M).
\tag{3}
```

For a fixed $`y`$ translate the original fields by the negatives
of the six displacements. The original bound at zero becomes
the desired bound at $`y`$ before conditioning. The joint distribution
of the lists and any three fields is unchanged by this translation,
by (1) of the plane shift argument and compatibility. Each summand
uses at most one more field than the retained two. Thus conditioning
gives (3) for this $`y`$ in the original law. A dense countable subset
and the common Lipschitz bound give simultaneous validity.
The other four terms have supporting paraboloids at zero with
slopes $`q_r`$ by averaging the individual inequalities.

## 2. A change of measure at the second contact

Write $`U=U_j`$. First use a smooth spatial convolution $`U_\epsilon`$
with a nonnegative approximate identity in this one summand.
The uniform error is $`o(1)`$, and the Hessian stays at least $`-I/2`$.
All higher derivatives are bounded at fixed positive $`\epsilon`$.
Put $`a=2(1-c)`$ and

```math
 W(x)=\inf_{t\in\mathbb R}
 \{U_\epsilon(x-te)+t^2/(2a)\}.
```

The minimizing displacement is unique by strict convexity.
The map $`Y(x)=x+a\partial_e U_\epsilon(x)e`$ is a smooth
bijection, since its derivative along each line in direction $`e`$
is at least $`c`$ and the displacement is bounded.
Its inverse is $`X(y)=y-a\partial_e W(y)e`$, by the first-order
condition and differentiation at the minimizer. These formulas
also give smoothness and bounded derivatives of $`W`$ at fixed
$`\epsilon,c`$. Moreover

```math
 C=I+2c\nabla^2 W\succeq0,\quad
 f=\det D X=1-a\partial_{ee} W,\quad
 g=e^{\mathsf T}C e,\quad cf+(1-c)g=1 .
\tag{4}
```

Indeed adding $`|x|^2/(4c)`$ to the expression defining $`W`$
makes it jointly convex in $`x,t`$. The possibly negative quadratic
part is bounded from below in Hessian by that of
$`-|x-te|^2/4+t^2/(2a)+|x|^2/(4c)`$, which is convex by completing
the square. Stationarity gives $`\mathbb E C=I`$, so $`f(0),g(0)`$
are nonnegative densities of mean one.

Tilting the law of field $`j`$ by $`f(0)`$ makes the translated field
with argument shift $`X(0)`$ have its original law. To check this,
take a bounded observable of the translated field and average the
identity over $`y`$ in a large square, with weight $`f(y)`$ and shift
$`X(y)`$. By stationarity the expected weighted average equals the
expectation at zero. Change variables $`x=X(y)`$ and use the bounded
displacements of both inverse maps. Only a boundary strip of
vanishing relative area is lost or added, proving the assertion.

In (3) tilt by $`f(0)`$ and write $`p`$ for the gradient of
$`U_\epsilon`$ at $`X(0)`$. Since $`X(0)=-a(p\cdot e)e`$, the supporting
paraboloid of $`U_\epsilon`$ there yields

```math
 U_j(y_j)\ge U_\epsilon(X(0))+
 (1-c^2)(p\cdot e)^2+(Lp)\cdot y_j-|y_j|^2/4-o(1).
\tag{5}
```

Use the usual supporting paraboloids for all other terms.
Optimizing the sum over $`y\in D_M`$ gives the squared length
of the projection by $`H`$ of the slope vector.

## 3. The complementary density

Take a positive-probability event $`A`$ depending only on field $`i`$
where its value $`U_i(0)`$ is within $`\delta`$ of its essential
supremum. Its slope has norm at most $`\sqrt\delta`$ by the
four-contact gradient bound. All terms involving that slope in
the square just obtained cost $`O(\sqrt\delta)`$ in total.

Write $`\mathbb E_A`$ for expectation conditioned on $`A`$ in the
original law. Average the optimized bound with $`\mathbb E_A f(0)`$,
that is, the conditional measure multiplied by $`f(0)`$. The law
on field $`j`$ is the indicated tilted law by independence. For
any one $`r\in R_*`$ its individual law is unchanged, and it is
independent of field $`j`$ under this tilted conditional measure,
by triple independence. In particular all mixed slope terms
involving $`p`$ and $`q_r`$ have expectation zero. The diagonal
contribution at $`j`$, including the increment in (5), becomes

```math
 \mathbb E[\nabla U_\epsilon(0)^{\mathsf T} B_j
                       \nabla U_\epsilon(0)].
```

For distinct $`r,s`$ in $`R_*`$, $`\mathbb E_A[q_r q_s^{\mathsf T}]=0`$
by triple independence and centering. Thus the mixed covariance
with weight $`f(0)`$ is $`-\theta`$ times that with weight $`g(0)`$
by (4). Introduce the block matrix

```math
 Z_{rs}=\mathbb E_A[q_r q_s^{\mathsf T}\otimes C(0)] .
```

This is positive semidefinite by (4). Its diagonal blocks are
$`\Sigma_r\otimes I`$ by triple independence. For $`r\ne s`$ we
claim that $`Z_{rs}`$ lies in the real linear span of

```math
 (T_rv\otimes T_jv)(T_sv\otimes T_jv)^{\mathsf T},
 \qquad v\in M .
\tag{6}
```

Given this, positivity of the trace pairing of $`D`$ with $`Z`$
and (1) give

```math
\begin{aligned}
 \sum_{r\ne s\in R_*}\mathbb E_A[g(0) q_r^{\mathsf T}H_{rs} q_s]
 &= -\sum_{r\ne s\in R_*}\langle D_{rs},Z_{rs}\rangle\\
 &\le \sum_{r\in R_*}\langle D_{rr},\Sigma_r\otimes I\rangle .
\end{aligned}
```

The sums are over ordered distinct pairs. This gives exactly
the subtracted terms of (2). Let $`\delta`$ and then $`\epsilon`$
decrease to zero. Spatial smoothing gives convergence at
differentiability points for the gradients here by uniform
semiconvexity. Such points have full probability at the origin,
and the gradients are uniformly bounded. This proves (2) once
(6) is established.

## 4. Why only binary quartics enter (6)

For the numerator defining $`Z_{rs}`$ first condition on all
restricted lists. The indicator of $`A`$ and the entries of $`C(0)`$
may be replaced by their individual conditional means on their
own restricted lists. This uses the two-field case of the product
law. The $`q_r,q_s`$ are already measurable on their respective lists.
The identity term in $`C`$ contributes zero for the distinct pair.

On each marginal list the projection of a gradient at a nonzero
label $`v`$ is a scalar multiple of $`T_r v`$, in the sense of its
vector Fourier coefficient. Indeed translating by $`y`$ multiplies
the character by $`\exp(\mathrm i\, y\cdot T_rv)`$. Take the Fourier
coefficient of the translated envelope and differentiate at zero
using bounded difference quotients. The gradient coefficient at
zero label vanishes. The identical argument for the Hessian of
$`W`$ at contact $`j`$ gives a scalar multiple of
$`(T_jv)(T_jv)^{\mathsf T}`$, with zero coefficient at the zero label.
The bounded derivatives for fixed $`\epsilon,c`$ justify this calculation.

For a nonzero integral of a character product the Haar law requires
$`\sum_{k\in\{i,j,r,s\}} v_k x_k^{\mathsf T}=0`$.
Any three reference directions are independent. Thus either all
labels vanish or all are real multiples of a single $`v\in M`$.
The all-zero term has zero contribution. The other terms give
precisely matrices in the complex span of (6).

For completeness pass from characters to the four bounded
observables by successive $`L^2`$ limits, first fixing finite
expansions for the other three and then removing each restriction
in turn. At each limit the other factors are bounded functions,
and the marginal law is unchanged by passage to the joint Haar
space. Use the ordinary finite partial sums of the individual
Fourier expansions when a field has a derivative restriction.
Each vector or matrix coefficient then retains its indicated form.
The span in (6) is finite-dimensional and closed, and taking real
parts finishes the proof.
