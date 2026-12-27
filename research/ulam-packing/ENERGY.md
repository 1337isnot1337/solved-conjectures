# How often the six tangent fields have to be dependent

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/3036>.
OpenAI Codex developed this argument for the project directed by Cinna Davis.
A separate OpenAI Codex session checked this partial result on 27 December 2026.

Use the limiting laws for bodies of constant width in
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/LIMIT.md>.
The mean of the total gradient energy over the ergodic components
there is twelve. Here we give an upper bound within components and
a lower bound on the probability of dependence.

**Theorem.** For almost every component its energy satisfies

```math
E=\sum_{i=1}^6 \mathbb E|\nabla\phi_i(0)|^2 \le \frac{1224}{91}.
```

The probability of a component whose joint field law differs from
the product of its marginals is at least $`103/133`$. In particular
it is greater than three quarters. We use the two estimates (3) at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/TRANSFER.md>.
The probability estimate uses the uniform rotation before
decomposition, beyond the inequalities within each component.

## 1. Two projections at each contact

Write $`u_i=Rx_i`$ as before and let $`n=R e_3`$ be the rotated layer
normal. At $`u_i`$ use an orthonormal basis of the tangent plane given by

```math
m_i=\sqrt3\left(n-(u_i\cdot n)u_i\right),\qquad
l_i=u_i\times m_i.
```

The projection $`P`$ in the shift estimates is onto the space of tuples
$`(h\times u_i)_i`$ with $`h\in\mathbb R^3`$. For the additional shifts
it suffices here to use the single vector $`v`$ given by

```math
v_i=R\,\mathrm{diag}(2,2,-1)x_i=2u_i-3(u_i\cdot n)n.
```

It is tangent since $`(u_i\cdot n)^2=2/3`$. It meets the phase
condition for the matrix $`A=R\,\mathrm{diag}(2,2,-1)`$, whatever
the label groups. It is orthogonal to the first space since
$`\sum_i u_i\times v_i=0`$ by summing over the three pairs.
Thus we may use the projection $`Q`$ onto the span of $`v`$ as in
the shift estimates, restricting the additional space to this line.

For the inclusion $`\iota_i`$ of one tangent plane, direct calculation
gives

```math
\begin{aligned}
|P\iota_i(sm_i+t l_i)|^2&=s^2/5+3t^2/10,
\\ |Q\iota_i(sm_i+t l_i)|^2&=s^2/6.
\end{aligned}
\tag{1}
```

Indeed the Gram matrix of $`h\mapsto(h\times u_i)_i`$ has eigenvalue
five on $`n^\perp`$ and two along $`n`$, since
$`\sum_i u_i u_i^{\mathsf T}=I+3nn^{\mathsf T}`$. Its adjoint on a
single summand takes $`sm_i+t l_i`$ to $`s l_i-t m_i`$.
Use the inverse Gram matrix on this vector and
$`(m_i\cdot n)^2=1/3`$ for the first identity. For the second,
$`v_i`$ is parallel to $`m_i`$ with squared norm two at each index.

## 2. Averaging the choices of contacts

Use $`p_i^+=\nabla S_i(0)`$ and $`p_i^-=-\nabla I_i(0)`$ as in the
shift estimates. Define

```math
\begin{aligned}
X&=\tfrac12\sum_{i,\pm}\mathbb E[(m_i\cdot p_i^\pm)^2],
\\ Y&=\tfrac12\sum_{i,\pm}\mathbb E[(m_i\cdot d_i^\pm)^2],\qquad
Z=\tfrac12\sum_{i,\pm}\mathbb E[(l_i\cdot d_i^\pm)^2],
\\ d_i^\pm&=p_i^\pm-\mathbb E[p_i^\pm\mid\mathcal Z_i].
\end{aligned}
```

The two signs have combined energy $`2E`$. Here $`\mathcal Z_i`$ is
the sigma-algebra of the common frequency phases at contact $`i`$,
using the fixed countable space $`W`$ of the phase theorem throughout.
By orthogonal projection, $`0\le Y\le X`$ and $`0\le Z\le E-X`$.

Take the average over the thirty ordered pairs in each of (3) of
the shift estimates. Each index is chosen first with probability
$`1/6`$, second with probability $`1/6`$ and omitted with probability
$`2/3`$. Formula (1) gives

```math
\begin{aligned}
12&\ge \tfrac{11}{12} E+X/18-Y/9,
\\ 12&\ge \tfrac56 E+2Y/15+Z/5 .
\end{aligned}
\tag{2}
```

In fact the first right hand side before simplification is

```math
E/2+E/6+\tfrac56\left(\tfrac3{10}E+X/15\right)
-\tfrac23\,Y/6.
```

In the first line of (2) use $`X\ge Y`$, and in the second use
$`Z\ge0`$. Weight the first line by $`12/17`$ and the second by $`5/17`$.
The terms in $`Y`$ cancel, giving $`12\ge(91/102)E`$ as claimed.

## 3. Averaging over the components

Instead weight the two original lines of (2) by $`3/4`$ and $`1/4`$.
We obtain

```math
12\ge F=\frac{43}{48}E+\frac{X}{24}-\frac{Y}{20}+\frac{Z}{20}.
\tag{3}
```

Write $`\mathbf E`$ for expectation over components, including $`R`$.
Then

```math
\mathbf E X=\tfrac12\mathbf E E=6,\qquad
\mathbf E Y=\mathbf E Z .
\tag{4}
```

Indeed the conditional distribution of each marginal component law
given $`R`$ depends only on $`u_i`$, as in Section 1 of
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/TRIPLE.md>.
For a fixed marginal law and $`u_i`$, the two second-moment matrices
of the gradients and of their residuals depend on no further part
of $`R`$. In particular the frequencies used in the conditional
expectation are given by the fixed $`W`$ and the marginal frequency
set alone. These matrices can be taken measurable. For the residuals
one subtracts the squared orthogonal projections onto the individual
characters labelled by $`w\in W`$, including the constant. More
precisely one subtracts the corresponding Gram matrices of the
projected scalar coordinates, using the countable orthogonal
expansion in the phase factor. Distinct labels give distinct
frequencies almost surely. These projections are given by the
measurable twisted mean ergodic averages of Section 2 of the same
reference, applied to the bounded gradient observables. Such
observables can be defined by pointwise limits of difference
quotients on the differentiability set and zero elsewhere.

Given $`u_i`$, the vector $`m_i`$ is uniform on its unit tangent circle
by the uniform azimuth of the rotation. Averaging either directional
second moment gives half the trace, proving (4). By (3) and (4),

```math
\mathbf E F=11,\qquad \mathbf E(12-F)=1 .
```

In a product component the essential extrema of the six fields at
zero can be approached simultaneously. Section 5 of the limit proof
therefore gives $`E\le8`$. In such a component

```math
F\le \frac{43}{48}E+\frac{X}{24}+\frac{E-X}{20}
\le\frac{227}{240}E\le\frac{227}{30}.
```

As $`12-F`$ is everywhere nonnegative up to a null set, the probability
of product components is at most $`1/(12-227/30)=30/133`$.
This proves the second claim. It does not rule out components
with several simultaneous frequency relations.
