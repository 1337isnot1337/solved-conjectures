# What word entropy can certify inside the Salem binary zonotope

Fix a Salem number $`1\lt\beta\lt\sqrt2`$ of degree $`d`$. Write $`H=\ln\beta`$ and $`u=d-2`$. In the $`u`$ real dimensions of its unit-circle embeddings choose one member of each complex conjugate pair. For independent uniform phases $`U=(e^{i\theta_j})_{j\le u/2}`$ define the pressure, the limiting neutral zonotope and the entropy superlevel set by

```math
 \Psi(t)=\mathbb E\ln(1+e^{\langle t,U\rangle}),\qquad
 h_Z(w)=\tfrac12\mathbb E|\langle w,U\rangle|,\qquad
 C_H=\{v:\Psi(t)-\langle t,v\rangle\ge H\ \text{for all }t\}.             \tag{1}
```

All inner products are real. For the centered width-$`n`$ window, divide neutral sums by $`n`$. The full normalized convex hull tends to $`I^2\times Z`$, where $`I=[0,\beta/(\beta-1)]`$ and the real coordinates have the normalizations in the [convex-hull counting theorem](how-much-of-the-salem-binary-zonotope-remains-unoccupied.md). At all sufficiently small $`H`$ and with absolute positive constants,

```math
 (1-C H^2)Z\ \subseteq\ C_H\ \subseteq
 \left(1-\frac{c H^2}{\ln(2/H)}\right) Z .                             \tag{2}
```

Consequently $`\mathrm{vol}(C_H)/\mathrm{vol}(Z)\ge\exp(-C' u H^2)`$. This comparison loses only $`\exp(o(d))`$ in volume along a sequence with $`H\to0`$. Nevertheless every fixed source in the stated range has a positive-volume box strictly inside $`I^2\times C_H`$ in which the fraction of lattice points that are binary endpoints tends to zero exponentially with the width.

## A lower bound in every direction

For a unit vector $`w`$ write $`X=\langle w,U\rangle`$ and $`R=|\sum a_j e^{i\theta_j}|`$ with $`a_j=|w_j|`$. The random complex sum is rotationally invariant, has real part distributed as $`X`$, and has $`\mathbb E R^2=1`$. With probability at least $`3/4`$ it has radius at most two. Conditional on such a radius, the fraction of angles whose real part is at most $`v`$ in absolute value is at least $`c v`$ for $`0\lt v\le1`$, also at radius zero. Thus $`\mathbb P(|X|\le v)\ge c v`$. The second and fourth cosine moments give $`\mathbb E X^2=1/2`$ and $`\mathbb E X^4\le3/4`$. Hölder's inequality therefore bounds $`h_Z(w)`$ below by an absolute constant. For $`q\ge0`$ we have

```math
 \Psi(qw)-q h_Z(w)=\mathbb E\ln(1+e^{-q|X|})\ge \frac{c}{1+q}.          \tag{3}
```

This follows by restricting to $`|X|\le1/(1+q)`$. For $`v\in(1-\kappa)Z`$, (3) gives $`\Psi(qw)-q\langle w,v\rangle\ge c(\kappa q+1/(1+q))\ge c'\sqrt\kappa`$ when $`0\lt\kappa\le1`$. Taking $`\kappa=C H^2`$ proves the first inclusion. For the second, the upper bound in (6) of the convex-hull theorem gives a remainder of at most $`H/2`$ at $`q=C_0\ln(2/H)/H`$. Equation (1) forces a deficit of at least $`H/(2q)`$ from $`h_Z(w)`$ in every direction. Since $`h_Z(w)\le1/(2\sqrt2)`$, this proves the second inclusion.

## One native equality excludes an interior cap

Let $`e_1`$ denote the first neutral real axis. Set $`\psi(t)=\Psi(t e_1)`$ and $`s_0(a)=\inf_{t\ge0}(\psi(t)-ta)`$. As in (4) of the convex-hull theorem, there are unique $`0\lt a_H\lt1/\pi`$ and $`t_H>0`$ such that $`s_0(a_H)=H`$ and $`\psi'(t_H)=a_H`$. Choose two different binary blocks of some common width $`b`$ with the same value at $`\beta`$. They exist since the number of different values at width $`b`$ is at most $`O_\beta(\beta^b b^u)`$ by lattice counting, and $`\beta\lt2`$. Let $`A`$ be the lexicographically larger block when positions are read in increasing order. Put

```math
 \lambda=-\frac1b\ln\!\left(1-(1+e^{t_H})^{-b}\right)>0,\qquad
 a=a_H-\min\!\left(\frac{a_H}{2},\frac{\lambda}{2t_H}\right).          \tag{4}
```

Partition the positions into disjoint consecutive blocks of $`b`$ and one remainder. The first representative of each distinct endpoint in lexicographic order omits $`A`$ in every complete block, since substitution of the other block preserves the value at every embedding. Under the independent tilt with parameter $`t_H`$ in direction $`e_1`$ each prescribed digit has probability at least $`(1+e^{t_H})^{-1}`$. Thus the probability of omitting $`A`$ in all complete blocks is at most $`\exp(-\lambda n+O_\beta(1))`$, with the two blocks fixed. Multiplying by the unrestricted word partition function and undoing the tilt on the event with projection at least $`na`$ bounds the number of distinct native endpoints in this cap by

```math
 \exp\{n(\psi(t_H)-t_Ha-\lambda+o(1))\}
 \ \le\ \exp\{n(H-\lambda/2+o(1))\}.                                  \tag{5}
```

The point $`a_H e_1`$ belongs to $`C_H`$. Indeed independence and reflection symmetry give $`\nabla\Psi(t_H e_1)=a_H e_1`$, so the tangent-plane inequality verifies every constraint in (1) there. The origin is interior for every $`H\lt\ln2`$ because $`\Psi(t)\ge\max(\ln2,h_Z(t))`$ by Jensen's inequality and the positive-part bound, respectively. Taking a convex combination of these two bounds gives $`(1-H/\ln2)Z\subseteq C_H`$. Convexity now puts $`(a+a_H)e_1/2`$ strictly inside $`C_H`$. Choose a small closed box around this point whose first neutral real part exceeds $`a`$, and choose fixed intervals inside each copy of $`I`$. The resulting box has $`\asymp_\beta \beta^{n-1}n^u`$ order points in the original coordinates, while (5) bounds its represented points by $`\exp[n(H-\lambda/2+o(1))]`$. Here the source and the chosen box are fixed before the width tends to infinity.
