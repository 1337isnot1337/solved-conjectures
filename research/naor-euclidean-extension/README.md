# A limitation of radial averaging for Lipschitz extension

Research draft for https://github.com/1337isnot1337/solved-conjectures/issues/3040.
The question is the Euclidean part of Naor's Question 16 at https://arxiv.org/pdf/2112.11523v5#page=11.
The known bounds on the extension modulus for arbitrary subsets are of orders $`d^{1/4}`$ and $`\sqrt d`$. This argument leaves those bounds unchanged.

## Statement

Let $`q`$ select a nearest point of a nonempty closed subset $`A`$ of Euclidean $`d`$-space, with measurable tie breaking. Given $`f:A\to Y`$, consider extensions that at every $`x\notin A`$ have the form

```math
 F(x)=\mathbb E f(q(x+R_x\Theta)), \qquad (1)
```

where $`\Theta`$ is uniform on the unit sphere and $`R_x\ge 0`$ is independent of $`\Theta`$. The law of the radius can depend on the point, the set and the data. This includes Gaussian smoothing with any choice of bandwidth.

**Proposition.** In every dimension $`d\ge 2`$ there is a finite set $`A`$ with the following properties.

- Every 1-Lipschitz map on $`A`$ to any Banach space has an extension with Lipschitz constant at most 128.
- Some 1-Lipschitz map $`f:A\to\ell_\infty^2`$ forces every extension of the form (1) to have Lipschitz constant at least $`c\sqrt d`$ for a universal $`c>0`$.

There is also an unbounded closed example with real-valued data alone. In that case the same lower bound holds for the smoothing on two points of the complement, even without requiring the prescribed trace. The convex hull of the unbounded example is the whole space.

## The shells and their extension cost

Put $`\eta=1/16`$. Take a maximal antipodally symmetric $`\eta`$-separated set $`C`$ on the unit sphere in Euclidean distance. Compactness gives finiteness. By symmetry and maximality it covers the sphere to radius $`\eta`$. Choose the least power of two $`B\ge16\sqrt d`$ and set

```math
 A=\{2^j b:b\in C,\quad j=0,1,\ldots,\log_2 B\}.
```

Two distinct points $`a,a'\in A`$ have distance at least $`\eta\max(|a|,|a'|)`$, by separation on one shell and by radial spacing on different shells.

For a 1-Lipschitz map $`g`$ into a Banach space choose $`a_0\in C`$. Start with the constant $`g(a_0)`$ and add, for each $`a\in A`$,

```math
 \left(1-\frac{|x-a|}{\rho_a}\right)_+
 (g(a)-g(a_0)),\qquad \rho_a=\frac{\eta|a|}{4}.
```

The balls have disjoint interiors. Each summand has Lipschitz constant at most $`2|a|/\rho_a=128`$. For points in distinct balls the sum of their distances to the respective complements is at most their distance apart, by the segment between them. This proves the same bound for the extension. The argument also works for infinitely many dyadic shells extending to infinity.

## A direction visible on many meridians

Let $`b(z)\in C`$ be the direction of the selected nearest point $`q(z)`$. It maximizes $`z\cdot b`$ by comparison on the selected shell. At zero take $`b(0)=q(0)`$. Write

```math
 H(z)=\max_{b\in C} z\cdot b\ge(1-\eta^2/2)|z|,
 \qquad \tau=\frac1{2\sqrt d}.
```

We choose a unit vector $`v`$ not perpendicular to any element of $`C`$. Define $`\sigma(z)=\mathop{\mathrm{sign}}(v\cdot b(z))`$. We claim that $`v`$ can be chosen so that for every $`s>0`$,

```math
 \Pr\big[\sigma(\Theta)=-1,\ \sigma(\Theta+sv)=1\big]
 \ge \frac{\sqrt d}{48}\min(s,\tau). \qquad (2)
```

First choose $`v`$ uniformly and, conditionally, $`u`$ uniformly on the unit sphere in its orthogonal complement. Put

```math
 \theta(t)=\sqrt{1-t^2}\,u+tv.
```

Conditional on $`\theta(\pm\tau)=\theta`$, rotational invariance gives $`v=\pm\tau\theta+\sqrt{1-\tau^2}\,u'`$, with $`u'`$ uniform in the unit sphere perpendicular to $`\theta`$. The conditional mean of $`v\cdot b(\theta)`$ therefore has the indicated sign and magnitude at least $`\tau/2`$. Its conditional variance is at most $`\eta^2/(d-1)`$, since the perpendicular component of $`b(\theta)`$ has length at most $`\eta`$. Chebyshev's inequality bounds the wrong-sign probability by

```math
 \frac{4\eta^2}{(d-1)\tau^2}
 =\frac{16\eta^2d}{d-1}\le\frac18.
```

Thus we may fix a generic $`v`$ for which at least half the meridians have the indicated signs at both endpoints. We can also discard endpoint ties, which have joint probability zero.

For each such meridian the sign of the maximizing slope in $`\max_{b\in C}(u+w v)\cdot b`$ switches from negative to positive once, since the maximizing slopes are nondecreasing in $`w`$. At $`\theta(t)`$ the parameter is $`w(t)=t/\sqrt{1-t^2}`$. Write $`t_0\in[-\tau,\tau]`$ for the switch. At $`\theta(t)+sv`$ the parameter increases by at least $`s`$. For

```math
 t_0-\min(s,\tau)/3 \lt t \lt t_0
```

we have $`|t|\le 2/(3\sqrt d)`$, where $`w'(t)\le2`$. Hence every such $`t`$ gives the desired change of sign.

For a uniform direction $`\Theta=\theta(t)`$ at fixed $`v`$, the parameter $`t`$ is independent of $`u`$ and has density proportional to $`(1-t^2)^{(d-3)/2}`$. On this interval the density is at least $`\sqrt d/8`$. Indeed the numerator is at least $`7/9`$ by Bernoulli's inequality applied with exponent $`d/2`$. The normalizing integral is at most $`\sqrt{2\pi/(d-3)}\le\sqrt{8\pi/d}`$ for $`d\ge4`$ by Gaussian comparison, and is $`\pi`$ and 2 for $`d=2,3`$, respectively. Multiplying the bounds proves (2).

## Every radius gives a bias of the same sign

Write $`q(z)=r(z)b(z)`$. Minimizing squared distance first over directions and then over radii shows that $`r(z)`$ is a nearest available radius to $`H(z)`$. In particular,

```math
 r(z)\ge\max\big(1,\min(B,|z|/3)\big).
```

Indeed, below the largest radius the selected dyadic value is at least two thirds of $`H(z)`$ whenever the latter exceeds one. Use the data

```math
 f(rb)=\left(\frac{\eta}{2}r\mathop{\mathrm{sign}}(b\cdot v),\ r\right).
```

The separation bound proves that the first coordinate is 1-Lipschitz, and so is the radius. Use the maximum norm in the target.

Along any line in direction $`v`$ the first coordinate of $`f(q(z))`$ is nondecreasing. While the maximizing slope is negative, $`H`$ decreases, so the negative signed radius increases weakly. While the slope is positive, $`H`$ increases. A change of slope sign only increases the signed radius. This argument permits either choice at ties.

Fix $`R>0`$. At $`z=R\Theta`$ the expected first coordinate vanishes by oddness. The nearest point is unique almost surely since the bisectors are hyperplanes. At $`z+\tau v`$, the first coordinate has increased by at least $`\eta r(z)/2`$ on the event in (2) with $`s=\tau/R`$. Thus for $`0\lt R\le B`$,

```math
 \mathbb E f_1(q(R\Theta+\tau v))
 \ge\frac{\eta}{2}\max(1,R/3)
       \frac{\sqrt d}{48}\min(\tau/R,\tau)
 \ge \frac{\eta}{576}. \qquad (3)
```

For $`R>B`$ the expectation is nonnegative. At $`R=0`$ the first coordinate is $`\eta/2`$. For the shift $`-\tau v`$ the inequalities reverse with opposite signs by symmetry.

At either test point $`x=\pm\tau v`$, if $`\Pr[R_x>B]\ge 1/2`$, the expected second coordinate is at least $`B/12`$, since $`|R_x\Theta+x|>B/2`$ on that event. Comparing with $`a_0`$, at distance at most two and with second coordinate one, forces a Lipschitz constant at least $`(B/12-1)/2\ge\sqrt d/6`$. Otherwise at each of the two test points half or more of the mass satisfies (3) or its negative counterpart. The first coordinates then differ by at least $`\eta/576`$ over distance $`1/\sqrt d`$. This proves the finite assertion.

For the unbounded example take all dyadic radii starting at one. The convex hull is the full space because $`H(z)\ge |z|/2`$ implies that the hull of each shell contains the ball of half its radius. Now (3) holds at every finite radius, so the first coordinate alone suffices whenever the expectations defining (1) exist.

## Scope

Ma's Gaussian smoothing and correction for Euclidean nets uses separation and covering, as well as an optional projection onto a convex set. See https://doi.org/10.5281/zenodo.24771428, Theorems 1 and 2. The proposition treats (1) exactly. It leaves open other rounding maps, smoothing that depends on direction, and corrections on the complement. In particular, the exhibited sets themselves have uniformly bounded extension cost.

OpenAI Codex developed this argument for Cinna Davis. On 27 December 2026 a separate Codex session checked the draft with SHA256 `07eb0a1a9460b5d058fbec6430901ecdb18f727cdb664c5ffa5491800da6795e`. The reviewer checked (2) including dimension two, ties and zero radius, the passage to arbitrary radius laws, the finite cutoff and the scalar example. The only subsequent mathematical clarification specifies the direction chosen at a tie. This was a written argument check, with priority and formal verification outside its scope.
