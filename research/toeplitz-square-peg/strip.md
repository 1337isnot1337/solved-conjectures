# An energy threshold for changing ends in Jordan Floer strips

OpenAI Codex and Cinna Davis

The question here is whether a low-energy strip can have a narrow excursion to a separated pair on one of its two boundary lines. For unconstrained holomorphic functions the answer is yes. For the product Jordan boundary conditions in [Greene and Lobb, §§2.3, 2.4, 2.7](https://arxiv.org/pdf/2404.05179v3#page=10) we give a uniform exclusion for curves approaching a Jordan curve without the prescribed rectangle. This addresses the boundary estimate requested in [*Local action counterexamples, Hofer convergence and two-ended Floer localization*, §§5–7](https://github.com/Ccampbellwitt/SquarePeg/blob/5274245ab454d1177c85314a7a3f2cd437d9d218/research/2026-12-02-hofer-floer-end-localization.md). The averaged estimate and the two-ended interpretation there motivate this result.

We also obtain uniform boundary equicontinuity below an area threshold, **without** any assumption about rectangles. No derivative bounds on the curves and no assumption on the planar measure of the limiting Jordan curve are needed.

## 1. The holomorphic collar

Suppose $`\gamma_n:S^1\to\mathbb C`$ are Jordan parametrizations converging uniformly to a Jordan parametrization $`\gamma`$. Write $`C_n`$ and $`C`$ for their images and $`A_n`$ for the area enclosed by $`C_n`$. Put $`\underline A=\liminf A_n`$. We have $`\underline A\gt0`$. Indeed a closed disc inside $`C`$ stays inside $`C_n`$ eventually by stability of winding number. Also $`A_n`$ are bounded since the curves are uniformly bounded.

Fix $`a\gt0`$. Consider holomorphic maps

```math
 f_n:\mathbb R\times(0,a)\longrightarrow\mathbb C
```

continuous up to the bottom edge, with $`f_n(s,0)\in C_n`$. Use the energy

```math
 E_n=\int_{\mathbb R\times(0,a)}|\partial_s f_n|^2\,ds\,dt .
```

This is the area counted with multiplicity. We will use the following two facts.

* If $`\limsup E_n\lt\underline A`$, the restrictions to the bottom edge are equicontinuous for all sufficiently large $`n`$.
* If $`E_n\to0`$, then for every fixed $`L\lt\infty`$ the oscillation on every interval of length $`L`$ on the bottom edge tends to zero uniformly in its position.

**Proof.** There is a common modulus for the diameters of short connecting arcs. For endpoints on $`C_n`$ at distance at most $`d`$, one of their two connecting arcs has diameter at most $`\omega(d)`$, where $`\omega(d)\to0`$ as $`d\downarrow0`$. Use the shorter parameter interval. The maps $`\gamma_n`$ are equicontinuous, and parameter pairs separated by any fixed positive amount have image separation bounded below uniformly by compactness and injectivity of the limit and of each of the finitely many earlier curves. These two observations give the modulus, including the constant connector for equal endpoints.

For any $`s_0`$ take an upper half-disc centered at $`(s_0,0)`$ and write $`l_n(r)`$ for the length of the image of the semicircle of radius $`r`$. For $`0\lt r_0\lt r_1\lt a`$, Cauchy–Schwarz in the angular variable gives

```math
 \int_{r_0}^{r_1} l_n(r)^2\,\frac{dr}{r}\le\pi E_n.
```

The estimate holds for almost every semicircle by integration over the open half-annulus, and continuity at its ends includes the endpoints in the length bound. Choose $`r\in[r_0,r_1]`$ with

```math
 l_n(r)\le d:=\left(\frac{\pi E_n}{\log(r_1/r_0)}\right)^{1/2}.
```

The image of this semicircle and the short connector in $`C_n`$ both lie in the closed disc $`B`$ of radius $`d+\omega(d)`$ about the first endpoint.

Away from $`B\cup C_n`$, the winding number of the full half-disc boundary image is $`k`$ times the winding number of the positively oriented $`C_n`$, for a single integer $`k`$. Indeed replace the semicircle by the short connector. The difference loop is in $`B`$, while the replaced loop factors through the circle parametrizing $`C_n`$. The degree $`k`$ allows arbitrary backtracking on the straight edge.

If $`E_n\lt A_n-\mathop{\mathrm{area}}(B)`$, then $`k=0`$. By the argument principle a nonzero $`k`$ would be positive and the interior image would cover the domain enclosed by $`C_n`$ outside $`B`$ at least once. This costs at least $`A_n-\mathop{\mathrm{area}}(B)`$ in energy. The argument principle applies to a continuous extension to the boundary by first moving the contour slightly inwards for a point off the boundary image. With $`k=0`$ there is no interior image outside $`B\cup C_n`$. A Jordan curve has empty interior, so openness for a nonconstant holomorphic map shows that the entire half-disc maps into $`B`$, including the boundary by continuity. A constant map has the same conclusion. This last step does not replace the Jordan curve by a null set.

Fix $`r_1=a/2`$. For the first assertion, the area gap is bounded below for large $`n`$. Make $`r_0`$ sufficiently small to make the radius of $`B`$ uniformly small and its area smaller than this gap. The image oscillation on $`[s_0-r_0,s_0+r_0]`$ is at most twice that radius. For the second assertion set $`r_0=a/4`$. The radius now tends to zero uniformly in $`s_0`$, and a fixed finite number of such intervals covers any prescribed length. This proves both assertions. The same conclusions hold on a top edge by a half-turn of the source.

## 2. The end-changing estimate

Write $`R_\theta`$ for rotation of the half-difference by $`\theta`$ at fixed midpoint in $`\mathbb C^2`$, and $`\Delta`$ for the diagonal. Suppose for some $`0\lt\theta\lt\pi`$ that

```math
 (C\times C)\cap R_\theta(C\times C)\ \subset\ \Delta . \tag{1}
```

This says that $`C`$ has no rectangle with the prescribed diagonal angle. In particular at $`\theta=\pi/2`$ the assumption is absence of a square.

Consider smooth Floer strips $`u_n:\mathbb R\times[0,1]\to\mathbb C^2`$ with both boundaries on $`C_n\times C_n`$ and satisfying

```math
 \partial_s u_n+J_{n,s,t}(u_n)
 \big(\partial_t u_n-X_{n,s,t}(u_n)\big)=0 .
```

The hypotheses on the data are the following.

1. On the two collars $`0\le t\le a`$ and $`1-a\le t\le1`$, for some fixed $`0\lt a\lt1/2`$, the field $`X`$ vanishes and $`J`$ is standard.
2. The structures $`J`$ are compatible with the standard symplectic form. For some fixed $`\kappa\gt0`$, their metrics satisfy $`g(\xi,\xi)\ge\kappa|\xi|^2`$ in Euclidean norm.
3. For each $`n,s`$, the time-$`t`$ flow from time zero of $`X_{n,s,t}`$ is a unitary path of rotations of the half-difference, of final angle $`\theta_n(s)`$, up to a perturbation of the **vector field** uniformly tending to zero. Precisely, write $`X_{n,s,t}(v)=B_{n,s}(t)v+Y_{n,s,t}(v)`$ with $`B_{n,s}`$ the infinitesimal generator of this path, $`\sup_s|\theta_n(s)-\theta|\to0`$ and $`\sup_{s,t,v}|Y_{n,s,t}(v)|\to0`$.

These are conditions on the chosen data. In the notation of [Greene and Lobb, Definition 2.6, Proposition 2.12(4) and §2.7](https://arxiv.org/pdf/2404.05179v3#page=7) the unperturbed term is the rotation Hamiltonian with its time factor supported away from both ends. One can use $`a=1/20`$ for the stated collars. We require uniform metric control and small Hamiltonian gradients in addition to the collar conditions. For example a family uniformly close to the standard structure has the metric control. The assertion does not concern arbitrary interpolating perturbations satisfying only a bound on Hamiltonian values.

**Theorem.** Under these assumptions, if

```math
 E(u_n)=\int_{\mathbb R\times[0,1]}g_{n,s,t}(\partial_s u_n,\partial_s u_n)\,ds\,dt
 \longrightarrow0,
```

then the two points of $`u_n(s,j)`$ approach one another uniformly in $`s`$ and $`j\in\{0,1\}`$. In particular, for diagonal-avoiding strips a change of end along **either** boundary costs energy bounded below by a fixed positive constant for all sufficiently large $`n`$.

Here the ordered pairs of distinct points on $`C_n`$ form a cylinder. Writing the parameters as real numbers modulo one, the difference of the second parameter and the first has a unique representative in $`(0,1)`$. Its approaches to zero and one describe the two ends. In particular a switch from the lower to the upper half of this interval has to pass through a pair with difference $`1/2`$.

**Proof.** On both collars the two complex components are holomorphic, with their individual collar energies at most $`E(u_n)`$. Part 1 gives

```math
 \sup_{j=0,1}\ \sup_{|s-s'|\le1}|u_n(s,j)-u_n(s',j)|\longrightarrow0. \tag{2}
```

Given any $`s`$, take $`\sigma\in[s,s+1]`$ such that the integral in $`t`$ of the energy density there is at most $`E(u_n)`$. The Floer equation, the isometry of $`J`$ for its own metric and Cauchy–Schwarz give

```math
 \int_0^1 |\partial_t u_n(\sigma,t)-X_{n,\sigma,t}(u_n(\sigma,t))|\,dt
 \le \sqrt{E(u_n)/\kappa}.
```

Undoing the unitary path gives

```math
 |u_n(\sigma,1)-R_{\theta_n(\sigma)}u_n(\sigma,0)|
 \le \sqrt{E(u_n)/\kappa}+\sup |Y_{n,s,t}|.
```

By (2) and boundedness of the boundary values, $`u_n(s,1)-R_\theta u_n(s,0)`$ tends to zero uniformly on the whole boundary. A sequence with separated entries at either boundary would give in the limit a point of the intersection in (1) off the diagonal, by compactness and invariance of the separation under $`R_\theta`$. This proves the first conclusion.

At parameter difference $`1/2`$, separation is bounded below uniformly by injectivity of $`\gamma`$ and uniform convergence. Thus any sequence of end-changing strips with $`n\to\infty`$ has energy bounded away from zero, proving the theorem.

## 3. What this estimate implies

For the differential, the drop of the preferred action along a counted strip is its energy. Consequently a change of either label costs a positive action drop under (1) for the above data. The same holds for continuation strips with an additional assumption that the positive error in the continuation energy identity tends uniformly to zero. For instance, use the same angle throughout and perturbations with the integral in $`(s,t)`$ of the uniform norm of their $`s`$ derivative tending to zero. The identity follows by gluing the diagonal-avoiding strip to a preferred capping as in [Greene and Lobb, Lemma 2.30](https://arxiv.org/pdf/2404.05179v3#page=25). For the energy estimate itself no action or capping was used.

This rules out label changes in sufficiently short action windows. It does **not** rule out a differential between distant levels. [The four-label analysis](https://github.com/Ccampbellwitt/SquarePeg/blob/main/research/2026-12-02-four-end-boundary-depth.md) gives a finite algebraic example illustrating the distinction. In particular a proof that some strip changes ends would still require an upper bound on its energy, or another argument excluding such long connections, to settle the [square peg problem](https://github.com/1337isnot1337/solved-conjectures/issues/3045).
