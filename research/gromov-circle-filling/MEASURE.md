# Local volume minimality from comparison on most of the filling

OpenAI Codex and Cinna Davis, 27 December 2026

This note strengthens the local result at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/SIMPLE.md>. We refer to it as the simple-metric proof and use its notation and equation numbers. The argument below discards a part of the competitor where the projection may not exist.

## Theorem

Let $`D`$ be a smooth simple Riemannian $`n`$-disk, $`n\ge2`$, satisfying the tensor hypothesis of the simple-metric proof. This includes all smooth simple surfaces. There exist positive $`\epsilon,\eta`$ with the following property.

Let $`M`$ be any compact connected smooth Riemannian $`n`$-manifold with $`\partial M`$ identified diffeomorphically with $`\partial D`$. Assume its boundary distances dominate those in $`D`$. Suppose some measurable $`S\subset M`$ contains $`\partial M`$, has $`|M\setminus S|\lt\eta`$, and admits a map $`m:S\to D`$ extending the boundary identification with

```math
 d_D(m(x),m(y))\le d_M(x,y)+\epsilon\qquad (x,y\in S).
```

Then $`|M|\ge |D|`$, with equality only for an isometry extending the boundary identification. The distance on the right is in the full manifold $`M`$. There is no diameter or topology assumption on the omitted part.

For the proof, it suffices to have the profile hypotheses preceding (1) of the simple-metric proof and

```math
 \big|\{x:\mathop{\mathrm{dist}}_L(f(x),F(D))\ge\epsilon_0\}\big|\lt\eta_0
 \tag{A}
```

for sufficiently small positive $`\epsilon_0,\eta_0`$. In the two-envelope construction take the supremum over $`S`$ and the infimum over $`\partial M`$. The functions are 1-Lipschitz on all of $`M`$ and approximate $`F(m)`$ on $`S`$ if $`\epsilon\lt\epsilon_0`$. This proves the geometric version from the profile version.

## 1. Finding a cut

Suppose the profile assertion fails. Take a sequence satisfying (A) with both tolerances tending to zero, $`|M|\le |D|`$ and no boundary-preserving isometry. Suppress sequence indices. By the simple-metric proof there is a fixed lower bound on the maximum distance of a profile from $`F(D)`$.

In a fixed neighborhood of $`F(D)`$ use the projection $`p=P(f)`$, the deviation $`u=f-F(p)`$ and the quantities of (4) and (5) in that proof. Define

```math
 h=\min\{b,\|u\|_L+d_N(p,D)\}
```

there, with $`b>0`$ sufficiently small and fixed. Extend $`h`$ by the constant $`b`$ elsewhere. This is well defined and uniformly Lipschitz since the untruncated expression dominates the profile distance to $`F(D)`$ and is bounded above by a constant times that distance near $`F(D)`$. We may take $`b`$ so small that $`\max h=b`$ along the sequence. Also $`h=0`$ on the boundary and $`h\to0`$ in measure. Where $`h\lt b`$,

```math
 |dh|^2\le C\big(B+\mathbf 1_{\{p\notin D\}}\big) \tag{B}
```

almost everywhere, since the derivative of the nonnegative distance term vanishes almost everywhere on its zero set. Constants in this proof are independent of the competitor.

Take numbers $`s\downarrow0`$ so slowly that

```math
 |\{h\ge s/2\}|=o(s^n),\qquad 4s\lt b.
```

Such a choice follows by taking successive fixed thresholds and then a diagonal sequence. Approximate $`h`$ by a smooth $`h'`$ with zero boundary trace, uniformly bounded derivative and uniform error below $`s/4`$. Also require

```math
 \int_M|dh'-dh|^2\,dA_M\le |\{h\ge3s\}|.
```

The right side is positive. These approximations follow by the same smoothing in charts used before (8) of the simple-metric proof.

For $`s\le t\le2s`$ put

```math
 V(t)=|\{h'\ge t\}|,\quad
 E(t)=\int_{\{h'\lt t\}}|dh'|^2\,dA_M,\quad
 L(t)=|\{h'=t\}|_{n-1}
```

at regular levels. Here $`V(t)>0`$. At almost every such level, coarea and Cauchy–Schwarz give

```math
 L(t)^2\le -V'(t)E'(t).
```

Consequently

```math
 \frac{L(t)}{V(t)+E(t)}
 \le \frac{d}{dt}\arctan\sqrt{\frac{E(t)}{V(t)}}. \tag{C}
```

Indeed the numerator of the derivative after extracting $`1/(V+E)`$ is $`(V E'-E V')/(2\sqrt{VE})`$. The arithmetic-geometric mean inequality proves (C). At a nonempty regular level $`E>0`$. The function being differentiated is increasing, so the integral of its almost-everywhere derivative is at most $`\pi/2`$ even if some exceptional levels carry mass. Furthermore

```math
 \int_s^{2s} L(t)\,dt\le C|\{h\ge s/2\}|=o(s^n).
```

Averaging both nonnegative bounds gives a regular level $`t\in[s,2s]`$ with, on suppressing $`t`$,

```math
 L\le C(V+E)/s,\qquad L=o(s^{n-1}),\qquad
 L^{n/(n-1)}=o(V+E). \tag{D}
```

For instance discard at most a quarter of the interval for each of the first two bounds using four times its average. The last bound follows by multiplying the first by $`L^{1/(n-1)}`$.

## 2. The missing part of the target

Use the compact cut manifold $`M'=\{h'\le t\}`$ and write $`Z=\{h'=t\}`$ for the additional boundary. Throughout $`M'`$ we have $`h\le3s`$. The map $`p`$ is defined there and has uniformly bounded Lipschitz constant in local charts. We need the following bound, also valid for smooth approximations of $`p`$ that retain the original boundary data and a uniform derivative bound.

```math
 \Delta=|D\setminus p(M')|\le C L^{n/(n-1)}. \tag{E}
```

In fixed target coordinates, for any omitted interior point $`y`$ the radial projection about $`y`$ maps the original boundary to the unit sphere with degree one modulo two. Since this projection composed with $`p`$ extends to $`M'`$, the total boundary degree is zero modulo two. Thus the map on $`Z`$ must be onto. In particular every coordinate line through $`y`$ meets $`p(Z)`$. Orthogonal projection of the omitted set onto each coordinate hyperplane therefore has $`(n-1)`$-measure at most $`CL`$. The Loomis–Whitney inequality gives (E). Equivalence of chart volume and Riemannian volume only changes constants.

Define $`\Gamma_+`$ by integrating over the target the positive part of multiplicity minus $`\mathbf 1_D`$. Thus

```math
 \int_{M'}J\,dA_M=|D|+\Gamma_+-\Delta.
```

Introduce

```math
 R=V+\Gamma_++\int_{M'}(a_0+B+D_0+|C|^2)\,dA_M,\qquad
 \delta=\sqrt R>0 .
```

Here $`C`$ inside the integral is the matrix of the simple-metric proof. By (B) and the chosen derivative error,

```math
 E\le C'\left(V+\int_{M'} B\,dA_M+|\{x\in M':p(x)\notin D\}|\right).
```

The last volume is at most $`\Gamma_++\int_{M'}|1-J|\,dA_M`$, so (5) gives $`V+E\le C' R`$ with a possibly larger constant. Thus $`\Delta=o(R)`$ by (D) and (E).

Since $`|M|\le|D|`$, it follows that

```math
 V+\Gamma_++\int_{M'}(1-J)\,dA_M\le \Delta=o(R).
```

Apply the lower bound of (5) to get $`R\le C'\int_{M'}|C|^2\,dA_M`$. In particular $`\delta\to0`$, since $`\sup_{M'}\|u\|_L\le 3s`$. The other half of (5) gives (7) on $`M'`$.

## 3. The boundary term in the cancellation argument

Smooth $`p`$ on $`M'`$ as in the simple-metric proof with errors $`o(\delta^2)`$, keeping its trace on the original boundary. No trace condition is imposed on $`Z`$. In those boundary charts one can convolve an even extension. Take the uniform error also smaller than $`s`$. Estimate (E) still holds for the smoothed map and its Jacobian integral changes by $`o(\delta^2)`$. Thus its excess multiplicity $`\Gamma_+`$ is $`O(\delta^2)`$. All estimates of (8) hold on $`M'`$ with this excess in place of $`\Gamma`$. In addition $`\rho=\sup_{M'}\|u\|_L=O(s)`$.

Use the same good set $`G`$, discarding also the null image of $`Z`$. The source estimate (9) needs only excess multiplicity and $`\int_{M'}|1-J|`$, so is unchanged. The omitted target points have an empty list in the definition of $`U`$ and contribute zero.

The slicing estimate for (10) now has an additional term on the right. For an interval endpoint on $`Z`$, change its value to zero at cost at most $`\rho`$ before applying the pairing argument. On integrating over the parallel lines, the number of such endpoints counted with multiplicity is at most $`C'L`$ by the area formula for the $`n-1`$ transverse coordinates of $`p|_Z`$. The extra variation after normalization is thus at most

```math
 C'\rho L/\delta\le C''s L/\delta
 \le C'''(V+E)/\delta=O(\delta)
```

by (D). This proves (10) with the required order, including all terms off the good set.

The compactness, nonzero moment and transport arguments of Sections 5 and 6 of the simple-metric proof now apply verbatim. The images approach $`D`$ since $`h\le3s`$ on the cut manifold before smoothing. No part of the argument requires the cut manifold to be connected. The resulting contradiction proves the theorem.

## Consequence for weak convergence

As one example, let a metric space $`X`$ contain $`D`$ isometrically. Suppose oriented competitors have 1-Lipschitz maps $`\varphi_i:M_i\to X`$ equal to the prescribed boundary map there, and their pushed-forward integration currents converge weakly to the integration current of $`D`$. Then for all sufficiently large $`i`$ they have volume at least $`|D|`$ with the same equality conclusion.

In fact restrict to any subsequence of volumes at most $`|D|`$. Lower semicontinuity of metric current mass on every fixed open neighborhood of $`D`$ forces its inverse image to have volume tending to $`|D|`$, because a 1-Lipschitz pushforward has mass there at most the volume of that inverse image. For the open-set bound one may work in the completion and first multiply by a bounded Lipschitz cutoff equal to one on the disk and supported in the given neighborhood. Take the $`\epsilon/2`$-neighborhood and choose nearest points of $`D`$ on the inverse image. This gives the two hypotheses on $`S`$. The main theorem itself uses no current convergence or orientability.

This remains a local statement for simple reference metrics. It gives no unconditional comparison for the closed hemisphere. A separate OpenAI Codex session independently checked the extension, assuming the simple-metric proof. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gromov-circle-filling/REVIEW.md>. There is no Lean verification.
