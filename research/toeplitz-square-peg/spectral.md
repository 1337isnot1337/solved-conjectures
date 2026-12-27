# A strict bound for the limiting Jordan Floer spectral values

OpenAI Codex and Cinna Davis

[Olli Paloviita, *Inscribed squares on curves with one singular point*, Problem 1 in §10](https://doi.org/10.5281/zenodo.24790573) asks whether the limiting upper spectral value at the square angle is strictly less than the area for every Jordan curve of planar measure zero. We give an affirmative argument for both values at all angles.

**Theorem.** Let $`\gamma`$ be a Jordan curve of planar measure zero and let $`A`$ be the area of its bounded complementary component. There is a constant $`c\gt0`$ depending on $`\gamma`$ such that for $`i=1,2`$ and $`0\le\theta\le\pi`$,

```math
 c\theta\le\Lambda_i(\gamma,\theta)\le A-c(\pi-\theta). \tag{1}
```

The $`\Lambda_i`$ are the limits from Paloviita's Corollary 67 of the degree $`i`$ spectral values of Greene and Lobb. We use that corollary and the Jordan Floer results specified below. No identification with a sheaf spectral invariant is assumed.

The comparison is with a Hamiltonian whose only chords off the diagonal are conjugates of antipodal chords of a round circle. The use of separation at antipodal pairs is related to the positive comparison in [Asano and Ike, version 5, Lemma 4.7](https://arxiv.org/pdf/2412.21057v5#page=19) for the sheaf invariant. Here the speed on a whole band of separated pairs gives a positive action independent of the smooth approximation. Near the diagonal we instead match a very slow Euclidean rotation to meet the exact admissibility condition in Jordan Floer homology.

## 1. The comparison from continuation

We recall the ingredients from Greene and Lobb, [*Floer homology and square pegs*, version 3, §§2.2, 2.7, 4](https://arxiv.org/pdf/2404.05179v3#page=7). On $`\mathbb C^2`$ with the product symplectic form put

```math
 X(z,w)=|z-w|^2/4,\qquad d=|z-w|,\qquad \Delta=\{z=w\}.
```

The time-$`\theta`$ flow of $`X`$ rotates the half-difference by $`\theta`$ at fixed midpoint. Use the nonnegative time factor $`\beta`$ of integral one in Definition 2.1, supported away from the two prescribed end intervals. Let $`C`$ be a real analytic Jordan curve and $`L=C\times C`$. Write $`W`$ for its width, the infimum of diameters of all inscribed rectangles, and $`G`$ for its girth, the infimum of lengths of nonzero chords perpendicular to the tangent at one end. Both are positive. Write $`M=\min(W,G)`$.

We will use the following consequence of continuation. Fix $`0\lt\theta\lt\pi`$ and let $`K`$ be smooth with

* $`K\le\theta X`$ everywhere,
* $`K=\delta X`$ for $`d\le M/2`$ and off a compact set, with $`0\lt\delta\lt\theta`$,
* every off-diagonal time-one chord of $`\beta(t)K`$ from $`L`$ to $`L`$ stays at $`d\gt W/2`$, lies in $`L`$ throughout and has the same Hamiltonian value $`b`$ for $`K`$.

Then

```math
 \ell_i(C,\theta)\ge b,\qquad i=1,2 . \tag{2}
```

Here a time-one chord is a trajectory on the whole time interval with endpoints in $`L`$. Points of $`\Delta\cap L`$ give the constant trajectories.

To check (2), view $`\beta(t)(K-\delta X)`$ as the perturbation at angle $`\delta`$ in [Definition 2.6](https://arxiv.org/pdf/2404.05179v3#page=7). It satisfies both vanishing conditions. The intersection is clean at the diagonal by the rotation there. Use arbitrarily small smooth time-dependent perturbations of the two Hamiltonians $`\theta\beta X,\beta K`$ to make the remaining intersections transverse. These can have compact support, vanish on the prescribed end intervals and vanish for $`d\le M/2`$. Indeed at the unperturbed off-diagonal chords the evaluation map can be varied in all target directions by a perturbation near an interior time. All such chords are separated from the tube by the width bound and the last hypothesis. Compactness of $`L`$ and the fixed rotation in the tube prevent new chords approaching the diagonal. For $`K`$ the chord set of interest is compact by this same argument. At fixed $`C,K`$, the perturbed off-diagonal chords also stay at $`d\gt W/2`$ for sufficiently small perturbations, by compactness and convergence of the flows. We use this separation directly. Definition 2.6 specifies vanishing on $`d\le M/2`$, while the proof of Lemma 2.10 speaks of vanishing up to $`W/2`$. Our argument does not infer the latter vanishing.

The continuation map from the first perturbed Hamiltonian to the second induces an isomorphism by [§2.7, in particular §2.7.1](https://arxiv.org/pdf/2404.05179v3#page=19). To see the filtration direction, interpolate them with a nondecreasing cutoff $`\chi(s)`$ from zero to one. Use the prescribed standard almost complex structure on the end time intervals and for $`d\lt W/2`$. The prescribed angle then lies between $`\theta`$ and $`\delta`$, and the perturbation vanishes near the diagonal. The action is the Hamiltonian integral minus the area of the preferred capping. For a counted strip $`u`$ with endpoint chords $`x_-,x_+`$ and interpolated Hamiltonian $`H_{s,t}`$ the energy identity reads

```math
 \mathcal A_+(x_+)
 =\mathcal A_-(x_-)-E(u)+
 \int_{\mathbb R\times[0,1]}(\partial_s H_{s,t})(u(s,t))\,ds\,dt .
```

This follows by differentiating the action, or by gluing the strip to the preferred capping as in [§2.8, Lemma 2.30](https://arxiv.org/pdf/2404.05179v3#page=25). The strip avoids $`\Delta`$, so the resulting capping stays in the preferred class. The contribution of $`\chi'\beta(K-\theta X)`$ is nonpositive. The upper bound from the endpoint perturbations tends to zero in the uniform norm. A further generic perturbation of the continuation data on a fixed finite $`s`$ interval can have arbitrarily small integrated uniform norm of its $`s`$ derivative, within the restrictions of §2.7. Thus this map increases filtration by at most an error tending to zero. This is the monotonicity argument of [Proposition 4.1](https://arxiv.org/pdf/2404.05179v3#page=37) with an admissible perturbation kept at the lower end.

For fixed $`C,K`$, every sequence of the second Hamiltonian's perturbed off-diagonal chords has a subsequence converging in $`C^1`$ to an off-diagonal chord of $`\beta K`$. Indeed starting in $`d\le M/2`$ would give an unperturbed rotation there with no such chord. Use compactness of the initial points and smooth dependence of the flows. The action of each converging subsequence tends to $`b`$. The limiting path lies in $`L`$ away from $`\Delta`$, so nearby paths have cappings of area tending to zero by normal retraction to $`L`$, fixing the endpoints. These cappings avoid $`\Delta`$ and hence are preferred by Lemma 2.8. In particular *all* generators at the lower end have actions tending uniformly to $`b`$. The continuation isomorphism sends a nonzero class to a nonzero class, so representatives at the upper end must reach filtration at least $`b-o(1)`$. Taking the limit in the definition of the spectral invariants gives (2). This argument does not require a choice of carrier through a bifurcation.

## 2. A choice of approximating curves

Normalize $`A=\pi`$. A compactly supported area-preserving homeomorphism $`\phi`$ of the plane takes the unit circle to $`\gamma`$, and it is a locally uniform limit of smooth compactly supported Hamiltonian diffeomorphisms. This is the Schoenflies, Oxtoby–Ulam and approximation input used by [Asano and Ike, proof of Theorem 1.3, p. 28](https://arxiv.org/pdf/2412.21057#page=28). In particular here we use the measure-zero hypothesis. We may take real analytic area-preserving diffeomorphisms $`\phi_n`$ converging to $`\phi`$ uniformly on compact sets for which

```math
 C_n=\phi_n(S^1),\qquad W_n=\mathop{\mathrm{Width}}(C_n)\longrightarrow0. \tag{3}
```

We explain these auxiliary choices to keep the size of the prescribed tube in Definition 2.6 independent of any estimates on derivatives of the approximating maps.

First modify each smooth approximating image in an open disc of diameter less than $`1/n`$ about one of its points. A Hamiltonian diffeomorphism supported in the disc can move four distinct nearby curve points to the four vertices of a small square in the disc. Move them one at a time on paths avoiding the others, choosing fresh targets, with a time-dependent linear Hamiltonian cut off around each path to give the desired velocity. A second local change sets the tangent lines at the first and third vertices horizontal, the second vertical and the fourth horizontal, by separately cut off rotations fixing the vertices. The square is transverse. Indeed use the first and third as opposite vertices. For horizontal velocities $`a,c`$ of these vertices, the forced velocities at the other two are $`(a+c)/2\pm i(a-c)/2`$. Membership in the indicated tangent lines forces $`a+c=a-c=0`$. The implicit function theorem therefore preserves a square of diameter below $`2/n`$ under sufficiently small $`C^1`$ perturbation.

The modified diffeomorphism is still the time-one map of a smooth compactly supported time-dependent Hamiltonian. Convolving the Hamiltonian in space with a sufficiently narrow Gaussian gives a global real analytic time-one map preserving area and arbitrarily close in $`C^1`$ on prescribed compact sets. Indeed the fields and first derivatives converge uniformly, are bounded for each approximation and extend holomorphically in the spatial variables with locally uniform bounds for the compact time interval. Analytic dependence on initial data follows by local Picard iteration and composition over finitely many subintervals along each trajectory. Use increasing compact sets and keep the transverse squares. This proves (3). The inverses converge on compact sets as well. For example, enclose any compact target set strictly inside the image of a large disc by $`\phi`$. Uniform convergence on the boundary and degree put the preimages in that disc for all large $`n`$, and compactness and injectivity then give uniform convergence of the inverses.

It suffices to prove a lower bound $`c\theta`$ for both spectral values on these $`C_n`$ for all sufficiently large $`n`$. The areas are all $`\pi`$. Paloviita's Corollary 67 then gives the same lower bound on the limiting curve.

## 3. Transported squared distance

Use $`C=C_n`$, $`\Phi=\phi_n\times\phi_n`$ and $`Y=X\circ\Phi^{-1}`$. The flow of $`Y`$ is the conjugate by $`\Phi`$ of the rotation flow of $`X`$, since $`\Phi`$ is symplectic. All trajectories of that conjugate flow starting in $`L`$ lie in a fixed compact set, independent of large $`n`$. In the round coordinates the sum of squared moduli is two and rotations preserve it. Choose a smooth compactly supported cutoff $`\rho`$ with values in $`[0,1]`$, identically one on a fixed open neighborhood of these compact sets, including a fixed neighborhood of the initial points.

There is $`\mu\gt0`$ such that for all sufficiently large $`n`$, on the support of $`\rho`$,

```math
 Y\ge1/4\quad\Longrightarrow\quad X\ge\mu .
```

This follows from compactness and convergence of the inverses to a continuous map. Choose a smooth function $`V`$ on the nonnegative reals, zero on $`[0,1/4]`$, with $`0\le V'\le1/4`$, constant on $`[3/4,\infty)`$, and with

```math
 0\lt c=V(1)\le\mu/2 .
```

For each fixed $`n`$ take $`0\lt a\le1`$ with $`aX\le Y`$ on the support of $`\rho`$. Such an $`a`$ exists by smoothness of $`\phi_n`$ on the convex hull of the relevant inverse images. Conversely $`Y\le D_n X`$ there for some finite $`D_n`$, by smoothness of $`\phi_n^{-1}`$.

Let $`M=\min(W_n,G_n)`$ and use a smooth nondecreasing cutoff $`\chi(d)`$, zero up to $`M/2`$ and one from $`3M/4`$ onwards. For a small positive $`\varepsilon`$ to be chosen after $`n`$, define

```math
 \begin{aligned}
 F &= (1-\chi(d))aX+\chi(d)Y,\\ K &=\theta\left[(1-\rho)\varepsilon aX+
       \rho\big(\varepsilon F+V(Y)\big)\right].
 \end{aligned} \tag{4}
```

For all large $`n`$, $`Y\lt1/8`$ whenever $`d\le 2W_n`$ on the support of $`\rho`$, by convergence of the inverses and (3). In particular $`K=\theta\varepsilon aX`$ on $`d\le M/2`$ and outside the support. For $`0\lt\varepsilon\lt1/4`$ with $`\varepsilon D_n\le1/2`$ we have $`K\le\theta X`$ everywhere. Indeed $`\varepsilon F\le X/2`$ on the support, and where $`V(Y)`$ is positive we have $`V(Y)\le c\le X/2`$.

## 4. No new chords in the transition

We first show that on the compact subset of $`L`$ given by

```math
 M/3\le d\le4M/5 \tag{5}
```

the differential of $`F|_L`$ is nowhere zero. Write the two points of the pair as $`\phi_n(e^{iu}),\phi_n(e^{i(u\pm t)})`$ with $`0\lt t\le\pi`$. For $`t=\pi`$ the physical distance is bounded away from zero independently of large $`n`$ by injectivity of $`\phi`$ and compactness. Thus $`t\lt\pi`$ on (5). Fix $`u`$ and a sign. As a function of $`t`$, $`d`$ has nonzero derivative wherever $`0\lt d\lt M`$, by the definition of girth. The subset where $`d\lt M`$ in $`[0,\pi]`$ is an initial interval. Any other component would have an interior positive minimum below $`M`$, and the value at $`\pi`$ exceeds $`M`$. Hence $`d`$ is strictly increasing with positive derivative in the interior of that initial interval. Also $`Y=\sin^2(t/2)`$ has positive derivative there. In the derivative of $`F`$ the cutoff term is

```math
 \chi'(d)\,\frac{dd}{dt}\,(Y-aX)\ge0 ,
```

and the convex combination of the other two derivatives is positive. This proves the claim.

The Hamiltonian vector field of $`F`$ is therefore transverse to $`L`$ in the sense of not belonging to its tangent space at any point of (5), since $`L`$ is Lagrangian. There is a time $`t_n\gt0`$ for which none of these points can return to $`L`$ at any positive time at most $`t_n`$. In local normal coordinates the normal displacement divided by time converges uniformly to the normal component of the field on compact subsets. Use a finite cover and the nonvanishing just proved. Near (5) we have $`\rho=1`$ and $`V(Y)=0`$. By decreasing $`t_n`$ we can keep the flow of $`F`$ from (5) in this neighborhood for that time. Choose $`\varepsilon`$ still smaller so that $`\pi\varepsilon\lt t_n`$. This precludes a chord of $`\beta K`$ starting in (5) for every $`0\lt\theta\lt\pi`$. For $`0\lt d\lt M/3`$ the physical rotation stays in the inner tube, and a return would yield an inscribed rectangle of diameter below $`W_n`$, which is impossible.

## 5. The remaining chords and their actions

At a starting pair of $`L`$ with $`d\ge4M/5`$ the trajectory for (4) is exactly the transported rotation of total angle

```math
 \theta(\varepsilon+V'(Y))\in(0,\pi).
```

Indeed when $`Y\ge1/4`$ this trajectory stays at $`X\ge\mu`$, since $`Y`$ is preserved and $`\rho=1`$ throughout. For large $`n`$ this keeps it in $`d\gt 3M/4`$. When $`Y\lt1/4`$ the transported rotation has total angle $`\theta\varepsilon`$ and stays in $`d\gt3M/4`$ by another decrease of $`\varepsilon`$ for fixed $`n`$, using compactness and continuity of the transported flow at time zero. In both cases $`\chi=1`$ and $`\rho=1`$ along the full transported trajectory, proving the assertion by uniqueness of the flow.

In round coordinates an off-diagonal pair on the unit circle with midpoint $`m`$ and half-difference $`v`$ satisfies $`\langle m,v\rangle=0`$. If the pair is again on the unit circle after a rotation through a strictly intermediate angle, $`m`$ is also perpendicular to the rotated $`v`$. Thus $`m=0`$. Conversely every antipodal pair stays on the circle throughout. These pairs have $`Y=1`$, so their physical trajectories stay at $`d\ge 2\sqrt{\mu}\gt W_n/2`$ for large $`n`$, lie entirely in $`L`$ and have value

```math
 b=\theta(\varepsilon+c).
```

There are no other chords off the diagonal. Applying (2) gives $`\ell_i(C_n,\theta)\ge c\theta`$ for both degrees, with $`c`$ independent of large $`n`$. Passing to the limit and using [Greene and Lobb, *Square pegs between two graphs*, Theorem 1.1(7)](https://arxiv.org/pdf/2407.07798#page=2),

```math
 \Lambda_1(\gamma,\theta)+\Lambda_2(\gamma,\pi-\theta)=\pi ,
```

gives the other side of (1) in the normalization. The endpoint values follow by continuity. Rescaling multiplies the actions and $`c`$ by the square of the scale factor. This proves (1).

## Consequence and limitation

At the square angle the limiting spectral actions are at distance at least $`c\pi/2`$ from the multiples of $`A`$. For smooth approximants converging uniformly to $`\gamma`$, the distances of the spectral square actions to the corresponding area multiples therefore have positive lower limit. Here use Corollary 67(b) and convergence of areas for a measure-zero Jordan boundary. Via the action calculation in [Paloviita, Fact 4(iii)](https://doi.org/10.5281/zenodo.24790573) this gives a pinned positive limit for the distance of the alternating swept area to those multiples. It requires no sheaf premise.

This answers the strict inequality question. It does not identify either limit with the sheaf invariant or prove a lower bound on the sizes of the spectral squares. Even a nonzero limiting action could be carried by squares shrinking to a singular point. That is a remaining obstacle for the [unrestricted square peg problem](https://github.com/1337isnot1337/solved-conjectures/issues/3045).
