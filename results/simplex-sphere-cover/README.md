# A better sphere cover than the regular simplex

[Strict improvement](proof.md) · [Order of the deficit](deficit.md) · [Leading constant](limit.md) · [Sources and audit](sources.md) · [Exact checks](verify.py) · [Issue 1590](https://github.com/1337isnot1337/solved-conjectures/issues/1590)

**Written disproof of the regular-simplex optimality conjecture.** In every ambient dimension $`n\ge5`$, the unit sphere and unit ball admit a cover by $`n+1`$ sets whose largest Euclidean diameter is strictly smaller than the diameter of a regular-simplex cell. The improvement comes from an arbitrarily small smooth deformation of the spherical partition.

With $`r=\lfloor n/2\rfloor`$, $`s=\lceil n/2\rceil`$, the old diameter is

```math
 D_n=\sqrt{2+2\sqrt{\frac{rs}{(r+1)(s+1)}}}.
```

[Kalai, Section 4.4](https://arxiv.org/pdf/1505.04952#page=9) records the conjecture that this benchmark is optimal. The proof improves it even after accounting for motion of the farthest points inside the faces. For example, in dimension five we change six face centres at first order and distribute a positive gain over all sixty critical pairs at second order.

As a consequence, a sphere of radius slightly above $`1/D_n`$ still has ordinary and measurable unit-distance chromatic number $`n+1`$ for $`n\ge5`$. This uses the lower bound of [Cherkashin and Voronov](https://arxiv.org/abs/2611.38307) and answers the above-threshold existence questions in their Section 6 in these dimensions.

**Asymptotic diameter deficit.** With the ball normalized to diameter one, let $`u_n`$ be the optimal largest part diameter for $`n+1`$ parts. A [separate volume argument](deficit.md) closes the logarithmic gap in [Kalai's Problem 4.5](https://arxiv.org/pdf/1505.04952#page=9). It gives $`1-u_n=\Theta(1/n)`$ for both the ball and the sphere. The image of a map built from the covering sets has a volume lower bound by Borsuk–Ulam and an upper bound by its Jacobian.

A [block construction](limit.md) then proves that there is a common leading constant for the ball and the sphere,

```math
 u_n=1-\frac{L}{n}+o(1/n),\qquad
 \frac{67}{130}\le L\le\frac{\pi e}{4}.
```

Thus the regular-simplex constant $`1/2`$ is strictly suboptimal even to leading order. The lower bound for $`L`$ uses a four-dimensional cube whose corners move according to the parity of their signs.

**Scope.** This refutes universal optimality. The optimality question in dimension four is left open here, as are the exact optimum and the sharp asymptotic constant. The result concerns covers of the sphere and ball. It makes no claim about the Borsuk number of arbitrary bounded sets.

**Verification.** The proofs are analytic. The author checked the argument and tested the local calculations in dimensions four through nine and every pair of generators in the cube construction. Run `python3 -I -O -B verify.py` from this directory. The checks are supplementary. There is no independent review or Lean verification.
