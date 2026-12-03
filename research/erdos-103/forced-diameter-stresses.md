# How many diameters can be forced stationary?

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1.

Let $`K`$ denote the initial first-order cone at an exact optimizer, with nonnegative derivatives on unit edges and nonpositive derivatives on diameter edges, as in the [straight-line criterion](straight-line-flex-reduction.md). Call a diameter edge *forced stationary* if its first derivative vanishes on all of $`K`$.

## A single forced edge gives a flex

If the packing has at least two diametral pairs but exactly one forced stationary edge $`xy`$, then there are infinitely many incongruent exact optimizers at this order. Choose $`u\in K`$ that strictly shortens every other diameter to first order, by summing a witness for each such edge. The difference $`u_x-u_y`$ is perpendicular to $`x-y`$. Subtract an appropriate common infinitesimal rotation $`z\mapsto\omega Jz`$, where $`J`$ is quarter-turn, to make that relative difference zero. This subtraction preserves every distance derivative. The new velocity therefore meets all straight-line conditions: $`xy`$ holds exactly, each other diameter shortens, and every unit edge remains long enough. This velocity is not a translation because another diameter has strictly negative derivative.

Consequently an exact optimizer at a finite-multiplicity order with $`n\ge3`$ has at least two forced stationary diameters. Indeed it has at least two diameter edges because every hull vertex is a diameter endpoint, and it has at least one forced edge by optimality. This argument applies to the initial unrestricted cone, before any endpoints have been identified.

## A one-diameter equilibrium requires a collinear contact chain

Suppose there is an initial-cone equilibrium stress with nonnegative contact coefficients $`\lambda_e`$ and with exactly one nonzero diameter coefficient $`\mu>0`$, on $`xy`$. Let $`d=x-y`$ and for a unit edge $`e=ab`$ let $`a_e=a-b`$ in the following tensor identity. Testing force balance against every affine velocity $`z\mapsto Mz`$ gives
```math
 \sum_{e\in E}\lambda_e\,a_e a_e^{\mathsf T}=\mu\, d d^{\mathsf T}.
```
In particular testing both sides on a vector perpendicular to $`d`$ shows that every contact carrying positive stress is parallel to $`d`$. The positive contact support component containing $`x`$ must also contain $`y`$: the sum of all forces over a component cancels every internal contact, and the nonzero cable force at $`x`$ must be balanced by the cable force at $`y`$. Thus there is a collinear path of unit edges from $`x`$ to $`y`$. Each step is a unit jump along the line, so $`D`$ is an integer and all intermediate unit-spaced sites on $`[x,y]`$ are occupied. Conversely if all those sites are occupied, the unit chain with a constant contact multiplier and a suitable positive multiplier on $`xy`$ supplies an equilibrium. In particular at nonintegral diameter, no initial-cone stress can be supported on just one diameter edge.

## An exact obstruction to equating chord weights with cable multipliers

The unit square is an exact $`n=4`$ optimizer (see the small-order results in [Bezdek and Fodor](https://www.sciencedirect.com/science/article/pii/S0097316598928898)). Giving each side contact multiplier 1 and each diagonal cable multiplier 1 balances every vertex: the two side vectors at a corner sum to its diagonal vector. There are no interior sites, so the effective conductance on each diagonal is zero, even though its cable multiplier is positive. The [circular-minor penalty](circular-minors-diameter-matching.md) therefore cannot be applied by substituting cable multipliers for the effective conductances. Any stronger implication needs to use either the geometry of the net forces or further restrictions on the underlying contact network.
