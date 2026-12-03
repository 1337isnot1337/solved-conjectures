# Lifting the case of two crossing stationary diameters

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1.

**Proposition.** Suppose an exact optimizer has exactly two initially forced stationary diameter edges, and they cross properly. If any active inequality is unforced, there are infinitely many incongruent exact optimizers at that order. In fact every velocity in the relative interior of its initial feasible cone admits a feasible one-sided lift. Together with the earlier star and triangle cases, this excludes a forced diameter set of cardinality at most two at all sufficiently large finite-multiplicity orders. It does not rule out three or more crossing stationary diameters.

## The stress quadratic forms are nonnegative

Write $`g_i(v)`$ for the signed half derivative of a squared distance (positive sign on units, negative on diameters), so $`g_i\ge0`$ is the feasible first-order sign. Write $`q_i(v)`$ for the same signed squared relative velocity. For a nonnegative equilibrium $`\sigma`$, define $`Q_\sigma(v)=\sum_i\sigma_i q_i(v)`$. Its positive rows are all forced. Thus its positive diameter multipliers are supported on one or both of the two crossing chords. They cannot both vanish in a nonzero equilibrium, by the scaling identity.

If only one chord is stressed, the positive contact support is its collinear unit rod, by the [one-diameter force argument](forced-diameter-stresses.md). The rod has $`D`$ unit edges with common multiplier $`D\mu`$, where $`\mu`$ is its cable multiplier. Cauchy–Schwarz gives $`Q_\sigma\ge0`$, with equality exactly when the velocity is affine in the index along the rod.

Suppose both chords are stressed. The positive unit support is connected and contains the four cable anchors by the [connectivity theorem](connected-positive-stress-support.md). Eliminate its interior vertices with a Dirichlet problem, as in the [effective hull stress](effective-hull-stress.md). Its effective Laplacian on the four anchors is $`L_{\rm eff}`$, with off-diagonal entries nonpositive. Let $`L_{\rm cab}`$ be the weighted Laplacian of the two cable edges. The reduced signed matrix $`M=L_{\rm eff}-L_{\rm cab}`$ annihilates the constants and both coordinate lists, by equilibrium. Thus $`M=\kappa r r^{\mathsf T}`$, with $`r`$ a nonzero affine dependency of the four convexly placed anchors. The diagonals cross properly, so one can take $`r`$ with opposite signs at adjacent anchors (use the two convex expressions for the crossing point). On a hull side the off-diagonal entry of $`M`$ is a nonpositive entry of $`L_{\rm eff}`$. Hence $`\kappa\ge0`$. If $`\kappa=0`$, the effective graph would be the two disconnected diagonal edges, impossible: the effective Dirichlet energy of a connected network is zero only on constant terminal data. Thus $`\kappa>0`$.

The full $`Q_\sigma(v)`$ is the sum of the reduced energy for the anchor velocities and the nonnegative Dirichlet energy of the residual between the interior velocities and their harmonic extension. In particular $`Q_\sigma(v)\ge0`$; it vanishes exactly when the anchor velocities are an affine function of the four anchor positions and the interior velocities extend harmonically. Because the actual positions are also harmonic, in that case one common affine formula gives the velocity on the entire positive unit support.

## A second-order feasibility step

Fix a relative-interior velocity $`v`$. All unforced active inequalities are strict to first order. For an acceleration list $`a`$, the signed squared-distance quadratic coefficients on forced rows are
```math
                             g_i(a)+q_i(v).
```
Let $`N`$ be the union of the supports of nonnegative equilibria with $`Q_\sigma(v)=0`$; let $`J`$ be the other forced rows. There is an $`a`$ making the displayed coefficients zero on $`N`$ and strictly positive on $`J`$. Here are the details of this facial step. Sum a finite selection of zero-energy equilibria to obtain one $`\sigma_*`$ positive on every row in $`N`$, and zero elsewhere. If $`N`$ is empty, use the zero vector. The cone of nonnegative equilibria is polyhedral. Choose $`\epsilon>0`$ such that $`Q_\sigma(v)\ge\epsilon\sum_{i\in J}\sigma_i`$ on its finitely many generators: a generator meeting $`J`$ has strictly positive energy; the others have nonnegative energy. This inequality holds on the whole cone. In the mixed Farkas test for accelerations (equalities on $`N`$, lower bounds $`\epsilon`$ on $`J`$), a linear relation among the $`g_i`$ has nonnegative coefficients on $`J`$ and unrestricted coefficients on $`N`$. Adding a sufficiently large multiple of $`\sigma_*`$ makes all coefficients nonnegative, while preserving both its energy and its coefficients on $`J`$. The generator bound therefore verifies exactly the Farkas conditions.

At an exact optimizer $`N`$ is nonempty: if it were empty the polynomial path with acceleration $`a`$ would strictly shorten all forced diameters at second order, the others at first order, and preserve all lower bounds. That would contradict optimality. We next implement the order-two prescription without violating the equalities on $`N`$.

## Realizing the null constraints

If the positive diameters in $`\sigma_*`$ consist of one chord, its support is the one rod and $`v`$ is affine along it. If $`\sigma_*`$ uses both chords, $`v`$ is affine on its entire support by the four-anchor argument. If the linear part of that affine velocity is skew, subtract its common infinitesimal Euclidean motion globally. This pins the velocities of all four cable endpoints, and the linear path is already safe: the two forced diameters stay exactly fixed, every other diameter strictly shortens, and unit constraints are protected by their nonnegative squared-displacement term.

Otherwise the affine map for the two-cable support has nonzero symmetric strain. Every stressed contact has zero strain derivative and so do both cables, since their rows are forced. The zero directions of a nonzero real symmetric quadratic form in dimension two lie on at most two lines. Thus all positive unit edges are parallel to one of the two cable directions. Resolving force balance in that pair of independent directions, every such unit edge belongs to a straight unit path continuing in its line until reaching the two corresponding cable anchors: at any other site the directional forces must cancel, and in a finite set a nonempty straight component cannot continue forever. At an anchor any directional cable load is only along its own chord. It follows that the support is exactly two straight unit rods along the diameters. Their intersection is a shared site, since unit edges cannot cross away from shared vertices (nor contain a site in their relative interiors).

It remains to implement a prescribed acceleration on one rod or on two crossing rods. In the one-rod case choose its endpoint as pivot $`p`$; in the two-rod case take their common intersection site. Use signed integer indices $`x_j=p+j d`$ on each rod, with $`d`$ unit. Its velocity is $`v_p+j\omega J_{\rm rot}d`$, since it is affine along the rod and its length derivative vanishes. Here $`J_{\rm rot}`$ is quarter-turn. The quadratic equalities on adjacent unit edges imply
```math
                    d\cdot(a_j-a_p)=-j\omega^2.
```
Choose the scalar $`\gamma`$ so the remaining transverse coefficients $`c_j`$ in
```math
      a_j=a_p-j\omega^2 d+j\gamma J_{\rm rot}d+c_j J_{\rm rot}d
```
agree at the two rod endpoints; also $`c_0=0`$. Set $`p(t)=p+t v_p+\tfrac12 t^2 a_p`$, and $`d(t)=R_{\omega t+\gamma t^2/2}d`$. Use
```math
                 x_j(t)=p(t)+j d(t)+\tfrac12t^2 c_j J_{\rm rot}d(t).
```
These paths match both prescribed jets. Endpoint transverse offsets agree, so the cable keeps length $`D`$. Adjacent unit squared distances are $`1+\tfrac14t^4(c_{j+1}-c_j)^2`$, never less than 1. In the two-rod case the paths for the shared pivot agree. For all other sites take the quadratic polynomial with the chosen velocity and acceleration. The remaining forced inequalities are strict at order two and the unforced ones strict at order one. All initially slack bounds persist.

This proves the lift and, if there is any unforced row, a changing pair-distance value. At finite multiplicity with two initially forced diameters one must therefore have no other diameter edges; since every hull vertex is a diameter endpoint, there could be at most four hull vertices. This contradicts the [hull-vertex bound](hull-endpoint-density.md) for large $`n`$.

The next obstacle is that with five or more cable anchors the reduced signed stress need no longer be rank one. The off-diagonal signs used here do not by themselves prove its quadratic form is nonnegative in that case.
