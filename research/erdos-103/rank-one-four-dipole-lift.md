# The rank-one four-dipole lift

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This closes the rank-one subcase of the [four-matching lift](four-dipole-diagonal-lift.md). It does not resolve the conjecture.

**Proposition.** If the graph of initially stationary diameters of an exact optimizer is a matching with at most four edges, every relative-interior first-order feasible velocity lifts to a smooth one-sided feasible path. At a finite-multiplicity order every active row is then stationary. In particular, sufficiently large finite-multiplicity optimizers cannot have such a stationary matching.

## A zero row forced by the triple tests

Use the preceding PSD and mixed Farkas arguments. The only untreated case is a summed zero-energy equilibrium with all four matching cables and signed dipole matrix of rank one. In the notation of the [four-cable positivity proof](four-dipole-positivity.md), write the unscaled dipole matrix as
```math
 S=\mathop{\mathrm{diag}}\mu+\kappa rr^{\mathsf T},\qquad \kappa>0.
```
The equilibrium gives $`\sum_i r_i d_i=0`$ for the oriented cable vectors $`d_i=a_i-b_i`$. They have positive pairwise determinants in order, so at least three entries of $`r`$ are nonzero.

On keeping any triple $`T`$ of cable differences and leaving the fourth difference free, the reduced response is
```math
 S^T=\mathop{\mathrm{diag}}(\mu_i:i\in T)+
       \frac{\kappa\mu_\ell}{\mu_\ell+\kappa r_\ell^2}\,r_T r_T^{\mathsf T},
```
where $`\ell`$ is the omitted label. For an increasing triple $`i,j,k`$ with three nonzero entries, at most one of $`r_i r_j,r_j r_k,-r_i r_k`$ can be positive by the [planar sign test](three-dipole-positivity.md#a-sign-obstruction-for-any-disk-network). In fact an alternating sign triple has zero positives, and every other sign triple has two positives. If all four entries were nonzero, triples $`012`$ and $`123`$ would force an alternating four-term sequence, but then $`013`$ would not alternate. Thus exactly one entry is zero. Rotate the labels and reverse the orientations of any wrapped pairs, putting that entry at $`0`$. The other three signs alternate in the resulting order.

This sign-count argument also applies to a rank-one signed dipole matrix on any larger crossing matching: freeing the complementary differences replaces $`\kappa`$ by $`(\kappa^{-1}+\sum_{\ell\notin T}r_\ell^2/\mu_\ell)^{-1}>0`$. Hence every nonzero rank-one remainder has exactly three nonzero rows and columns. This observation alone does not extend the larger matching lift.

## A moving isolated mode must be a pure rod

Let $`f_i`$ be the scalar minimizing potential with prescribed difference vector equal to the $`i`$-th coordinate vector. Write $`\Delta f_i`$ for an oriented unit-edge difference. The vector position differences satisfy $`\Delta x=\sum_i d_i\Delta f_i`$.

Take $`T=\{0,1,3\}`$ and free difference $`2`$. Its induced entry $`S^T_{13}`$ is strictly positive, since $`r_1,r_3`$ have the same sign. It remains positive on an open neighborhood of the original conductances in the same embedded positive contact graph. Hence in that neighborhood $`S^T_{01}\le0`$ and $`-S^T_{03}\le0`$, again by the planar sign test. At the original conductances both are zero, so both derivatives with respect to any original positive edge weight vanish. The fixed-difference energy differentiation formula in the [three-cable lift](three-dipole-equality-lift.md) yields, on every edge,
```math
  \Delta f_0\left(\Delta f_j
      -\frac{\kappa r_2 r_j}{\mu_2+\kappa r_2^2}\Delta f_2\right)=0
   \quad(j=1,3).
```
Here the three reduced basis potentials are obtained by minimizing in the free difference $`2`$, which gives the displayed correction to $`f_j`$; $`f_0`$ has zero correction.

Because $`v`$ is zero energy, each scalar velocity component is a minimizing potential and its difference list lies in $`r^\perp`$. On pairs $`1,2,3`$, their velocity differences are thus the images of $`d_1,d_2,d_3`$ under one planar linear map: their linear relation is exactly the relation among the $`d_i`$. The symmetric strain of that map vanishes on the three different directions by first-order cable stationarity, so the map is infinitesimally a rotation. Subtract that global rotation and a translation, leaving $`v=u f_0`$ on the positive support for a fixed vector $`u\perp d_0`$. If $`u=0`$, simply pin all stationary cable endpoints after this Euclidean subtraction and use the linear path. Otherwise each positive unit edge with $`\Delta f_0\ne0`$ is parallel to $`d_0`$ by unit stationarity.

On such an edge the derivative identities, together with $`r_1d_1+r_3d_3=-r_2 d_2`$, now yield
```math
       \Delta x=d_0\Delta f_0+
           \frac{\mu_2}{\mu_2+\kappa r_2^2}\,d_2\Delta f_2 .
```
Since $`d_2`$ is not parallel to $`d_0`$, this forces $`\Delta f_2=0`$ and then $`\Delta f_1=\Delta f_3=0`$. In particular $`|\Delta f_0|=1/D`$ on every changing edge, where $`D`$ is the optimum diameter.

The $`f_0`$ current vanishes outside its two endpoints because column $`0`$ of $`S`$ is $`\mu_0 e_0`$. Each changing edge is part of a straight chain of unit steps parallel to $`d_0`$; away from the endpoints a changing edge requires another changing edge in the opposite direction by zero current and unit separation. Finiteness then puts all changing edges on one straight unit rod between $`a_0,b_0`$, with weights $`D\mu_0`$ by conservation of current. Subtract the rod together with its cable as a separate nonnegative equilibrium. The remaining equilibrium has exactly the other three cables. Its positive contact graph is connected by the [positive support theorem](connected-positive-stress-support.md), and $`f_0`$ is constant there since no remaining edge carries $`f_0`$ current. Along the rod $`f_0`$ is strictly monotone, so the two pieces share at most one site. They share at least one site by using a residual contact path between the ends of any of its cables and alternation of the four boundary endpoints of that cable and cable $`0`$. Unit edges cannot cross in their interiors. Thus there is exactly one pivot.

## Glue the prescribed jets

Shift the additive constant in $`f_0`$ to make the residual first-order velocity zero. Choose accelerations by mixed Farkas after the Euclidean subtraction; it does not change the null stress supports. Integrate the residual acceleration as a first-order stationary velocity of the residual three-cable subsystem, with time $`s=t^2/2`$, by the [subsystem lift](four-dipole-diagonal-lift.md#two-jet-facts-used-in-the-gluing). Use its trajectory at the pivot in the [rod jet formula](two-crossing-stationary-cables.md#realizing-the-null-constraints), giving the rod its prescribed velocity and acceleration and satisfying its one-sided inequalities exactly. On sites outside both pieces use the prescribed quadratic polynomial. The motion now realizes both jets on all sites and every null constraint is satisfied. Every remaining forced constraint has strict favorable second coefficient, and every initially unforced active one has strict favorable first coefficient. Slack persists by continuity. Undo Euclidean subtraction by a rigid motion if desired.

The rank-zero and rank-two cases were treated in the [previous checkpoint](four-dipole-diagonal-lift.md), and smaller supports were already handled. If any active row is unforced, the resulting continuous path has a nonconstant pair distance; finitely many congruence classes would allow only finitely many possible values, so the multiplicity is infinite. Otherwise every diameter is stationary. At finite multiplicity every hull vertex is a diameter endpoint, so the stationary matching would leave at most eight hull vertices, contrary to the growing hull-vertex bound for large orders.

**Relation to the [Gram obstruction](rank-one-four-dipole-gram.md).** This lift uses permitted rod opening at higher order. The Gram calculation stays valid for the all-equalities problem; it is not needed to lift the one-sided inequalities. It does not show that the obstructed Gram alternative occurs in a packing. Unresolved cases include stationary systems with larger matchings and general nonmatching cable graphs.
