# Eliminating the interior from the contact inequalities

Partial result for [Erdős #103](https://www.erdosproblems.com/103), tracked in [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This gives an exact first-order hull criterion and identifies a dead end for replacing it by expansion of every hull chord.

Let $`B`$ be the hull vertex set of a unit-separated packing $`X`$, and $`I=X\setminus B`$. In using these formulas at a finite-multiplicity exact optimizer, earlier results ensure that $`B`$ is precisely the full set of diameter endpoints. Let $`E`$ be the unit-contact edges. For velocities $`u`$ on $`I`$ and $`v`$ on $`B`$, write the first-order unit constraints as $`A u+C v\ge0`$, with one row $`(x-y)\cdot(u_x+v_x-u_y-v_y)`$ on each unit edge (each velocity list is extended by zero). Farkas' lemma gives
```math
 \text{\(v\) extends to first-order noncontracting unit contacts}
 \quad\Longleftrightarrow\quad
 \lambda^{\mathsf T} C v\ge0\qquad
   (\lambda\ge0,\ A^{\mathsf T}\lambda=0).
 \tag{1}
```
The test may use just the extreme rays of the nonnegative stress cone. The diameter constraints involve $`v`$ alone since diameter endpoints are extreme.

## The effective boundary stresses are weighted chord inequalities

Regard $`\lambda`$ as symmetric conductances on the unit-contact edges. Every positive-edge connected component meets $`B`$: otherwise summing the interior equilibrium equations, dotted with the position of their respective vertices, gives $`\sum_e\lambda_e|x-y|^2=0`$ within the component, impossible with positive edges. Omit isolated interior vertices. Each scalar coordinate of the given positions is then the unique conductance-harmonic extension of its boundary values, by the discrete maximum principle (or the positive definiteness of the Dirichlet Laplacian).

Let $`L^B_\lambda`$ be the linear map taking scalar boundary data to boundary outward currents after harmonic extension at the interior nodes. It is the Schur complement of the weighted graph Laplacian on the interior block, so is symmetric. It has zero row sums by constant extension, and nonpositive off-diagonal entries: for boundary data equal to 1 at $`b'`$ and 0 at all the other boundary vertices, all extended values lie in $`[0,1]`$, and the outward current at each $`b\ne b'`$ is nonpositive. Thus $`w^\lambda_{bb'}=-(L^B_\lambda)_{bb'}\ge0`$ for $`b\ne b'`$. This is the ordinary [Kron reduction of a conductance network](https://arxiv.org/abs/1102.2950).

The force at a boundary site is the current for the vector-valued position data. In particular, (1) is exactly
```math
 \sum_{\{b,b'\}\subset B}
   w^\lambda_{bb'}\, (b-b')\cdot(v_b-v_{b'})\ge0
 \quad\text{for every nonnegative interior-balanced contact stress }\lambda .
 \tag{2}
```
Contacts joining two boundary sites are already part of the conductance network, so no separate treatment is needed. Formula (2) plus the diameter conditions in the [straight-line criterion](straight-line-flex-reduction.md) suffices for a straight-line motion (any feasible interior lift has contact derivatives nonnegative). A boundary velocity not equal to a common translation gives an incongruent optimal family when the original packing was an exact optimizer.

## A tempting sufficient condition yields only translations in the locked case

Expanding every boundary chord to first order is sufficient for (2), since every coefficient is nonnegative. But suppose all hull vertices are diameter endpoints and one seeks a motion that keeps every diameter edge's endpoint velocities identical, as required once every diameter edge is identified. Then asking all other hull chords to expand weakly rules out every nontranslation on the hull.

Indeed, each diameter-graph component has constant velocity. If there is just one component, the assertion is automatic. Otherwise for any two components $`P,Q`$ choose one diameter edge from each. The two segments cross properly by the [quadrilateral argument](interior-cut-diameter-quotient.md#the-simple-quotient-has-only-three-possible-shapes). Consequently $`0`$ is in the planar interior of the difference of the two segments: their independent direction vectors span the plane and their meeting has both segment parameters strictly inside $`(0,1)`$. This difference is contained in the convex hull of the cross differences $`p-q`$ for $`p\in P,\ q\in Q`$. If $`v_P-v_Q`$ has nonnegative dot product with every cross difference, it must be zero. Applying this to every pair of components proves the assertion.

Thus the actual stress-dependent coefficients in (2), rather than the stronger requirement of expansion on every chord, are necessary to test this locked case. The reduction alone neither produces a boundary flex for all large optimizers nor proves the conjecture.
