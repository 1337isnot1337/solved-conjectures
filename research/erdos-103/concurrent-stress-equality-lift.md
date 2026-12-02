# Equality and motion for a concurrent stationary diameter matching

Partial result for [Erdős #103](https://www.erdosproblems.com/103), tracked in [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This closes the equality case left in the [concurrent positivity proof](three-concurrent-diameter-stress.md).

**Theorem.** For a nonnegative equilibrium whose positive cables are three disjoint concurrent diameters, either the reduced signed stress has kernel exactly the affine coordinate span, or its positive unit support consists of three straight unit rods through their common intersection, which is a site. Consequently, if the initially forced diameter system of an exact optimizer is exactly a concurrent matching of three edges, every relative-interior feasible first-order velocity lifts to a genuine one-sided motion. An unforced active inequality then gives infinitely many incongruent optima.

## Equality makes the effective response a star response

Use the balanced chart and quantities $`A,B,E,x,y,z,X,T,c,Q,P_i,N_i`$ of the concurrent positivity proof. Suppose its Schur inequality is an equality $`c=Q`$. If any of $`A,B,E`$ is zero, averaging all four nonnegative weights across that group pair forces both associated $`b`$-coordinates to be zero; the third also vanishes by their sum zero. Otherwise $`A,B,E>0`$. In the positivity proof both same-sign coefficient bounds for $`C/T`$ are strictly below 1, because the two endpoint magnitudes are positive; the mixed-sign bounds are strictly below 1 because $`AE,BE>0`$. Therefore equality requires $`X=0`$ (rotate by a half-turn if needed to make its sign positive). Thus
```math
                      x=-Ay/T,\qquad z=-By/T,\qquad c=y^2/T.
```

For a middle-group terminal of signed ratio $`R`$, its scaled weights to group $`i`$ factor as $`(A-R_i y)(1+R y/T)`$, and similarly to group $`k`$ with $`B`$. Let $`F_-=1-N_j y/T`$, the factor of terminal 1, and label the six terminals cyclically as in the positivity proof. Use the circular minor on $`0,1,2,3`$ comparing $`01,23`$ to $`13,02`$. Its left product minus right product, for the scaled weights, is
```math
                  -F_- (P_i+N_i)y(E+AB/T).
```
For verification, the two weights across the extreme groups to terminal 2 have the form $`K+R_i L`$, with $`K=E+P_k A y/T`$ and $`L=B y/T-P_k y^2/T`$. Multiplying by the corresponding factors $`A-P_i y`$ and $`A+N_i y`$ gives the expression because $`yK+AL=y(E+AB/T)`$. Also $`F_-\ge0`$, by averaging the nonnegative scaled weights from terminal 1 to group $`i`$ with interpolation weights in that group (the average is $`AF_-`$).

If $`y>0`$, the minor therefore forces $`F_-=0`$. Terminal 1 then has no effective edges except possibly $`14`$, and $`w_{14}>0`$ by connectivity. Its crossing chord $`02`$ also has positive weight: the scaled weight $`35`$ is
```math
 E-(N_iB+N_kA)y/T-N_iN_k y^2/T\ge0,
```
so $`E>0`$. At $`y/T=1/N_j`$, the scaled $`02`$ weight is
```math
 E+(P_i/N_j) B(1-P_k/N_j)+(P_k/N_j) A(1-P_i/N_j)\ge E
```
by the balancing conditions $`N_j\ge P_i,P_k`$. The crossing $`14,02`$ forces $`w_{01}>0`$ by a circular minor, contradiction. The half-turned argument excludes $`y<0`$. Thus $`b=0,c=0`$.

It follows that every effective cross-group weight is $`q_v q_w a_{ik}`$, where $`q`$ denotes the interpolation coefficients. All three group weights are positive: if two are positive and the third absent, take two crossing chords from the two positive group pairs. For example if $`a_{ij},a_{jk}>0`$, the crossing $`04,15`$ forces the $`05`$ weight (between $`i,k`$) positive. Relabel cyclically for the other cases. A positive weighted triangle factors as $`a_{ik}=g_i g_k`$ for distinct groups with $`g_i>0`$. Put $`z_v=q_v g_{\mathop{\mathrm{group}}(v)}`$, so $`w_{uv}=z_u z_v`$ for every nonopposite pair. The minors on $`0,1,2,3`$ and $`0,1,3,5`$ bound $`w_{03}`$ below and above by $`z_0z_3`$: use respectively $`w_{03}w_{12}\ge w_{02}w_{13}`$ and $`w_{03}w_{15}\le w_{01}w_{35}`$. Cyclic shifts handle the other two opposite pairs. The off-diagonal effective weights are therefore a single positive rank-one product, also in the original chart because the inverse projective rescaling is a positive diagonal scaling.

## From a star response to straight rods

All order-two circular minors now vanish. The [circular minor and disjoint path criterion of Curtis, Ingerman and Morrow](https://sites.math.washington.edu/~curtis/cim.pdf) implies that the positive unit graph has no two vertex-disjoint paths each connecting two distinct terminals. In applying it, if either path contains an additional terminal, shorten to the portion between consecutive terminals on that path. Planarity means the resulting pair of paths pairs its four boundary endpoints noncrossingly, giving a positive circular minor.

Here is an elementary bottleneck argument. Take a minimal subtree $`T_0`$ of the connected positive unit graph containing all six terminals. The unique $`T_0`$ paths for all pairs of terminals meet pairwise, so by the Helly property of subtrees they share a vertex $`p`$. The property follows by rooting the tree and choosing, among the subtrees in question, one with deepest closest-to-root vertex; pairwise intersection forces every other subtree to contain that vertex. Each branch of $`T_0-p`$ contains exactly one terminal, by minimality and the shared-vertex property. If two of these branches could be connected in the full graph with $`p`$ removed, there would be a path between two different branches with no internal vertex on $`T_0`$: follow a connecting path and take a segment at its first transition between distinct $`T_0-p`$ branches. Concatenate it with the two branch paths to their respective terminals. This would be disjoint from the $`T_0`$ path between two other terminals, a contradiction. Thus $`p`$ separates all terminals in the full positive graph (other than itself if it is a terminal). It is not itself a terminal: if it were, two other terminals would have no path avoiding an internal terminal and their effective weight would be zero. Equivalently this last fact follows from harmonicity for the boundary data equal to 1 at one of the two and 0 elsewhere.

Every nonempty component of the positive graph minus $`p`$ has a terminal, by the harmonic maximum principle with $`p`$ included as an extra boundary node. Each component has just one, so all its sites lie on the segment from $`p`$ to that terminal, by the same maximum principle. Unit separation and connectivity make this a full unit chain. At the terminal its force balances its single cable, so the chain must follow that cable's line. Hence $`p`$ is exactly the concurrence and the support is the three straight rods.

## Lifting in the packing

Take a relative-interior feasible velocity and use the [mixed Farkas acceleration step](two-crossing-stationary-cables.md) for its nonnegative equilibrium cone. All energies are PSD: supports using fewer than six anchors use at most four, and the concurrent positivity proof applies to supports using all six. Sum stresses of zero energy to obtain their full null support. If all six anchors are used and the reduced Schur bound is strict, the velocity is affine there, and its symmetric strain vanishes along the three distinct diameter directions. Subtract its common infinitesimal Euclidean motion and move linearly, fixing all forced cable endpoints. If the Schur bound is an equality, the classification above gives three rods sharing a site. Equality in the Dirichlet residual, together with the reduced null condition (the three interpolations agree), makes the velocity affine on each rod with its prescribed common velocity at that shared site. The jet formula in the two-crossing-cable proof applies to all three rods, each with its own angular rate and acceleration, and with the same pivot path. It keeps the cables fixed, does not decrease the rod units, and gives the prescribed strict signs at order two on all other forced rows. If the summed null support has fewer anchors, use the [four-anchor subsystem lift](five-anchor-lift.md#using-the-four-anchor-proof-as-a-subproblem) or the same rod construction, as in the five-anchor proof. Thus every relative-interior motion lifts.

Consequently this stationary matching cannot occur at large finite-multiplicity orders: finite multiplicity would require no unforced diameter, hence at most six hull vertices, contrary to the [hull-count bound](hull-endpoint-density.md) for large $`n`$. This makes no claim for nonconcurrent matching chords, six-anchor nonmatching cable systems, or the full asymptotic conjecture.
