# Six anchors: a sign counterexample and a planar positivity case

Partial result for [Erdős #103](https://www.erdosproblems.com/103), tracked in [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This tests how far the [five-anchor lifting proof](five-anchor-lift.md) can extend.

## The algebraic sign test alone fails on six anchors

Put six terminals at the vertices of a unit regular hexagon. For cyclic separation $`j=1,2,3`$, assign putative effective conductances $`w_1=1/2,w_2=1,w_3=1/4`$. All are positive. Assign positive cable multiplier $`2`$ to each of the three opposite pairs, the only diameters.

The resulting signed matrix $`M=L_w-L_{\rm cab}`$ annihilates constants and both coordinate lists. Indeed the frequency-one eigenvalue of $`L_w`$ is $`w_1+3w_2+2w_3=4`$, which equals the cable eigenvalue there. Every positive off-diagonal entry of $`M`$ is on a diameter. Nevertheless $`M`$ has eigenvalue $`-3/2`$ on the alternating vector: the eigenvalue there is $`4w_1+2w_3-4`$. Thus positive-off-diagonal support restricted to diameters, even with a connected positive-weight graph, no longer proves positivity. This is not a valid planar contact response: the circular minor on cyclic vertices $`0,1,2,3`$ requires $`w_{01}w_{23}\ge w_{02}w_{13}`$, but these products are $`1/4`$ and $`1`$.

## A planar positivity result with only half-turn symmetry

Suppose an actual nonnegative equilibrium has six cable anchors $`p_0,p_1,p_2,-p_0,-p_1,-p_2`$ in cyclic order, where the $`p_i`$ have common norm $`D/2`$. Suppose its effective conductances satisfy $`w_{i+3,j+3}=w_{ij}`$, with indices modulo six. No equality between conductances within a half-turn orbit and those in other orbits is needed. The three diameter cable coefficients need not be equal. Then the reduced signed matrix is positive semidefinite.

To see this, split scalar terminal data into even and odd half-turn parts; both matrices commute with that action. On even data each cable has zero strain, so the signed energy is just the nonnegative effective energy. Its null space on that subspace consists of constants, since the positive contact network and its effective response are connected.

On odd data, use the values on indices $`0,1,2`$ as coordinates. The reduced operator is the symmetric $`3`$-by-$`3`$ matrix $`B`$ with entries $`B_{ij}=M_{ij}-M_{i,j+3}`$. Its kernel contains the two coordinate lists of $`p_0,p_1,p_2`$. Thus $`B=\kappa rr^{\mathsf T}`$ for a dependency $`r_0p_0+r_1p_1+r_2p_2=0`$. Up to a common sign the signs of $`r`$ are $`+,-,+`$, by the three positive oriented $`2`$-by-$`2`$ determinants of these points in a half-circle. If $`\kappa<0`$, then $`B_{01},B_{12}>0`$. These entries are $`w_{04}-w_{01}`$ and $`w_{15}-w_{12}`$ respectively (there are no cables between these endpoints). Thus $`w_{04}>w_{01}`$ and $`w_{15}>w_{12}`$. But chords $`04`$ and $`15`$ cross, so the [circular minor](circular-minors-diameter-matching.md) gives
```math
                     w_{04}w_{15}\le w_{01}w_{45}=w_{01}w_{12},
```
a contradiction. Therefore $`\kappa\ge0`$. If at least one of those two cross differences is nonzero, then $`\kappa>0`$ and the entire reduced kernel consists exactly of the affine coordinate span.

The strictness assumption cannot simply be dropped: in the regular six-spoke contact network with a single center at distance 1 from all six terminals, take unit coefficient 1 on the spokes alone and cable coefficient $`1/2`$ on each diameter. Then all effective weights are $`1/6`$, $`B=0`$, and every odd velocity is in the reduced kernel.

## A conditional extension of the lifting step

For an exact optimizer with exactly these six stationary anchors, a sufficient condition to extend the earlier lifting theorem is that **every** nonnegative equilibrium using all six anchors has half-turn invariant effective conductances with at least one of the two cross differences nonzero. Equilibria using fewer anchors have at most four because the stationary cables are a matching. The planar result and the four-anchor result then make every signed energy nonnegative. Use the same mixed second-order feasibility step as before. If the summed null stress uses all six anchors, its velocity is affine (both from the reduced kernel and from harmonicity on its support). It preserves the lengths of three nonparallel diameter chords to first order, so its symmetric strain vanishes. Subtract this common infinitesimal Euclidean motion and move linearly, fixing all stationary cable endpoints. If the null stress uses fewer anchors, the [four-anchor subsystem lift](five-anchor-lift.md#using-the-four-anchor-proof-as-a-subproblem) and explicit rod curves handle it exactly as in the five-anchor argument. This condition must be checked on the whole nonnegative stress cone; symmetry of a chosen stress or of the geometry is insufficient for that application.

What is missing is positivity for unsymmetrized effective stresses, and control of the larger null space when all odd energies vanish. The algebraic counterexample shows why sign support alone cannot resolve either general question. No full six-anchor or asymptotic multiplicity result is claimed.
