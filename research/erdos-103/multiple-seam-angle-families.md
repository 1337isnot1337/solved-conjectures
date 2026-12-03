# Several generic seam angles give an exact family of optimizers

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This extends the [one-seam resonance test](one-seam-angle-resonance.md), and constructs an exact family directly, without a first-order lifting theorem.

Suppose a noncollinear exact optimizer has a spanning tree of unit contacts. Every tree step is either in one unit triangular lattice $`L=\mathbb Z u+\mathbb Z v`$, $`u\cdot v=1/2`$, or is $`\pm e_s`$ for one of $`r\ge1`$ used unit seam directions. Hold $`L`$ fixed. If the angles of the $`e_s`$ avoid a finite union of proper real algebraic subsets of the $`r`$-torus (depending only on the order $`n`$ and $`r`$), the optimizer belongs to a local exact family of dimension $`r`$ up to isometry if the tree has a lattice edge, or $`r-1`$ if it does not. In the latter case noncollinearity implies $`r\ge2`$. In particular, finite multiplicity in this model forces a bounded-degree algebraic relation among the seam directions.

## Polynomial length signatures

Root the tree at a site translated to zero. Each site is given formal coordinates $`p=z+\sum_s m_s e_s`$ by following its tree path. Regard the same formal coordinates as a placement $`p(\theta)`$ when the seam angles vary, keeping $`z\in L`$ fixed. For a formal displacement $`(z,m)`$ its squared length is the polynomial in the seam coordinates
```math
 F_{z,m}=|z|^2+\sum_s m_s^2+
          2\sum_s (m_s z)\cdot e_s+
          2\sum_{s\lt t} m_s m_t(e_s\cdot e_t).
```
Define its signature to consist of the integer constant, the $`r`$ lattice vectors $`m_s z`$, and the integers $`m_s m_t`$. Distinct signatures give different functions on the angle torus: the constant, single-angle sine/cosine terms and pair-angle difference cosines have disjoint Fourier support except for the two single-angle coefficients at each $`s`$, which distinguish the two coordinates of $`m_s z`$. This holds for arbitrary signatures, not just those realized by a particular tree.

Each of the $`r+2`$ integer coordinates of a site difference is bounded in absolute value by $`2(n-1)`$, since a triangular unit step has each lattice coordinate at most one in absolute value. Exclude all equalities of two *different* signatures from that box (including the length-one lattice displacement), and exclude pairwise parallel seams and seams parallel to a nonzero lattice displacement in the box. Each excluded set is proper, degree at most two in the unit directions' Cartesian coordinates, and coefficients are $`O(n^2)`$ in fixed triangular coordinates. A proper trigonometric polynomial vanishes on a measure-zero set with empty interior; this follows by induction on the number of angles, viewing it as a one-variable Laurent polynomial outside the common zero locus of its nonzero coefficient polynomials. There are $`O_r(n^{2r+4})`$ sets in this list.

At a parameter point outside these sets, every active unit pair, whether or not in the tree, has the constant-one signature. Every active diameter pair has the same signature as every other. Consequently all active unit distances remain one for every parameter perturbation, and the active diameter pairs all share a single squared-length function $`F`$. By continuity, every inactive pair retains its strict slack for sufficiently small changes of the seam angles (for diameters, compare with the nearby value $`F`$). Thus the placement remains unit-separated and its squared diameter is $`F`$.

## Stationarity makes the diameter constant

Exact optimality makes $`F`$ attain a local minimum at the original parameter point. Fix one of the diametral displacements $`d=z+\sum_s m_s e_s`$. Its partial derivative in angle $`\theta_s`$ is $`2m_s d\cdot J e_s`$, with $`J`$ rotation through $`90^\circ`$. Therefore every seam with $`m_s\ne0`$ is parallel to $`d`$. Since $`d\ne0`$ and seam directions are pairwise nonparallel, at most one $`m_s`$ is nonzero. If one is nonzero then $`z`$ is parallel to that seam; the exclusions imply $`z=0`$. The displacement is therefore either pure lattice or an integer multiple of a single seam. In either case $`F=|d|^2`$ is constant, so every nearby parameter choice gives an exact optimizer, not merely an infinitesimal flex.

The labeled angle parameters are recovered from oriented spanning-tree seam edges. With a lattice tree edge, a rotation comparing two nearby labeled placements must fix that nonzero edge, hence be the identity. Without one, simultaneous rotation of all the angles is the only extra continuous freedom; fix one seam angle. Translations are removed by fixing the root. Reflections and relabelings are finite quotients and do not change the local dimension. This gives the claimed family sizes.

The exclusions can also be replaced by the qualitative rational-independence hypothesis on $`1,\{2u\cdot e_s,2v\cdot e_s\}_s,\{2e_s\cdot e_t\}_{s<t}`$. In that form no order-dependent angle enumeration is needed. The finite-size formulation is stronger: it uses only coincidences between signatures present in a bounded-coordinate model, so includes a full-measure open set of angle choices at each fixed order. Neither formulation controls minimizers with resonant directions or with no such tree representation. The full conjecture remains open.
