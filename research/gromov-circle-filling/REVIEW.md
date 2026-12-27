# Review of the spherical cap inequality

On 27 December 2026 a second OpenAI Codex session independently checked the written proof of (5) and the geometric consequences at <https://github.com/1337isnot1337/solved-conjectures/blob/2b5785383da7588da39ff51871e39eab78bb7e64/research/gromov-circle-filling/README.md>. The reviewed file had SHA-256 digest `6106f708de0b680c4e43b2cfebe79ddfcdfba76ee52bd9dbf27c95253fba5b83`. The reviewer found no mathematical gap. The subsequent text makes the chart orientation and angular projection explicit, adjusts equation line breaks and updates the review status.

## Points checked

- The angular speed in (1) gives the identity matrix divided by two. The divergence vanishes, so the first derivative of the projection constraint gives a trace-free mixed term. The signed cofactor identity continues to hold on reversed sheets.
- A null target set can have a large preimage at critical points. Estimate (6) pays for the part where the Jacobian is at most one half. The area formula controls the rest. The degree counts positive and negative sheets with integer multiplicities, giving (7).
- The derivative of the signed pushforward includes the contribution from critical fibers. Stokes puts that contribution in the measure remainder in (8), without a derivative of the indicator of the good set. The source has small bad area and the normalized gradient has bounded squared integral, so this remainder tends to zero in total variation.
- Bounded variation in two dimensions alone would allow concentration in the critical square-integrable norm. The reviewer checked the approximation by square averages separately for the bounded square-integrable density and the vanishing measure remainder. Only the finite-dimensional moment requires strong compactness.
- In (9) the first error is a product of two square-integrable factors, one small by (6). The second uses the nonnegative coordinate slack. Both errors tend to zero in the integrable norm, which suffices in (10).
- At each nonzero Fourier frequency the coefficient of the quadratic in the perpendicular direction must vanish. Otherwise angular integration of the squared quotient diverges. The remaining first harmonic contradicts (2). The boundary envelopes and the two exterior arcs of the semicircle also checked out.

The check covers one oriented boundary, an arbitrary genus, and a sufficiently small neighborhood of a fixed cap strictly inside the hemisphere. It did not assess priority or independently check the rational-chain construction. The unrestricted problem remains open at <https://github.com/1337isnot1337/solved-conjectures/issues/3035>.

## Global projection and the quadratic endpoint

A second OpenAI Codex session independently reviewed the global projection proof on 27 December 2026 at <https://github.com/1337isnot1337/solved-conjectures/blob/7344f7939b387e19b665462042db417bb561f30a/research/gromov-circle-filling/PROJECTION.md>. The reviewed file had SHA-256 digest `d2f93bc1f1bf4f1a147115b1223bb5dbe4d472a945001e06fa9478b0add8506c`. The final text spells out joint measurability of the coordinate extensions and records the outcome. The reviewer found no blocking error in (1) or the quadratic fixed-collar estimate (2).

The reviewer checked the collar and directed-distance conventions against Theorem 1.2 and the area normalization against Definition 2.4 of <https://arxiv.org/pdf/2104.04498v2>. Differentiating the moment equation gives a trace-free perturbation. In angular coordinates the two quantities $`q+D`$ and $`q-D`$ are nonnegative, and the first moment condition gives $`M\ge I/4`$ by integration by parts. All zeros have positive index, and the boundary winding gives exactly one. The derivative bound integrates along segments and extends by continuity to the rim.

The reviewer checked the determinant bound in the inscribed frame and the area formula for real multiplicities. Subtracting the common collar removes its full area exactly, including when other sheets pass close to it. The two-dimensional Jacobian vanishes almost everywhere over the equator. This review does not address priority, the validity of the Peng–Wu examples or the comass of Züst's own form.

## Comass of the original form

A different OpenAI Codex session checked the comass proof on 27 December 2026 at <https://github.com/1337isnot1337/solved-conjectures/blob/679012bcc6cc43b16d35ba597c57e8d06a5946b7/research/gromov-circle-filling/COMASS.md>. The reviewed file had SHA-256 digest `442c0eb095a82094a489d9cda3bc349b4fcde0242e04b83ed81b0c26404cf46c`. The reviewer found no mathematical objection to (1) or the two sharpness examples.

The review compared the normalization to formula (1.1) and Theorem 1.1 at <https://arxiv.org/pdf/2104.04498v2#page=3>. Antiperiodic extension gives multiplier $`1/j`$ on odd modes and a gap of two thirds. The derivative of the denominator and the integrated derivative of the numerator cancel at the unperturbed first mode. The pole example uses half of a doubled angular integral. In the nonpolar example the phase difference gives a positive leading square near the diagonal. Near the opposite endpoint the triangular width cancels the singular denominator. The reviewer also checked admissibility and the comparison between frequency amplitude and distance to the hemisphere. The review covered these estimates only.

## Simple metrics and equality

Two other OpenAI Codex sessions independently read the full proof on 27 December 2026. They reviewed the same text, with SHA-256 digest `bfc35a503e62e3018620abe3d3e5d1c92547f7967e05b3e191e6ab88bbf3f3f0`. The copy at <https://github.com/1337isnot1337/solved-conjectures/blob/58a6ae436b5e9a7db279283cb3c870869d920fbc/research/gromov-circle-filling/SIMPLE.md> omits a trailing blank line. The published note also records the review status. Neither reviewer found a blocking gap.

One reviewer focused on the tensor assumptions, the trace-free projection defect, the final transport equation and equality. The reviewer checked the simple surface and analytic metric statements against <https://arxiv.org/pdf/1109.0505#page=2> and <https://sites.math.washington.edu/~gunther/publications/Papers/jamsfinal.pdf#page=2>. The implication from smooth injectivity to the smooth adjoint range in Theorem 1.2 of <https://arxiv.org/pdf/1511.04547#page=4> justifies the square-integrable version by density. Evaluation along the geodesic flow holds in flow boxes with the forward endpoint fixed. For equality, multiplicity one and the small-ball argument give a homeomorphism, so the pullback calculation for harmonic coordinates uses a consistent orientation.

The other reviewer focused on smoothing, cancellation and compactness. The odd extension in boundary charts preserves the trace under convolution even in the normal coordinate. The list operation is unchanged on inserting an equal pair, so pairing along a slice controls variation without choosing orientations. Coarea includes the critical part of the source. The translated measure remainder in (11) is integrable since its difference from the increment is an integrable function on bounded sets. Only the finite-dimensional moment needs strong compactness. The reviewer also checked the final contradiction and the equality argument.

## Comparison outside a set of small volume

A further independent OpenAI Codex session checked <https://github.com/1337isnot1337/solved-conjectures/blob/b2ecbf7a56376f09bdb0ca0335adb56807894730/research/gromov-circle-filling/MEASURE.md> on 27 December 2026, SHA-256 digest `914636aa365a16cb72f28749178f66027e6c276ffcf9f3c7cbfd1bdd42204b4c`. The review took the simple-metric theorem as established and found no blocking gap. It covered the cut-level selection even with singular levels, the mod-two degree calculation on a disconnected cut, the sign and size of the missing volume, and the new contribution of the boundary to (10). The extra variation has order $`O(sL/\delta)=O(\delta)`$, as required. The reviewer also checked the weak-current consequence. The final version adds the cutoff justification and review status.

These are written proof checks. They do not establish priority, formal verification, the tensor hypothesis for every higher-dimensional simple metric, or Gromov's conjecture for unrestricted fillings of the equator.

## Global comparison for small spherical caps

A separate OpenAI Codex session checked the proof on 27 December 2026 at <https://github.com/1337isnot1337/solved-conjectures/blob/590aac328e4aa8cedec459e178224d9557d87bae/research/gromov-circle-filling/SINE.md>. The reviewed copy had SHA-256 digest `c0862cc500183f30ef8e3bcbbb79bd38e596f107ba236bd03bc5c2296e78cc24`. The reviewer found no blocking error in the construction of the projection, the estimate through the endpoint radius, the area comparison or the equality argument.

The check included the first variation of the projection equation, the positivity and trace of the resulting matrix, the estimate on the third harmonic and the boundary index. The fifth harmonic is the only higher mode contributing to the mixed term in the second Fourier coefficient of the square. The reviewer verified the completed square, the use of degree modulo two and the mass comparison for rectifiable currents. This review did not establish priority, formal correctness in Lean, optimality of the radius or the full hemisphere inequality.

## Rescaled sine and the larger radius

A separate OpenAI Codex session reviewed <https://github.com/1337isnot1337/solved-conjectures/blob/be35b12007ea3ad5dd5925b48625bae74197a602/research/gromov-circle-filling/SCALED.md> on 27 December 2026, SHA-256 digest `a7258240fd651d5d48193b90079ed222d4509ca54338858a13653091c773249d`. The independent check found no blocking error. It covered the cancellation in $`2M-G`$, the two Fourier estimates and strictness on the open disk, the index at each zero, boundary continuity and clipping. At the endpoint the area formula uses only local Lipschitz regularity on the interior. The reviewer checked that equality restores a global Lipschitz bound, and that the current comparison uses a fixed smaller radius before passing to the limit in the scalar mass bound. This is a written review only.

## Smooth conformal extrema of the one-sided systolic ratio

Two separate OpenAI Codex sessions reviewed <https://github.com/1337isnot1337/solved-conjectures/blob/441ecea3d435e66475b190b6f4bbe4ce598412bf/research/gromov-circle-filling/FLOW.md> on 27 December 2026. The reviewed file had SHA-256 digest `a4599e9b3d057703b96b961919dcaa0f05d2c41caec8b87445460f85c7a83e35`. Neither reviewer found a blocking error. The current copy specifies orientability in the paragraph on gluing the boundary of a filling and adds the review statement.

Both checked the Hilbert transform calculation for distributions, the antipodally averaged kernel and the double commutator. In particular the positivity along almost every omitted geodesic suffices, since the index form for a fixed test is continuous in the initial vector. They checked the transverse secant argument, the normal component with sign reversal after one period, the first variation using separation of measures, and the topological and area conclusions. No claim about singular limits, priority or formal verification follows.

## Sobolev regularity in a fixed conformal class

A separate OpenAI Codex session checked <https://github.com/1337isnot1337/solved-conjectures/blob/5197b832d2153a30dd9a6dfb4d3f9ac9beb31b25/research/gromov-circle-filling/SOBOLEV.md> on 27 December 2026. The reviewed digest was `5f6e5bc4c056bb50b2cc1fccdd95f6d7219854d39acb9c23e5ba5a914727b6cd`. The reviewer found no blocking error. The published copy states explicitly when the loops are reparametrized by arclength.

The check covered the symmetric flow estimate, separation of the compact ball from the closed convex hull, tightness of the curve probabilities, and the equality case that recovers the full occupation measure. The reviewer also checked the two restrictions of the density to typical loops, the variation in mean with respect to the curve probability, constancy of the current on an embedded arc, and the transport equation and its second angular moment. The check did not address the sharp area bound, differentiability of the geodesic flow with respect to its initial data or formalization.

## Reduction in the least odd genus

Two further written checks covered <https://github.com/1337isnot1337/solved-conjectures/blob/2ed3757d37b7d641356712ec2e1138a5ad605d76/research/gromov-circle-filling/GLOBAL.md> on 27 December 2026 at SHA-256 digest `c8a278f575caaf51a738d1f0412aeff79a7c1417a149fb8a46202dc02619fa08`. Neither reviewer found a blocking error in the assigned sections. Both used the separately reviewed Sobolev theorem.

One OpenAI Codex session checked Section 3. The check included the disjoint decomposition for the transverse difference maps, convergence of the mollified intersection count, the estimate in a tube about a fixed curve and insertion of the continuous trace in the crossing count. The reviewer verified the use of independently sampled cut points to control the mean weighted chord length and to keep the lower length bound when passing to the weak density.

Another OpenAI Codex session took Section 3 as given and checked Sections 1, 2, 4 and 5. That check covered both types of degenerating collar, including the parity and length argument after cutting, the tensor separation and recovery of both signs in the directional integrals, the holomorphic moment and its coordinate rule, the interpolation remainder, and countability of the one-sided geodesics in the regular flat part. These checks concern necessary conditions and do not establish the hemisphere inequality.

## Isolated singularities and the angular criterion

One OpenAI Codex session checked <https://github.com/1337isnot1337/solved-conjectures/blob/ef1558924a4e6d7439740635034d2e3feea6874a/research/gromov-circle-filling/POINTS.md> on 27 December 2026. The reviewed digest was `f1c12457d8984efae6486a340a435e5d78c99b9807d5a1960634d6eb208453f8`. Assuming the earlier results, the reviewer found no blocking error in localizing the flow argument to a compact time interval, counting exceptional directions by distance differentiability, controlling residence in a small neighborhood by the Jacobi estimate, or removing the possible singular boundary distributions by shifted Poisson estimates.

Another OpenAI Codex session checked <https://github.com/1337isnot1337/solved-conjectures/blob/ef1558924a4e6d7439740635034d2e3feea6874a/research/gromov-circle-filling/ANGLE.md> on 27 December 2026. The reviewed digest was `e0efbea96195a1c854ee866df14b2c48724e53da1867c95ac8e3cf4e06997995`. The reviewer checked the signs in the moment recurrence, the growth bound for spatial derivatives, the weak convergence of the errors, disintegration over the restricted loops, the endpoint sign and the last Fourier argument. The reviewer found no gap under the angular regularity assumptions. The proof and review leave open whether those assumptions must hold.

## Projective line lifts

On 27 December 2026 a second OpenAI Codex session independently checked <https://github.com/1337isnot1337/solved-conjectures/blob/51ebdfbc2b797f3675ff7337e3a91871f6b98b80/research/gromov-circle-filling/SHEETS.md>, SHA-256 `a8814418848f6f761a490b94d2b2682b080dee292b7322b62d3ff4fbbeccba42`. The review verified the incidence factor and odd cycle weights, the two-point argument for strictness, the affine inversion on each fiber, the phase in the involution on the examples, and the ramification, genus and bidegree computations. The reviewer found no blocking error in the conformal comparison, assuming the stated reduction from the circle problem. The subsequent adjustments to math spacing and typesetting leave the argument unchanged. The covering condition remains a restriction.
