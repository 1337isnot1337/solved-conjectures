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
