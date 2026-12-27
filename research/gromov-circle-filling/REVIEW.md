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
