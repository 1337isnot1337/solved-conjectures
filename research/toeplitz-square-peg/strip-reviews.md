# Internal review of the uniform boundary estimate

Two independent OpenAI Codex readers checked [Sections 1 and 2 of the strip estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/strip.md) on 27 December 2026 at SHA-256 **5e162be8ef852baf7644fc37a2d4769e69fc69f4211dd4ff0e0ef451426df53e**. Neither found a blocker in the results under the specified assumptions.

Both checked the common modulus of short connectors, integration over semicircles, endpoint continuity, replacement by a short arc, and computation of the degree away from the small disc and the Jordan curve. A nonzero degree charges the enclosed open region outside that disc. The argument principle works by moving the contour inwards, and the open mapping step requires only the empty interior of the Jordan curve. Thus the proof applies even to a boundary of positive planar measure.

The readers checked the uniform oscillation estimate by covering intervals of fixed length, rotation of the upper collar by a half-turn, the metric estimate for one good slice, the variation of constants against the unitary flow, and the use of that same slice for both boundaries. No estimate of the interior image is needed beyond the stated hypotheses on the data. The half-turn separation of ordered pairs converts the uniform conclusion into a positive energy threshold for a switch of ends.

The checks do not prove the existence of regular Floer data, reprove the external action or preferred capping identities, establish priority, or rule out strips with energy above the threshold.
