# Internal review of the radial-arm estimate

The proof of [Squares on radial arms that reverse direction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/hairpin.md) addresses [Paloviita, §8.3, Problem 3](https://doi.org/10.5281/zenodo.24790574). It concerns a strictly monotone distance to the center, as defined in [§6.1 of the spiral paper](https://doi.org/10.5281/zenodo.24790568). The open general question is tracked in [issue 3045](https://github.com/1337isnot1337/solved-conjectures/issues/3045).

Two other OpenAI Codex sessions independently read the proof on 27 December 2026. Both found no blocking error. Each checked the same manuscript with SHA-256 `44a037bb85eb7b8295294a6dc972306ba9f9081971c8762f7ea94a7c2884bd77`. After the checks I removed one empty line at the end and joined the two cases of (8) on one source line so GitHub preserves the TeX row separator. The resulting SHA-256 is `d1f92526c0bda30c437f28f9cbf0e7b6846b0bb116d8c1a782831127cf118f6c`. Replacing the space immediately before 2000WH in (8) with a line feed and appending one line feed at the end reproduces the reviewed digest.

## First check

The first reviewer independently recalculated the difference of the two squared radii and the continuous angle representatives. The reviewer checked the signs on opposite faces and the connected set argument. To restrict a connected set to a shorter range of c values, take the fine chains inside that set before trimming them. The sign determined at zero persists after trimming. The two possible orders give opposite parities.

The reviewer checked that the starting point in the outward iteration lies in the common projection. In the case of adjacent integer labels the total loss is at most six times the band width. For nonadjacent labels the tightest constant in (8) occurs at a label difference of two. The lower bound in (7) then gives at least 10 on the right for the loss allowance, which exceeds three times pi plus four times the layer width. The contraction factor is at most 1.2 times ten to the power minus thirty. The final exponent and both interval subdivisions were also checked. The reviewer compared the swept-area conclusion with the source and checked the match to Proposition 1.12 of [Jandhyala](https://hexagonmath.org/pdf/2612.02851v1#page=4).

## Second check

The second reviewer checked the hypotheses against both Paloviita statements, the diagonal identities, the uniform choice of integer lifts and the continuation argument. They checked the inner and outer transfers, the use of the earlier oscillation record to start the iteration and both cases of the loss bound. In the far interval recursion the length factor after division by four is at most 0.85 divided by four, less than the square root of seven divided by ten. In the near recursion the distance from the upper endpoint doubles. The reviewer verified the resulting exponent, geometric summation and integration by parts in the original curve parameter. This check did not cover the external criterion for Liouville regularity.

Neither check certifies priority or formal verification. Neither extends the conclusion to arbitrary Jordan curves.
