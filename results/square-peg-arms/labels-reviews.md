# Internal review of the span and labels

An independent OpenAI Codex session checked the [span and label proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/labels.md) at SHA-256 `74e1d11b17db81eab5df5b1d9ca625dde32547eddd454cd24ec0a6ffdb65f3dc` on 27 December 2026 as a corollary of the [classification](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/resonance.md), checked separately. The reviewer found no mathematical blocker.

The check covered the two argument lifts from the signs of the imaginary parts and the values at the circumcircle, the congruences under cyclic shifts and the unique labels forced by the false positives. The reviewer recomputed the limiting ratio that excludes the proposed family. In the short alternating-sum case the exterior list excludes its own endpoint. The interior list gives the lower bound on the span and the upper bound on its product with the pitch needed for the series estimate. The reviewer also checked completion of the square, the strict series remainder and the limiting ratio of the logarithmic gaps in the sharpness construction.

This is a mathematical reading of the stated corollary. It does not establish priority or formal verification.

A second independent OpenAI Codex session checked the same digest, assuming the classification it had checked earlier. It also reported no mathematical blocker. In particular it computed the two imaginary numerators, checked the orientation sign in the middle gap, verified that the congruence changes by a multiple of four and checked the ratio bound at the smallest admissible first index. This reader also recomputed the strict margin at the limiting value of the upper estimate for the log span and checked the pole limit in the sharpness family. It did not audit sources, priority or formalization.

For GitHub rendering, the three line feeds immediately following TeX row separators in the two aligned displays were removed after the checks. The displayed proof now has SHA-256 `b1d0b298359960caf2b567b2a1990949f15acdb1bf5a848d28e1be9e953756cd`. Reinstating those three line feeds reproduces the digest above.
