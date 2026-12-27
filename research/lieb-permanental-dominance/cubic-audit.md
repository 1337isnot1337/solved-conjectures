# Cubic comparison review record

27 December 2026. Partial research for <https://github.com/1337isnot1337/solved-conjectures/issues/351>. The target is Lieb’s Conjecture α on page 127 of <https://iumj.s3-us-west-2.amazonaws.com/abstracts/16008_abs.pdf>. The remaining application of the block inequality to arbitrary subgroups uses the premises listed at <https://doi.org/10.5281/zenodo.25305321> and <https://doi.org/10.5281/zenodo.25438560>.

## Fixed lists

An independent OpenAI Codex session reviewed the proof at <https://github.com/1337isnot1337/solved-conjectures/blob/c35d3e94e887c4e04a186c231a25c755a44497dc/research/lieb-permanental-dominance/cubic-field.md> and the complete source of <https://github.com/1337isnot1337/solved-conjectures/blob/c35d3e94e887c4e04a186c231a25c755a44497dc/research/lieb-permanental-dominance/check_cubic_field.py>.

The reviewer checked the change of measure, scalar support and stationarity equations, the normalization in the three-column permanent bound, and the sign of the relative entropy comparison. The two chord estimates give the stated entropy loss. In the matching representation the path colors count each orientation once, including the transposition case. The reviewer checked the two row caps, the fraction of low-movement vertices, the singleton counterexample to the random-sublist assertion and the rational enclosure logic, and found no gap. The author ran the checker on the committed files. The reviewer independently ran the same Git blob with Python 3.12.3 in isolated mode. The radial and normalization tests and all five movement intervals passed on both runs. The lowest reported endpoint bound was 0.8911199 to seven decimal places. The checker verifies constants, leaving the analytic arguments to the written proof.

## Cofactors

A second independent OpenAI Codex session reviewed the proof at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/lieb-permanental-dominance/fixation-cofactors.md> with SHA-256 `44f8eb5d393e7167d1efa0b1c836b5cb33c6ad60284a543e62260c0814fc5ed2`.

This reviewer checked the two possible path endpoints, including coincident labels on opposite sides, injectivity under reversal and the indices in the column expansion. The nonnegative matrix argument gives a strict spectral bound because the normalized cofactor matrix has positive diagonal. The reviewer also checked the predecessor and successor expansion, the phase choice in the quadratic form, the tail bound for the number of moved indices and the limiting sharpness ratio. No gap was found.

These reviews cover the two partial arguments. They do not establish priority, a formal verification, the remaining cubic comparison or the hypotheses of the subgroup reduction.

## Mixed frame and one-particle density

On 27 December 2026 the fixed-list reviewer independently checked <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/lieb-permanental-dominance/mixed-frame.md> at SHA-256 `fa010d261e69ff4d014f25577c226c54f796cba0cfd498473b4fdeacf89ba82c`. The published version at SHA-256 `02bc9f45282f25f9bebd8c87915232643426c930739e773458c626621f0ed5d4` uses a LaTeX command for the less-than sign in the sum over pairs to prevent an HTML parsing error. This is the only difference from the reviewed file. The imaginary translates preserve the two weighted column masses and the remaining Gram spectrum. The reviewer checked the flattening with complex coefficients, the two applications of the three-lines theorem, and the scalar minimum. No gap was found in that estimate. Applying it to the cubic comparison still requires an appropriate lower bound at each block.

## Small-covariance estimate

On 27 December 2026 the cofactor reviewer checked <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/lieb-permanental-dominance/weak-covariance.md> at SHA-256 `3aeafcc96444aa4e54eaee22c9be6a09e8ed324b4fcbd272bec3f6903d93d1ae`. This independent check covered exponential integration by parts, the exchange of two exponential variables, both coefficient ranges, the numerical bounds, the use of eigenvalue monotonicity without a commutativity assumption, the complex coefficient convention and successive replacements. The reviewer found no gap in the stated small-covariance and multiplication form inequalities. The intermediate range and the compatibility with further estimates remain open here.

## Gaussian cylinders and selection

On 27 December 2026 the fixed-list reviewer independently checked the cylinder estimate and its logarithmic convex-order consequence at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/lieb-permanental-dominance/gaussian-cylinders.md>, SHA-256 `3bd6c440a1f2879e1f41ae91eae813c92a250b524e0e81b86192c31b805f804e`. The published version at SHA-256 `a7aa183958ed0b88beb1b230d454c863e6eae513ba864ae26d13865bd3197c19` differs only in the typesetting of less-than signs in three displays. The review covered the application of Berndtsson's Theorem 1.1, the concavity sign, radial conditioning, the sublevel domain and the limiting argument for convex tests. The original normalizing constant stays fixed. The reviewer found no gap.

A separate independent check by the cofactor reviewer covered the selection estimate at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/lieb-permanental-dominance/gaussian-selection.md>, SHA-256 `fda0873c17d3ea726728a2b59b0406b15299af08e735b81091ccddf8d87a8039`. Taking the matching hypothesis and the cylinder comparison as inputs, this review checked the support of the trial law, conditional relative entropy, the nonpositive coefficient of the set entropy and the logistic optimization. No gap was found. These reviews do not establish priority or give a full proof of either permanent conjecture.
