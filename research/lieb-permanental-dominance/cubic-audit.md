# Cubic comparison review record

27 December 2026. Partial research for <https://github.com/1337isnot1337/solved-conjectures/issues/351>. The target is Lieb’s Conjecture α on page 127 of <https://iumj.s3-us-west-2.amazonaws.com/abstracts/16008_abs.pdf>. The remaining application of the block inequality to arbitrary subgroups uses the premises listed at <https://doi.org/10.5281/zenodo.25305321> and <https://doi.org/10.5281/zenodo.25438560>.

## Fixed lists

An independent OpenAI Codex session reviewed the proof at <https://github.com/1337isnot1337/solved-conjectures/blob/c35d3e94e887c4e04a186c231a25c755a44497dc/research/lieb-permanental-dominance/cubic-field.md> and the complete source of <https://github.com/1337isnot1337/solved-conjectures/blob/c35d3e94e887c4e04a186c231a25c755a44497dc/research/lieb-permanental-dominance/check_cubic_field.py>.

The reviewer checked the change of measure, scalar support and stationarity equations, the normalization in the three-column permanent bound, and the sign of the relative entropy comparison. The two chord estimates give the stated entropy loss. In the matching representation the path colors count each orientation once, including the transposition case. The reviewer checked the two row caps, the fraction of low-movement vertices, the singleton counterexample to the random-sublist assertion and the rational enclosure logic, and found no gap. The author ran the checker on the committed files. The reviewer independently ran the same Git blob with Python 3.12.3 in isolated mode. The radial and normalization tests and all five movement intervals passed on both runs. The lowest reported endpoint bound was 0.8911199 to seven decimal places. The checker verifies constants, leaving the analytic arguments to the written proof.

## Cofactors

A second independent OpenAI Codex session reviewed the proof at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/lieb-permanental-dominance/fixation-cofactors.md> with SHA-256 `44f8eb5d393e7167d1efa0b1c836b5cb33c6ad60284a543e62260c0814fc5ed2`.

This reviewer checked the two possible path endpoints, including coincident labels on opposite sides, injectivity under reversal and the indices in the column expansion. The nonnegative matrix argument gives a strict spectral bound because the normalized cofactor matrix has positive diagonal. The reviewer also checked the predecessor and successor expansion, the phase choice in the quadratic form, the tail bound for the number of moved indices and the limiting sharpness ratio. No gap was found.

These reviews cover the two partial arguments. They do not establish priority, a formal verification, the remaining cubic comparison or the hypotheses of the subgroup reduction.
