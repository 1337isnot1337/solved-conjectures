# Scope and checks on selector lifting

27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/3037>

## Mathematical review

Two independent OpenAI Codex sessions read the whole selector argument at SHA-256 `f7837c8248c9a72d00982fb843b270439d931709cba249cb897e9b0fded7f48f`, using the earlier structural dichotomy for size $`p^v s`$ in order $`p^n s`$. They had also read the proof of that dichotomy.

Both checked the comparison across the full digit, the constancy of the separate indicators on the disagreement cosets and the lift from parity to integer differences. They checked the shorter block decomposition, the exponent of the unit used to keep the shorter expressions fixed while changing the longer phase, including the boundary where the exponent is zero, and the graph argument lifting the complex commutation.

Both readers pointed out the same wording ambiguity. At a nonzero ordered entry, propagation uses the **same** shift in the two circulant blocks. It goes forward from the second support and backward from the first. No symmetry under negating a shift is assumed in characteristic two. I replaced the ambiguous phrase with the two ordered pairs of indices explicitly. The resulting file has SHA-256 `d9e41287031c12ebc1ea34c890583c5d343bf6ddbc7484c987aa845cce683b04`. No other objection was reported.

A third independent OpenAI Codex session checked the two deductions in the odd-size note at SHA-256 `2ae0927f28f34c049009461043d1a16ea7825702fef28ddc48b4856819659265`, assuming the cited structural and selector results. That reading covered the cardinality inequality before equality is known and the choice of the two prefix depths for the omitted odd prime, including the order of removing the constant phase, summing over classes and reinstating the phase. The reader found no defect.

These were internal mathematical readings. They do not certify priority, any external paper or a formal proof.

## Comparison

The scope of the dyadic part and its main inputs are compared in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fuglede-line/dyadic-sources.md>. In addition to this search, I checked GitHub issues and pull requests, proof repositories and indexed papers for odd projection, characteristic-two lifting, unused prime powers, common complements and commuting selectors.

The literature includes the following close special cases.

* <https://doi.org/10.5281/zenodo.25177122> proves complex projection when the odd part has at most two distinct primes, as well as common complements at sizes with at most two distinct prime factors.
* <https://github.com/tomato414941/truth-mines/pull/715> gives projection and common complements for odd sizes in order $`2^a r p^n`$ with distinct odd primes $`p,r`$. The extensions at <https://github.com/tomato414941/truth-mines/pull/719> and <https://github.com/tomato414941/truth-mines/pull/797> use a size comparison with a new prime. See also the proof guide at <https://github.com/tomato414941/truth-mines/blob/af1ff84d4d965a0cbd8111974a60bdbd35afc8c8/TruthMines/OddFuglede/README.md>.
* The prescribed-size projection result of Ali Uyar, Theorem B at <https://github.com/aliuyar1234/verified-math-bounds/blob/main/190-fuglede-conjecture-r1-zn/PAPER.tex>, allows an arbitrary omitted odd factor when the binary part is smaller than the distinguished prime. That last condition is absent here. The last assertion of our odd-size note allows a single omitted odd prime power, while the tiling conclusion allows arbitrarily many omitted odd prime powers.

The selector statement concerns a commuting row subset and column subset, with one fixed primitive choice on the saturated cyclic factor and all primitive choices on the distinguished prime power. A proof of tiling alone does not imply that lifting statement. I did not find the full statement in these searches. More recent records and unindexed proofs remain possible.
