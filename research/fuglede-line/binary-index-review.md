# Written checks on the binary index theorem

27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/3037>

Three independent OpenAI Codex sessions read the proof with SHA-256 `f69911dd6c09cc96cb59737236fc1f7969ec0d7debd99f140f32ce63ab2826d0` before the research update. They took the previously checked binary prime-power count as input. The readings reported no gap within that scope.

* The first reader checked the independent prefix valuation minima, the changes of one prescribed digit in just one reachable subtree, the averaging in the exceptional case, the two possibilities for the first difference after deletion and the use of units in the lift.
* The second reader checked the order exclusions for both direct constructions, the weighted sums when the only possibly unbalanced prescribed position is left free, and the transfer of parity to child counts in the binary tree. The reader also checked the common-complement lifting.
* The third reader covered the empty list of missing positions, the base case, the possibility that the first zero precedes the first retained position, and the independence of the two choices below the exceptional position. The reader checked that the deleted character depends only on the part shared by the two paired columns in the case where the row words agree through the retained position.

These are manuscript readings. They do not constitute formal verification or a priority determination. The full spectral-to-tiling problem on the line is outside the claimed scope.

A fourth reader checked the arithmetic consequence in the accompanying density note at SHA-256 `411edd9f130db43a9b8cc7b1910fe440f567accd9baadaf80a3921da77b21a28`, assuming the two reduction results. The only integers that survive the prime-power inequalities strictly between one and 360/13 are twelve and twenty-four.
