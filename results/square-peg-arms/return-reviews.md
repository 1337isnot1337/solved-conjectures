# Internal review of the weighted visit criterion

Two independent OpenAI Codex readers checked the [weighted visit proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/return.md) at SHA-256 **5db1ccf1ba3a7415c7903671d69cc8a45ca6dc20ff260bb6a6735efb8b1bb5dd** on 27 December 2026. They used the preceding [geometry and approximation](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/annular.md) and [propagation argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/growth.md). Neither found a blocking gap in the written argument.

One checked the geometric sums in the majorant, comparison on actual subarcs, subtraction of the two conversion errors, the terminal length bound $`2(R+1)^2W`$, and the conditions for the common parameter construction. Use an integer $`N`$ in (5), rounding a real bound down if needed. A spread of at least two contradicts the small width, while a spread of one allows outward motion with total loss at most six times that width. The same reader checked the three ranges of propagation and the two successive estimates for the dyadic sum.

The other checked in particular that both radial signs hold even for a lower arc not crossing the whole interval, and that the rescaled interval starts at $`t\ge s`$. The construction of the comparison using $`N(y/4)`$ avoids a doubling assumption on the majorant. The bound for the unknown oscillation then closes after taking logarithms.

Both readers checked the signed integration identity, the exceptional sets for alternating crossings, the change of angle between adjacent visits and the integrable majorant independent of the parameter subinterval. The resulting uniform convergence at the endpoint suffices in the earlier approximation argument. These are internal mathematical reviews. They do not establish priority or constitute a formal proof.

The posted version at SHA-256 `fbf4cd5cb02dc04992e10447a02f29e74edd42f94aacdf15a36ebf613e858887` spells out the integer convention in (5) and uses the repository's TeX syntax for essential supremum. The argument is unchanged.
