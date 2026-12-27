# Checks on the smallest-prime reduction

27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/3037>

An independent OpenAI Codex session read the full argument at SHA-256 `cee4d4c018294b25d54228913b6d27fd321a198bace5f04343d461485828d75a`, taking the cited final deletion and lifting argument with $`p`$ children as given. The reader checked the upper bounds on both independent valuation minima, both alternatives in the packing count, weighted splitting with adaptive digit choices, and the separate subtree counts through the last averaging step. No gap was reported.

Two other sessions checked the preceding version at SHA-256 `62814a49cf8df3089def997120e38ce1505f5dbdb47eeebb79db4368a5cffd66`. They checked the case of one missing splitting position, the empty tree and the possibility that the valuation in the size is larger than in the order. They also checked the adaptation of the binary deletion and lifting argument to $`p`$ children. Both recommended making the thresholds for successful packings explicit. The full argument incorporates that clarification.

The [binary proof and its review](https://github.com/1337isnot1337/solved-conjectures/commit/3d2dc3a5166643cdf8c15f7d005d22b0b804d045) supply the shared steps. The present proof derives its own bounds on the two lists of splitting positions. These are written reviews and do not claim formal verification or priority.
