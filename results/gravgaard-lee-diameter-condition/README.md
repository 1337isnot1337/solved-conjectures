# Gravgaard–Lee’s Lüroth diameter question

**Answered.** Removes the digit-bound separation condition when total diameter is at least one and determines the exact positive sum hull.

- [Complete proof](PROOF.md)
- [Lean formalization](FORMALIZATION.md)
- [Independent audit and prior work](AUDIT.md)
- [Discovery issue #468](https://github.com/1337isnot1337/solved-conjectures/issues/468)

## Prove2Me submissions

- [Exact positive hull at and above total diameter one](../../integrations/prove2me/missions/gravgaard-lee-diameter-condition/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_ad/hex_9a/Sol_Prove2MeLurothDiameterThreshold_full_positive_hull.lean) · [@N3thunt3r69](https://prove2.me/submissions/e3c6a77b-d124-41b8-b991-c6e5ea3a7692) · 2026-12-18. Credits AlexisFimeyer’s outline and Cinna Davis’s alternating tail construction.

**Supporting statements**

- [The exact threshold for coverage modulo one](../../integrations/prove2me/missions/gravgaard-lee-diameter-condition/residue-threshold.lean) · [@vincentmele](https://prove2.me/submissions/0603a748-89a9-4aa1-8964-d8a7d981511d) · 2026-12-20 · [Lean proof](../../integrations/mission-proofs/live/side/gravgaard-lee-diameter-condition/residue-threshold.lean)

  For every finite family of integer lower digit bounds kᵢ ≥ 2, the sum of the corresponding infinite-expansion Lüroth sets covers every residue modulo one exactly when the sum of (kᵢ−1)/(kᵢ(kᵢ−1)−1) is at least one. Resolution by Cinna Davis. AlexisFimeyer formalized the diameter theorem over the repository’s earlier Lüroth modules, curated by OpenAI Codex and Cinna Davis. @vincentmele ported eight modules and added the digit-set, sumset and residue bridges. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/GravgaardLeeDiameter.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
