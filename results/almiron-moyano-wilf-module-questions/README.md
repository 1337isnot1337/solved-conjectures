# Almirón–Moyano-Fernández’s Wilf-module questions

**Answered.** Answers the small Wilf-threshold gap question negatively and characterizes exact normalized semimodule thresholds through multiplicity and the gap poset.

- [Complete proof](PROOF.md)
- [Exact semimodule threshold classification](MODULE-THRESHOLDS.md)
- [Independent audit and earlier work](AUDIT.md)
- [Discovery issue #486](https://github.com/1337isnot1337/solved-conjectures/issues/486)

- **Lean status:** full for the stated normalized questions and the two-generator supplement. [Proof and receipt](LEAN.md).

## Prove2Me submissions

- [The maximum over all gaps is exactly 4−m](../../integrations/prove2me/missions/almiron-moyano-wilf-gap/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_7b/hex_f1/Sol_Prove2MeAlmironMoyanoWilfGap_threshold_two_family.lean) · [@ichxorya](https://prove2.me/submissions/4c704f0a-1496-46ea-a305-e6587098b3bc) · 2026-12-11
- [Uniform normalized-module threshold equals multiplicity](../../integrations/prove2me/missions/almiron-moyano-wilf-module-questions/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_fc/hex_df/Sol_Prove2MeAlmironMoyanoWilfThreshold_uniform_threshold.lean) · [@ichxorya](https://prove2.me/submissions/729f6cb6-2533-48a0-b2a0-e6dc6d335ada) · 2026-12-11

**Supporting statements**

- [The threshold stays sharp across semigroups at each fixed generator count](../../integrations/prove2me/missions/almiron-moyano-wilf-module-questions/uniform-at-generator-count.lean) · [@kaiyue](https://prove2.me/submissions/6d1c387f-d03c-46d6-8cab-be158da5bce4) · 2026-12-14 · [Lean proof](../../integrations/mission-proofs/live/side/almiron-moyano-wilf-module-questions/uniform-at-generator-count.lean)

  For m ≥ 2 and 1 ≤ r ≤ m, the least positive k making the Wilf value nonnegative for every normalized module with r minimal generators over every numerical semigroup of multiplicity m is m. OpenAI Codex and Cinna Davis gave the uniform threshold argument for Almirón and Moyano-Fernández’s question. @kaiyue formalized this case using semigroups containing every integer from m² onward. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/almiron-moyano-wilf-module-questions/MODULE-THRESHOLDS.md)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
