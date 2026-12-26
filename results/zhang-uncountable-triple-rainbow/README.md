# Zhang’s uncountable triple rainbow problem

[Question 5.5](https://jingjzzhang.github.io/EvenMoreResultsRainbowRamsey.pdf#page=15) asks whether it is consistent that every 2-bounded colouring of triples of the first uncountable ordinal has an uncountable rainbow, and whether PFA implies that.

**Lean status:** full. Lean proves the prescribed pair collision on the first uncountable ordinal, the two-element fiber bound, and no uncountable rainbow for every finite arity at least three. Question 5.4 is separate. [Lean source](../../lean/Conjectures/ZhangRainbowArities.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#zhangrainbowarities)

**Answer: no, in ZFC.** Use the colour of the two largest vertices to prescribe one pair of smaller vertices that will receive the same triple colour. Each top pair has only one such instruction. Todorčević's strong pair colouring makes the instruction occur in every uncountable set after fixing the two smaller vertices.

- [Proof](PROOF.md) and [one-page manuscript source](note.tex)
- [Prior-art audit](PRIOR-ART.md)
- [Independent review](REVIEW.md)
- [Finite rule checks](check_ordered_matching.py): 896 exhaustive instructions and 5,000 seeded cases. This checks the matching rule, not the infinite partition theorem.
- [Research issue #1087](https://github.com/1337isnot1337/solved-conjectures/issues/1087)

The separate Question 5.4 about countable order types is not claimed. The independent internal review passed. There has been no external referee report.

## Prove2Me submissions

- [Uncountable triple coloring with collisions for every prescribed pair](../../integrations/prove2me/missions/zhang-uncountable-triple-rainbow/goal.lean) · [@vincentmele](https://prove2.me/submissions/ddb37aaa-99c6-4b27-b15a-4fa9e242b44b) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/zhang-uncountable-triple-rainbow.lean)

  There is a two-bounded coloring of triples of ω₁ such that for every u < v and every uncountable set above v, some a < b in the set give the same color to (u,a,b) and (v,a,b). Cinna Davis’s construction uses Todorčević’s strong pair coloring. @vincentmele ported the Lean proof by OpenAI Codex and Cinna Davis, including the square-bracket argument of Rinot and Todorčević, and transported it across universes. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/d4d2f269779610cfb43d7b2c25455af6687fc8cc/lean/Conjectures/ZhangRainbow.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
