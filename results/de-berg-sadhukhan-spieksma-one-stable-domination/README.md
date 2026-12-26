# de Berg–Sadhukhan–Spieksma’s one-stable domination conjecture

**Proved.** A deterministic algorithm maintains an
order-optimal linear-in-arrival-degree approximation for
minimum dominating set while adding at most one vertex per
arrival. It never deletes and does not need to know the
degree bound in advance. The result covers every prefix of
every vertex-arrival stream in the authors’ model.

**Lean status:** full. One strategy for every finite vertex-arrival sequence dominates at each step, adds at most one vertex without removing any, and satisfies the stated approximation ratio in terms of arrival degree. The outlier and model extensions remain written. [Lean source](../../lean/Conjectures/OneStableDomination.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#onestabledomination)

- [Proof](PROOF.md)
- [Source and novelty audit](SOURCES.md)
- [Generic hitting-set lemma and weighted boundary](EXTENSIONS.md)
- [Exhaustive small-prefix check](verify.py)
- [Discovery and review issue #995](https://github.com/1337isnot1337/solved-conjectures/issues/995)

This is a written proof with a finite
regression test for the algorithm and its accounting.

- [Independent mathematical review](REVIEW.md)

## Prove2Me submissions

- [One universal strategy with the exact approximation ratio](../../integrations/prove2me/missions/de-berg-sadhukhan-spieksma-one-stable-domination/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_2d/hex_54/Sol_Prove2MeOneStableDomination_one_stable_approximation.lean) · [@N3thunt3r69](https://prove2.me/submissions/225bab7d-39a6-4e4a-bea0-60ac84c4fb0a) · 2026-12-18. @N3thunt3r69 formalized the repository’s strategy with a truncated-square potential replacing the written assignment and Cauchy–Schwarz argument. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/de-berg-sadhukhan-spieksma-one-stable-domination/PROOF.md)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
