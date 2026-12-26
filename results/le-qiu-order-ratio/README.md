# Lê–Qiu’s order ratio for cyclic groups

How much can the required number of summands increase if every residue must be represented using **exactly** the same number of terms? For the cyclic group of order $`n`$ the largest factor satisfies

```math
g(\mathbb Z/n\mathbb Z)=\sqrt{n/3}+O(n^{1/4}).
```

This answers [Lê and Qiu’s Problem 3](https://home.olemiss.edu/~leth/papers/Additive%20bases%20in%20finite%20abelian%20groups.pdf#page=8). **Every maximizer has two points for every $`n\ge10`$.** The difference must generate. In this range the cyclic group also beats every noncyclic abelian group of the same size.

[Proof](PROOF.md) · [Finite supplement](verify.py) · [Sources and checks](REVIEW.md) · [Issue 1426](https://github.com/1337isnot1337/solved-conjectures/issues/1426)

The proof bounds larger sets by passing to the quotient in which the last proper sumset has no period. For pairs the weak order becomes a directed graph diameter. A translation after adjoining zero lets us apply known double-loop network estimates.

**Verification.** The asymptotic proof is analytic. The stronger classification uses a computer-assisted check below 4,096. Run `python3 verify.py` in this directory with the standard library. There has been no independent mathematical review.

**Lean status:** full. [`LeQiuExactRatio.lean`](../../lean/Conjectures/LeQiuExactRatio.lean) proves the whole theorem with no assumed hypothesis, using only the standard axioms: the asymptotic, the exact maximum and its maximizers from order ten onwards, the comparison with noncyclic groups, and the orders two to nine. The finite checks run in the Lean kernel. See the [formalization scope](FORMALIZATION.md).

If you use the result, please cite [Cinna Davis’s project](https://itsdavis.com/) and the [proof](PROOF.md), credit the authors, and retain credit to [Lê and Qiu](https://doi.org/10.2140/involve.2025.18.737) for the problem and the earlier authors for the diameter bounds.

## Prove2Me submissions

- [Every maximizer of the cyclic order ratio has two elements](../../integrations/prove2me/missions/le-qiu-order-ratio/goal.lean) · [@vincentmele](https://prove2.me/submissions/56b5cb01-a214-43d8-af61-17842b5d60a2) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/le-qiu-order-ratio.lean)

  For every n ≥ 10, each subset of the cyclic group of order n maximizing the ratio of strong to weak order consists of two points whose difference generates the group, leaving the asymptotic in Lê and Qiu’s Problem 3 outside this goal. @FarzanAhmedHossain formalized the order and Kneser lemmas with Claude Opus 5.5 and the exact ratio theorem with Claude Opus 5.6 for the proof by OpenAI Codex in Cinna Davis’s project. @vincentmele ported these arguments and related tuple representations to sumsets. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/cfe22227b4a776e954616e0cbd3c90c32379ee28/lean/Conjectures/LeQiuExactRatio.lean) · [Order ratio](https://github.com/1337isnot1337/solved-conjectures/blob/9277884f213f7f9f67717a766df8ed5fe7746ac1/lean/Conjectures/LeQiuOrderRatio.lean) · [Exact order](https://github.com/1337isnot1337/solved-conjectures/blob/cffc10d010a2fef35612a7b31abc9ac46522e7a7/lean/Conjectures/PlagneExactOrder.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
