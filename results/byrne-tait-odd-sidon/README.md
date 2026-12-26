# Byrne–Tait’s odd-length Sidon-set question

**Prior work.** Byrne and Tait's odd-length question was already answered by Mengdi Yao, Zenodo, registered 23 September 2026, [doi:10.5281/zenodo.22918720](https://doi.org/10.5281/zenodo.22918720), Theorem 6.3. Cite that preprint for the answer. This page records a later derivation first committed on 26 November 2026. It is unranked and is not counted as a new resolution. [Details](PROOF.md)

**Lean status:** full. The [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/1001), submitted under the GitHub account [aflah02](https://github.com/aflah02), verifies Cinna Davis’s written proof. The contributor reports using GPT-6.2 Astra.

For every fixed odd length $`k\ge3`$ and index $`h`$, the largest size of a set with distinct ordered $`k`$-fold products is at most $`(1-\varepsilon_{h,k})|\Gamma|^{1/k}`$ for all sufficiently large finite groups $`\Gamma`$ with an abelian subgroup of index $`h`$. The proof also handles even lengths and nonnormal abelian subgroups. This answers the odd-length extension of Byrne and Tait’s density-gap theorem. [Published question](https://doi.org/10.4153/S0008414X26102314)

[Written proof](PROOF.md) · [Independent review and source audit](AUDIT.md) · [Exact coset checks](verify.py) · [Tracking issue #876](https://github.com/1337isnot1337/solved-conjectures/issues/876)

If you use this result, please credit the problem authors and Cinna Davis’s proof, and cite [the project](https://itsdavis.com/) and [the specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/byrne-tait-odd-sidon/PROOF.md).

## Lean verification

The [Lean 4 proof](../../lean/Conjectures/ByrneTaitOddSidon.lean) uses the namespace `ByrneTaitOddSidon`. The ordered multiplication map agrees with the ordinary product of the list of letters, including repetitions.

| Declaration | Statement |
| --- | --- |
| `density_bound` | The explicit density estimate for each finite group with an abelian subgroup of index strictly between one and the alphabet size. |
| `maxSize_uniform_bound` | The explicit bound on the largest Sidon set above the group-order threshold in the written theorem. |
| `maxSize_le_one` | An index-one abelian subgroup forces the largest Sidon set to have size at most one. |
| `bounded_index_gap` | A single positive gap and size threshold work for every group with an abelian subgroup of index at most the prescribed bound, at any fixed word length at least two. |
| `bounded_multiplicity_density`, `abelian_intersection_bound` | The weighted estimate for bounded word multiplicities and the factorial criterion for the intersection with an abelian subgroup. |

The [verification receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/byrne-tait-odd-sidon/verification/receipt.json) records a strict Lean 4.35.0 build and [stock-kernel replay](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/byrne-tait-odd-sidon/verification/replay.log). The [axiom audit](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/byrne-tait-odd-sidon/verification/audit.log) checked all 58 declarations in the module, including 35 private declarations. Only `propext`, `Classical.choice`, and `Quot.sound` occurred.

With the pinned Mathlib dependencies installed, run these commands from the repository root. The first repeats the proof checks. The second independently enumerates the two finite examples.

```sh
python3 scripts/verify_lean_target.py \
  --root Conjectures.ByrneTaitOddSidon \
  --require ByrneTaitOddSidon.wordProduct_eq_list_prod \
  --require ByrneTaitOddSidon.bounded_multiplicity_density \
  --require ByrneTaitOddSidon.abelian_intersection_bound \
  --require ByrneTaitOddSidon.density_bound \
  --require ByrneTaitOddSidon.maxSize_le_one \
  --require ByrneTaitOddSidon.maxSize_uniform_bound \
  --require ByrneTaitOddSidon.uniform_gap \
  --require ByrneTaitOddSidon.bounded_index_gap \
  --out .candidate-artifacts/byrne-tait-odd-sidon
python3 results/byrne-tait-odd-sidon/verify.py
```

## Prove2Me submissions

- [Explicit density bound in any finite group with an abelian subgroup](../../integrations/prove2me/missions/byrne-tait-odd-sidon/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_f6/hex_9b/Sol_Prove2MeByrneTaitNonnormalSidon_explicit_density.lean) · [@kaiyue](https://prove2.me/submissions/2d67be51-abd9-4c11-ae47-f17bac9992b5) · 2026-12-14. Mengdi Yao previously answered the odd-length question. @kaiyue submitted the explicit density inequality in Lean. The separate repository formalization of Cinna Davis’s argument was contributed by @aflah02 using GPT-6.2 Astra. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/e0a95d728c13a61baca79ed8c078b89a4937d428/results/byrne-tait-odd-sidon/README.md)

**Supporting statements**

- [The explicit large-group threshold and density gap](../../integrations/prove2me/missions/byrne-tait-odd-sidon/uniform-gap.lean) · [@kaiyue](https://prove2.me/submissions/42fb359c-404d-42a0-84a5-cc0730e88ffd) · 2026-12-14 · [Lean proof](../../integrations/mission-proofs/live/side/byrne-tait-odd-sidon/uniform-gap.lean)

  For k ≥ 2 and a finite group of order N ≥ 2(2h)ᵏ with an abelian subgroup of index h ≥ 2, every set of size m with injective ordered k-fold multiplication satisfies the bound mᵏ(1 + 1/(2(h − 1))ᵏ) ≤ N. Mengdi Yao settled the odd case for normal abelian subgroups. Cinna Davis’s argument allows nonnormal subgroups. @kaiyue proved the uniform bound in Lean. @aflah02 contributed the separate repository formalization with GPT-6.2 Astra. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/byrne-tait-odd-sidon/PROOF.md) · [Earlier result](https://doi.org/10.5281/zenodo.22918720) · [Formalization](https://github.com/1337isnot1337/solved-conjectures/pull/1001)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
