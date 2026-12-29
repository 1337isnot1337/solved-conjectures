# Chen–Kitaev–Zhang's record conjectures

[Catalogue](../../CONTENTS.md) · [Proof](PROOF.md) · [Sources](SOURCES.md) · [Independent audit](AUDIT.md)

## Result

The original Conjectures 1 and 3 in Chen, Kitaev and Zhang's *Distributions of statistics on separable permutations* hold in full.

For every length at least three, each of the four record distributions on separable permutations is unimodal with a maximum at two records. For every positive length, the right-maxima and left-minima distributions on reducible separable permutations are weakly decreasing from one record, as are the left-maxima and right-minima distributions on irreducible separable permutations.

The proof establishes three new coefficient comparisons and uses the credited, previously public all-index tail argument for Conjecture 2. The written proof reconstructs that argument and its exact certificates. Conjecture 2 adds no new resolution. The two source assertions are recorded together as one named result package.

## Review and priority

**Later comparison.** [Antoine Olivier’s 27 November deposit](https://zenodo.org/records/24607139), [2 December paper](https://zenodo.org/records/24746793) and [28 December revision](https://zenodo.org/records/25701738/files/ckz-v2-code-certificates-v6.pdf#page=1) report strict forms of all three conjectures. The last version specifies unique peaks beyond the small-size ties. These later claims overlap both results here and the earlier input for Conjecture 2. The November search below predates these deposits.

The complete written proof passed a separate internal mathematical audit. The [source audit](SOURCES.md) records both search engines, primary manuscripts, author records and public solution archives. No earlier resolution of Conjectures 1 or 3 was found in those sources. The publisher's complete typeset body and every citing paper were not exhaustively retrieved; priority remains uncertain.

**Lean status:** complete for the stated Conjectures 1 and 3. [`CKZBridge.lean`](../../lean/Conjectures/CKZBridge.lean) proves the four actual record distributions are unimodal with a maximum at two for every length at least three, and the four stated reducible/irreducible distributions decrease from one at every positive length. The proof imports the credited [source-pinned trureturing Conjecture 2 and permutation decomposition](../../lean/Conjectures/CKZUpstream/PROVENANCE.md) and proves the remaining low-record inequalities with direct Pell certificates. Strict standalone compilation, a 1,132-theorem axiom audit and isolated stock-kernel replay passed; the combined repository gate is pending.

## Reproduce

From the repository root:

```bash
python3 results/chen-kitaev-zhang-records/verify.py
```

Only Python's standard library is required. The script checks all polynomial identities and sixteen certificates and regenerates [ckz_certificates.json](ckz_certificates.json). It also enumerates separable permutations through length eight to check the source conventions. Those finite rows are not the basis of the all-length theorem.

## Source

Joanna N. Chen, Sergey Kitaev and Philip B. Zhang, *Distributions of statistics on separable permutations*, Discrete Applied Mathematics 355 (2024), 169–179, [doi:10.1016/j.dam.2024.05.004](https://doi.org/10.1016/j.dam.2024.05.004), [author manuscript](https://arxiv.org/html/2404.18517v1), original Conjectures 1 and 3.

Research and review: [issue 157](https://github.com/1337isnot1337/solved-conjectures/issues/157).

## Prove2Me submissions

- [Four full distributions with a maximum at two](../../integrations/prove2me/missions/chen-kitaev-zhang-records/goal.lean) · [Lean port](../../integrations/mission-proofs/live/chen-kitaev-zhang-records.lean) · [@vincentmele](https://prove2.me/submissions/96d434f4-ca8d-44db-8dde-33b1b132e489) · 2026-12-20. Port of [the Lean proof at 63769c62](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/CKZBridge.lean). Includes the [trureturing proof of the tail bound](https://github.com/the-omega-institute/trureturing/tree/bba1aad31d92f0ac31774c3a7e7c04a3db945c56).

**Supporting statements**

- [Four restrictions decreasing from one record](../../integrations/prove2me/missions/chen-kitaev-zhang-records/four-component-distributions.lean) · [@vincentmele](https://prove2.me/submissions/3bba58c3-258a-4793-9e23-1440de5620d6) · 2026-12-20 · [Lean proof](../../integrations/mission-proofs/live/side/chen-kitaev-zhang-records/four-component-distributions.lean)

  At every positive length, counts decrease weakly from one record onward for right maxima and left minima of reducible separable permutations and for left maxima and right minima of irreducible ones, proving Chen–Kitaev–Zhang Conjecture 3. OpenAI Codex and Cinna Davis combined the trureturing project’s earlier tail proof and decomposition with new coefficient comparisons. @vincentmele ported the Lean modules and proved that the pattern, class and record counts agree. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/CKZBridge.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
