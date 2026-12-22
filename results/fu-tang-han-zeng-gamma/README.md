# Fu–Tang–Han–Zeng’s gamma-positivity conjecture for 123-avoiding derangements

**Contribution and proof:** [@Krabs-dev](https://github.com/Krabs-dev) (Yassine Smara, [ORCID 0009-0004-2148-2202](https://orcid.org/0009-0004-2148-2202)), 3 December 2026. **Verification:** complete written proof and complete Lean 4 formalization of the conjecture, checked here by strict compilation, the all-owned axiom audit and stock-kernel replay. Not externally refereed.

Let $`\mathfrak D_n(123)`$ be the set of derangements of $`\{1,\dots,n\}`$ with no increasing subsequence of length three, and let

```math
G_n(t)=\sum_{\pi\in\mathfrak D_n(123)}t^{\mathop{\mathrm{exc}}\pi}=\sum_{j=0}^{\lfloor n/2\rfloor}\gamma_{n,j}\,t^j(1+t)^{n-2j},
```

where $`\mathop{\mathrm{exc}}\pi`$ counts the indices $`i`$ with $`\pi(i)>i`$. The polynomial is palindromic with centre $`n/2`$, so this $`\gamma`$-expansion exists and is unique.

**Conjecture** ([Fu–Tang–Han–Zeng, Conjecture 5.11](https://arxiv.org/abs/1805.08945))**.** For any $`n\ge1`$, $`G_n(t)`$ has nonnegative coefficients in its $`\gamma`$-expansion. Moreover, there is a sequence $`(F_m)_{m\ge1}`$ of positive integers such that $`G_n(-1)=(-1)^{n/2}F_{n/2}`$ if $`n`$ is even and $`G_n(-1)=0`$ if $`n`$ is odd.

Source: S. Fu, D. Tang, B. Han and J. Zeng, *(q,t)-Catalan numbers: gamma expansions, pattern avoidances, and the (−1)-phenomenon*, Adv. in Appl. Math. 106 (2019), 57–95, [DOI 10.1016/j.aam.2019.01.009](https://doi.org/10.1016/j.aam.2019.01.009), Conjecture 5.11 ([arXiv:1805.08945](https://arxiv.org/abs/1805.08945)). It is the single case left open in their Table 4 classification of the $`(-1)`$-phenomenon for one pattern of length three.

**Theorem.** For every $`n\ge1`$ and every $`j`$, $`\gamma_{n,j}\ge0`$. For every $`m\ge1`$, $`\gamma_{2m,m}\ge C_m^2`$, where $`C_m`$ is the $`m`$-th Catalan number. Hence the conjecture holds with $`F_m=\gamma_{2m,m}`$, and $`(-1)^mG_{2m}(-1)\ge C_m^2>0`$.

The vanishing at $`t=-1`$ for odd $`n`$ and the identity $`G_{2m}(-1)=(-1)^m\gamma_{2m,m}`$ follow from palindromicity alone. The conjecture is therefore equivalent to $`\gamma_{n,j}\ge0`$ for all $`n,j`$ together with $`\gamma_{2m,m}>0`$. The proof encodes a 123-avoiding permutation by a canonical splitting into two decreasing subsequences, recorded by a row word and a column word. It partitions the derangements into explicit groups. Each group is in bijection with pairs of ballot paths and an orientation of its mixed central indices, subject to one balance condition. Inside a group the excedance number depends only on the orientation of the active indices. The group polynomial is then obtained from a product of two ballot numbers by diagonal multipliers and by forgetting variables of a symmetric multi-affine polynomial. These operations preserve $`\gamma`$-nonnegativity. The group of the decreasing permutation contributes $`C_m^2t^m`$ when $`n=2m`$.

## Scope and prior work

- This is a complete resolution of both assertions of Conjecture 5.11, with the explicit bound $`F_m\ge C_m^2`$. No closed formula for $`F_m`$ or $`\gamma_{n,j}`$ is claimed, and real-rootedness of $`G_n`$ remains open (checked only for $`n\le16`$).
- The repository's earlier [partial result on the research branch](https://github.com/1337isnot1337/solved-conjectures/blob/54e5c55eb18f6d13dbf8c5d60b2d18122140770f/research/fu-tang-han-zeng-derangements/extremal-support.md) (issue [#367](https://github.com/1337isnot1337/solved-conjectures/issues/367)) determines the exact support $`\lceil n/3\rceil\le k\le\lfloor2n/3\rfloor`$ of $`G_n`$ and shows that both extreme coefficients of $`G_{3m}`$ equal $`C_m`$. That note does not address $`\gamma`$-nonnegativity or the sign. The paper credits it in Remark 7.1 and does not use it.
- V. Vatter's survey ([DMTCS 28:1 (2026), #10, DOI 10.46298/dmtcs.17543](https://doi.org/10.46298/dmtcs.17543), §4 and “Updates and acknowledgements”) records that Qixuan Fu has reported a proof of the sign assertion, $`(-1)^{n/2}G_n(-1)>0`$ for every even $`n\ge2`$. We know of no written account of that proof. It would not cover the $`\gamma`$-nonnegativity, for which we know of no earlier proof or claimed proof.

## Files and links

| File | Contents |
| --- | --- |
| [Proof](PROOF.md) | Complete Markdown transcription of the paper, including the numerical tables and the description of the formalization. |
| [Lean root module](../../lean/Conjectures/FuTangHanZengGamma.lean) | Nine-module development; the statement is in [Statement.lean](../../lean/Conjectures/FuTangHanZengGamma/Statement.lean). |
| [Verification receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/fu-tang-han-zeng-gamma/verification/receipt.json) · [Audit source](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/fu-tang-han-zeng-gamma/verification/TargetAudit.lean) | Scoped Lean gate in this repository. |

- Paper: Y. Smara, *Gamma-positivity of the excedance polynomial of 123-avoiding derangements*, December 3, 2026, [DOI 10.5281/zenodo.24798526](https://doi.org/10.5281/zenodo.24798526).
- Lean development: [github.com/Krabs-dev/ftz123-gamma-lean](https://github.com/Krabs-dev/ftz123-gamma-lean), archived as [DOI 10.5281/zenodo.24798586](https://doi.org/10.5281/zenodo.24798586).
- Tracking issue: [#367](https://github.com/1337isnot1337/solved-conjectures/issues/367).

## Lean verification

The formal statement `FtzGamma.Conjecture` in [Statement.lean](../../lean/Conjectures/FuTangHanZengGamma/Statement.lean) defines pattern containment of 123 and the excedance number for permutations of `Fin n`. It defines $`G_n\in\mathbb Z[X]`$ as the sum of $`X^{\mathop{\mathrm{exc}}\pi}`$ over the derangements avoiding 123. It asserts that for every $`n`$ there are natural numbers $`\gamma_j`$ with

```math
G_n=\sum_{j=0}^{\lfloor n/2\rfloor}\gamma_j\,X^j(1+X)^{n-2j}\quad\text{and}\quad\gamma_{n/2}>0\ \text{ for even }n\ge2.
```

By the evaluation at $`X=-1`$ above, this is equivalent to Conjecture 5.11. The theorem `FtzGamma.main : FtzGamma.Conjecture` proves it. The bound $`\gamma_{2m,m}\ge C_m^2`$ is not part of the formal statement. The development computes the contribution $`C_m^2X^m`$ of the decreasing permutation and keeps only its positivity. The formal proof follows the paper with three documented changes of route, listed in [Section 7 of the proof](PROOF.md#formalisation).

The repository copy differs from the archived development only in module paths and in linter-only edits required by the strict `-DwarningAsError=true` gate. Deprecated `if_pos` and `if_neg` became `ite_eq_left` and `ite_eq_right`, and unused simp arguments, a redundant `<;> omega` and an unused binder name were removed. The statement file is unchanged apart from its module path.

From the repository root, with the pinned Mathlib installed, run:

```sh
python3 scripts/verify_lean_target.py \
  --root Conjectures.FuTangHanZengGamma \
  --require FtzGamma.Conjecture \
  --require FtzGamma.main \
  --require FtzGamma.group_gammaNonneg \
  --require FtzGamma.Cone.gammaNonneg \
  --out /tmp/fu-tang-han-zeng-gamma-check
```

The [receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/fu-tang-han-zeng-gamma/verification/receipt.json) records a local run on 3 December 2026 under `leanprover/lean4:v4.35.0` and the pinned Mathlib. All ten modules (nine proof modules and the root) compiled with `-j1 -DwarningAsError=true`. The all-owned audit covered 813 declarations, 713 theorems and 7 private declarations, with the four required endpoints present. Only `propext`, `Classical.choice` and `Quot.sound` occur. The stock `leanchecker` replay of the entire local import closure passed. The receipt does not certify the repository-wide `scripts/verify_lean.sh` gate, which was not run.

## Credit

The paper's declaration of generative AI use states that the proof was found by autonomous research agents based on OpenAI Codex (GPT-6.2). Claude Opus 5.5 was used for critical review, computer verification, the Lean formalization and drafting. Claude Fable 5.2 was used for review and correction and for an independent recomputation of the numerical data. No AI tool is listed as an author. If you use this result, please cite [the paper](https://doi.org/10.5281/zenodo.24798526) and credit [@Krabs-dev](https://github.com/Krabs-dev).

## Prove2Me submissions

- [Nonnegative gamma coefficients and the even central coefficient](../../integrations/prove2me/missions/fu-tang-han-zeng-gamma/goal.lean) · [Lean port](../../integrations/mission-proofs/live/fu-tang-han-zeng-gamma.lean) · [@vincentmele](https://prove2.me/theorems/feab09db-2401-5f09-bcc9-aef9d86a3130?view=graph) · 2026-12-20. Port of [Yassine Smara’s proof and formalization](https://github.com/Krabs-dev/ftz123-gamma-lean/tree/33b1d65cf5176c705d2e3869170bbc657131e54a) (@Krabs-dev).

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
