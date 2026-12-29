# Bressoud–Goulden’s unimodality conjecture

**Contribution and proof:** [@Krabs-dev](https://github.com/Krabs-dev) (Yassine Smara, [ORCID 0009-0004-2148-2202](https://orcid.org/0009-0004-2148-2202)), 3 December 2026. **Verification:** complete written disproof and complete Lean 4 formalization of the negation of the conjecture, checked here by strict compilation, the all-owned axiom audit and stock-kernel replay. Not externally refereed.

Let $`T`$ be a tournament on $`\{1,\dots,n\}`$, let $`a=(a_1,\dots,a_n)`$ be nonnegative integers, and let $`\mathcal M(a)`$ be the set of words with $`a_i`$ letters $`i`$. For a word $`W`$ and $`i\lt j`$, let $`W_{ij}=V_1V_2\cdots`$ be its subword formed by the letters $`i`$ and $`j`$. The tournamented major index and inversion number are

```math
\mathrm{MAJ}_T(W)=\sum_{i\lt j}\sum_{k}k\,\chi\bigl((V_{k+1},V_k)\in T\bigr),\qquad
\mathrm{INV}_T(W)=\sum_{i\lt j}\sum_{k\lt l}\chi\bigl((V_l,V_k)\in T\bigr),
```

where $`\chi`$ is the indicator function.

**Conjecture** ([Bressoud–Goulden, 1985, §3, p. 216](https://doi.org/10.1090/S0002-9947-1985-0797055-8))**.** For every tournament $`T`$ and all $`a`$, the generating polynomials $`\sum_{W\in\mathcal M(a)}q^{\mathrm{INV}_T(W)}`$ and $`\sum_{W\in\mathcal M(a)}q^{\mathrm{MAJ}_T(W)}`$ are unimodal.

Source: D. M. Bressoud and I. P. Goulden, *Constant term identities extending the $`q`$-Dyson theorem*, Trans. Amer. Math. Soc. 291 (1985), 203–228, [DOI 10.1090/S0002-9947-1985-0797055-8](https://doi.org/10.1090/S0002-9947-1985-0797055-8), §3: “we conjecture that, for any tournament, the generating functions are unimodal.” Bressoud asked the same question as Problem 9 of *Problems on the $`Z`$-statistic*, Discrete Math. 73 (1988/89), 37–48, [DOI 10.1016/0012-365X(88)90131-8](https://doi.org/10.1016/0012-365X(88)90131-8). For transitive tournaments both polynomials are $`q`$-multinomial coefficients, which are unimodal.

**Theorem.** Let $`n=5`$ and let $`T`$ have the arcs $`4\to1`$, $`4\to3`$, $`4\to2`$, $`1\to3`$, $`1\to2`$, $`3\to2`$, $`1\to5`$, $`2\to5`$, $`5\to3`$, $`5\to4`$. For $`a=(1,1,1,1,4)`$ there are $`1680`$ words and

```math
\sum_{W\in\mathcal M(a)}q^{\mathrm{INV}_T(W)}=\sum_{k=3}^{19}c_kq^k,\qquad (c_3,\dots,c_{19})=(1,4,12,33,77,149,214,234,232,234,214,149,77,33,12,4,1).
```

Since $`c_{10}=234>c_{11}=232\lt c_{12}=234`$, this polynomial is not unimodal, and the conjecture is false. More generally, for $`a=(1,1,1,1,m)`$ and every $`m\ge2`$ the coefficients satisfy $`c^{(m)}_k=c^{(m)}_{4m+6-k}`$ and $`c^{(m)}_{2m+2}-c^{(m)}_{2m+3}=(m^2-m-8)/2`$, so the polynomial is not unimodal for every $`m\ge4`$ (Proposition 4 of the proof).

The proof writes a word as a permutation of the letters $`1,2,3,4`$ with the four letters $`5`$ inserted into its five gaps. Then $`\mathrm{INV}_T`$ is an affine function of the insertion counts whose slopes depend only on the inner/outer pattern of the permutation. This splits the generating polynomial into six explicit pieces, so $`c_{10}`$, $`c_{11}`$ and $`c_{12}`$ can be summed by hand. Reversing a word gives $`\mathrm{INV}_T(W)+\mathrm{INV}_T(\overline W)=\sum_{i\lt j}a_ia_j`$, which is the symmetry $`c_k=c_{22-k}`$.

## Scope and prior work

The [major-index supplement](../../docs/research-results/bressoud-goulden-major-index/README.md) gives a test on multiplicities sufficient for every orientation and a theorem for singleton tournaments that become transitive on deleting one vertex. These later partial results have no Lean verification. The proof and verification of the inversion counterexample below are unchanged.

- The conjecture asserts unimodality for both statistics and for every tournament and every $`a`$. The inversion part fails, so the conjecture as stated is false. The same tournament and multiplicities give a unimodal major-index polynomial, so **whether the polynomial of $`\mathrm{MAJ}_T`$ alone is always unimodal remains open**. A computer search over all tournaments and $`a`$ in the ranges of Remark 7 of the proof found no failure for $`\mathrm{MAJ}_T`$, and, among the inversion polynomials, no other counterexample than this family.
- Bressoud and Goulden also assert, just before the conjecture, that both polynomials are reciprocal. This holds for $`\mathrm{INV}_T`$ by reversal. The repository's [research note on the research branch](https://github.com/1337isnot1337/solved-conjectures/tree/54e5c55eb18f6d13dbf8c5d60b2d18122140770f/research/bressoud-goulden) (tracked in issue [#350](https://github.com/1337isnot1337/solved-conjectures/issues/350)) shows that reciprocity of $`\mathrm{MAJ}_T`$ fails, for the four-letter tournament with arcs $`1\to4`$, $`2\to1`$, $`3\to1`$, $`3\to2`$, $`4\to2`$, $`4\to3`$ and $`a=(1,1,1,m)`$ with $`m\ge2`$, and leaves the unimodality conjecture open. The paper credits it in Remark 6. That note is a correction to a premise and not a disproof of the conjecture, and the counterexample here is independent of it.
- The search for the 3 December inversion counterexample found no earlier resolution of that question. [Caleshu’s later partial results](https://github.com/Caleshu/math-conjectures/tree/7d95536429e0e29e87ec58fd59e20ac93d88e4ec/ResearchNotes/BressoudGoulden) concern the separate major-index question. The search covered the citations of the 1985 paper and of Bressoud's problem list, arXiv, zbMATH Open and this repository. MathSciNet was not accessible, so its citation list for the 1985 paper was not consulted.

## Files and links

| File | Contents |
| --- | --- |
| [Proof](PROOF.md) | Complete Markdown transcription of the paper, including the six-pattern table, the infinite family (Proposition 4), the remarks and the declaration of AI use. |
| [Lean root module](../../lean/Conjectures/BressoudGoulden.lean) | Four-module development; the statement is in [Statement.lean](../../lean/Conjectures/BressoudGoulden/Statement.lean). |
| [Verification receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/bressoud-goulden-unimodality/verification/receipt.json) · [Audit source](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/bressoud-goulden-unimodality/verification/TargetAudit.lean) | Scoped Lean gate in this repository. |

- Paper: Y. Smara, *A counterexample to the Bressoud–Goulden unimodality conjecture*, December 3, 2026, [DOI 10.5281/zenodo.24799614](https://doi.org/10.5281/zenodo.24799614).
- Lean development: [github.com/Krabs-dev/bressoud-goulden-lean](https://github.com/Krabs-dev/bressoud-goulden-lean), archived as [DOI 10.5281/zenodo.24799713](https://doi.org/10.5281/zenodo.24799713).
- Tracking issue: [#350](https://github.com/1337isnot1337/solved-conjectures/issues/350).

## Lean verification

The formal statement `BressoudGoulden.Conjecture` in [Statement.lean](../../lean/Conjectures/BressoudGoulden/Statement.lean) defines tournaments on `Fin n`, the word set $`\mathcal M(a)`$ as the distinct permutations of the sorted word, $`\mathrm{INV}_T`$ and $`\mathrm{MAJ}_T`$ as sums over the two-letter subwords, the generating polynomials in $`\mathbb N[X]`$ and unimodality. It asserts that for every $`n`$, every tournament and every $`a`$ both polynomials are unimodal. The theorem `BressoudGoulden.main : ¬ BressoudGoulden.Conjecture` refutes it. The cardinality $`1680`$ and the coefficients $`234`$, $`232`$, $`234`$ are evaluated by the Lean kernel (`decide +kernel`) on an explicit enumeration that is proved to be duplicate-free and to equal $`\mathcal M(a)`$. The theorems `BressoudGoulden.family_coeff_symm`, `BressoudGoulden.family_coeff_diff` and `BressoudGoulden.family_not_unimodal` prove Proposition 4 symbolically in $`m`$. The remarks of the paper, including the computer search, are not formalized.

This version narrows the imports of Smara’s archived development and uses his general inversion identity for both the counterexample and the family. The [general counting lemma](../../lean/Conjectures/BressoudGoulden/Lemmas.lean), `BressoudGoulden.inv_eq_invPair`, proves for every tournament and every word that the sum over two-letter subwords equals the direct count of inverted pairs. The [coefficient checks](../../lean/Conjectures/BressoudGoulden/Counterexample.lean) use this identity before evaluating the three counts in the kernel.

From the repository root, with the pinned Mathlib installed, run:

```sh
python3 scripts/verify_lean_target.py \
  --root Conjectures.BressoudGoulden \
  --require BressoudGoulden.Conjecture \
  --require BressoudGoulden.main \
  --require BressoudGoulden.family_not_unimodal \
  --require BressoudGoulden.family_coeff_diff \
  --require BressoudGoulden.family_coeff_symm \
  --out /tmp/bressoud-goulden-unimodality-check
```

The 14 December 2026 UTC verification run for [#1309](https://github.com/1337isnot1337/solved-conjectures/pull/1309) under `leanprover/lean4:v4.35.0` and the pinned Mathlib compiled all five modules under `-j1 -DwarningAsError=true`, audited 407 declarations (including 347 theorems, 8 private declarations and all five required endpoints) with only `propext`, `Classical.choice` and `Quot.sound`, and replayed the entire local import closure with stock `leanchecker` (superseding the archived 9 December [receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/bressoud-goulden-unimodality/verification/receipt.json), which audited 401 declarations before the general lemma split).

Both the coefficient and family modules passed the strict `-M4500` checks below. [Smara reported](https://github.com/1337isnot1337/solved-conjectures/pull/1309) a peak resident memory of 2.90 GB for the coefficient module after narrowing its imports.

```sh
cd lean
lake env lean -j1 -M4500 -DwarningAsError=true Conjectures/BressoudGoulden/Counterexample.lean
lake env lean -j1 -M4500 -DwarningAsError=true Conjectures/BressoudGoulden/Family.lean
```

## Credit

The paper's declaration of generative AI use states that the counterexample was found by autonomous research agents based on OpenAI Codex (GPT-6.2), which also produced the decomposition of the proof. Claude Opus 5.5 was used for an independent computer verification, for the Lean formalization and to assist with the drafting. Claude Fable 5.2 was used for a critical review and correction of the text and the formalization, for an independent recomputation of the numerical claims, including the search of Remark 7, and for Proposition 4. No AI tool is listed as an author. If you use this result, please cite [the paper](https://doi.org/10.5281/zenodo.24799614) and credit [@Krabs-dev](https://github.com/Krabs-dev).

## Prove2Me submissions

- [Failure of joint unimodality](../../integrations/prove2me/missions/bressoud-goulden-unimodality/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_7c/hex_76/Sol_Prove2MeBressoudGoulden_not_conjecture.lean) · [@tbxy09](https://prove2.me/submissions/ef2efeed-040f-4ed8-b9d2-a76396792856) · 2026-12-09. Yassine Smara (@Krabs-dev) supplied the counterexample and Lean development, crediting OpenAI Codex (GPT-6.2) for discovery and proof decomposition, Claude Opus 5.5 for verification and formalization, and Claude Fable 5.2 for review and corrections. @tbxy09 adapted the supporting Lean proofs and combined them into the final disproof. [Source](https://github.com/1337isnot1337/solved-conjectures/tree/3dea54fb7c73a22ef50892cfe9905f10eac717c4/lean/Conjectures/BressoudGoulden)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
