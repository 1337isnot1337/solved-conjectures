# Sources, priority and port record

## The open question

Urban Larsson, Indrajit Saha and Makoto Yokoo, *Subtraction games in more than one dimension*, Theoretical Computer Science 1016 (2024), 114775 ([doi:10.1016/j.tcs.2024.114775](https://doi.org/10.1016/j.tcs.2024.114775); [arXiv:2307.12458](https://arxiv.org/abs/2307.12458)). Directly after Definition 48 in arXiv v3 and v4:

> “Definition 48 (arithmetic additive). Let a ⩾ 1. Then S = {(a, 2a), (3a, 4a), (4a, 6a)} is an arithmetic additive ruleset.
> We leave it as an open problem to verify that the coloring scheme updates in Figure 17 correspond to the middle segment’s P-positions of arithmetic additive S = {(1, 2), (3, 4), (4, 6)}.”

The same sentence follows Definition 42 in v1 and Definition 49 in v2. The caption of Figure 17 states the update rules quoted in [PROOF.md](PROOF.md). The paper’s broader three-move segmentation conjecture (Conjecture 49) is not addressed here.

## Statement match

The question asks whether the colouring of Figure 17 gives the P-positions of the middle segment for $a=1$. `LSYFigure17.figure_17 a ha x y` states that `losing a ha x y` holds exactly when `generated (x/a) (y/(2*a))` holds. Here `losing` is the recursive definition of a P-position (no move leads to a P-position), and `generated` is the union of the three families of [PROOF.md](PROOF.md). The last section of the proof page explains how the middle family corresponds to the figure’s middle-segment rules and why the other two families stay out of the middle segment. The repository checker also runs the caption’s rules literally and compares the result with brute-force P-positions on a $240\times 480$ box.

## Priority

[NHLOCAL](https://github.com/NHLOCAL) posted the classification and the Grundy formula in §7 of [issue 997](https://github.com/1337isnot1337/solved-conjectures/issues/997) at 07:11 UTC on 27 November 2026. The post records OpenAI ChatGPT (GPT-6.2) as assisting discovery and formalization. The attached archive (SHA-256 `a3ffa10b3cacf6520a312562458ee377c8693624ddd74526a504914a2f6a9801`) contains the Lean sources.

Jiaheng Jin’s [arXiv:2612.10523](https://arxiv.org/abs/2612.10523) (v1, 7 December 2026), “Presburger definability of losing positions in a family of two-dimensional subtraction games,” settles the same question by a different method. It covers the family with moves $(1,2)$, $(n+1,2n)$ and $(n+2,2n+2)$, which is Figure 17 at $n=2$. Its footnote 1 cites NHLOCAL’s 27 November post as reporting the Grundy formula and the five-rule identification.

The bounded search on 13 December 2026 found no earlier resolution. It covered:

- every arXiv version of 2307.12458;
- the papers that Semantic Scholar lists as citing it. Besides Jin’s paper these are arXiv 2602.14325, 2605.23213, 2611.27343 and 2611.31336, none of which mentions Figure 17, and arXiv 2606.01175, on the complexity of evaluating recurrences;
- hexagonmath searches for the paper, its first author and subtraction games, the Omega Institute problem list, mathdb and Zenodo, which are venues from [`docs/prior-art-venues.md`](../../docs/prior-art-venues.md).

## Lean port

The contributor’s Lean 4.19.0 sources are `Figure17.lean` (SHA-256 `77edf6568fd64fea7fa07cc15f664471d478367dc7f40ac95935a98f14a353a9`) and `Figure17Grundy.lean` (SHA-256 `448b941b50f32c98ab68b9ca4951c6c7f159e6823f26a0770fb75c5ab2feb3f9`). Before building, both were checked for compile-time code; they contain none besides their final `#print axioms` lines.

[`lean/Conjectures/LSYFigure17.lean`](../../lean/Conjectures/LSYFigure17.lean) joins them for the repository toolchain (Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`). The port makes these changes:

- It drops the `#print axioms` lines, adds a module docstring, and renames the namespaces `Figure17` and `Figure17Grundy` to `LSYFigure17` and `LSYFigure17Grundy`.
- In `local_rule`, `first | omega | skip` becomes `try omega`, because the newer unused-tactic linter rejects the `skip`.
- In `accessible`, `Nat.sub_mul_div` no longer takes a divisibility hypothesis, and `simp` now pushes the casts before using it. The one-line `simp` call becomes an explicit `rw` with the same lemmas, followed by `exact`.
- In `original_grundy`, the deprecated `if_pos` and `if_neg` become `ite_eq_left` and `ite_eq_right`, which have the same statements.

The definitions and theorem statements are unchanged. Compiled with `lake env lean -M4500 -DwarningAsError=true`:

```text
'LSYFigure17.figure_17' depends on axioms: [propext, Classical.choice, Quot.sound]
'LSYFigure17.classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'LSYFigure17.colored_iff_generated' depends on axioms: [propext, Classical.choice, Quot.sound]
'LSYFigure17Grundy.complete_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'LSYFigure17Grundy.mex_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
'LSYFigure17Grundy.mex3_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Review

A repository agent (Claude) reviewed the publication on 13 December 2026; there has been no independent human review. Promotion uses the owner’s temporary review exception in `AGENTS.md`. The review checked the Lean statements against the question, as above, and read the proof. It also ran [`check_figure_17.py`](check_figure_17.py), which printed the output below. Two deliberate mutations, one changing a table entry and one starting the middle colouring from green, both make it fail.

```text
a = 1: Grundy formula matches brute force on 240 x 480
a = 1: the Figure 17 colouring gives exactly the 31592 losing positions
a = 2: Grundy formula matches brute force on 240 x 480
a = 3: Grundy formula matches brute force on 240 x 480
```
