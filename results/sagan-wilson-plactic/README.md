# Sagan–Wilson’s plactic centralizer conjecture

**Related work.** [Zijian Zeng, Theorem 1.1](https://github.com/ArtificialZeng/AI-Has-Taste/blob/2537a78914f784a42b3f6ff3677d93ba0f31e97e/pdfs/BigMac1/BM1-AF03-P12_Stability_of_3_Packed_Words_in_the_Plactic_Monoid.pdf) gives an earlier cutoff of three for words using exactly the letters $`1,2,3`$. The November argument here gives eventual stabilization for every finite word. [Schubr’s 9 December paper](https://research.luminaryoddities.org/LO-2026-0488/v/1) gives the sharp general cutoff $`\max(1,r-1)`$ for a word with $`r`$ distinct letters.

**Proved.** Proves eventual stability of all plactic centralizers of powers, with an alphabet-only cutoff independent of word length. The stable centralizer is the union of the centralizers over all positive powers.

- [Complete proof](PROOF.md)
- [Independent audit and earlier work](AUDIT.md)
- [Discovery issue #476](https://github.com/1337isnot1337/solved-conjectures/issues/476)

- [Reproducible finite diagnostics](check.py)

**Lean status:** full. [`SaganWilsonPlacticStability.lean`](../../lean/Conjectures/SaganWilsonPlacticStability.lean) proves both clauses of the conjecture with the cutoff of the written proof, with only the standard axioms and no assumed theorem. It also proves the facts about the tropical representation that the written proof cites. See the [formalization scope](FORMALIZATION.md).

## Prove2Me submissions

- [Every centralizer is fixed beyond the explicit cutoff](../../integrations/prove2me/missions/sagan-wilson-plactic/goal.lean) · [@vincentmele](https://prove2.me/submissions/1c16f9dc-1f82-44dc-bd0b-5ce501875d39) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/sagan-wilson-plactic.lean)

  For any word u on the positive integers with largest letter m, all powers with exponent at least m(m + 1)/2 + 2 have the same plactic centralizer, equal to the union of the centralizers of all positive powers. OpenAI Codex and Cinna Davis proved Sagan and Wilson’s Conjecture 7.2. @FarzanAhmedHossain formalized it with Claude Opus 5.6. @vincentmele adapted that proof to the mission’s Knuth relations. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/d8eac93dce5bdf282becbad0f039f28eccc2e4ee/lean/Conjectures/SaganWilsonPlacticStability.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
