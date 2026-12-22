# Sagan–Wilson’s plactic centralizer conjecture

**Proved.** Proves eventual stability of all plactic centralizers of powers, with an alphabet-only cutoff independent of word length. The stable centralizer is the union of the centralizers over all positive powers.

- [Complete proof](PROOF.md)
- [Independent audit and earlier work](AUDIT.md)
- [Discovery issue #476](https://github.com/1337isnot1337/solved-conjectures/issues/476)

- [Reproducible finite diagnostics](check.py)

**Lean status:** full. [`SaganWilsonPlacticStability.lean`](../../lean/Conjectures/SaganWilsonPlacticStability.lean) proves both clauses of the conjecture with the cutoff of the written proof, with only the standard axioms and no assumed theorem. It also proves the facts about the tropical representation that the written proof cites. See the [formalization scope](FORMALIZATION.md).
