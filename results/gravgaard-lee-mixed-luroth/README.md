# Gravgaard–Lee’s mixed Lüroth sumset conjecture

**Proved.** Proves that the mixed bounded-digit Lüroth sum represents every residue modulo one, with an explicit ordinary interval in the sum. A seven-state graph-directed certificate needs only fifteen rational interval containments.

**Subsequent work.** [Ying Wai Lee](https://arxiv.org/pdf/2612.35048v1#page=2) credits Davis with the solution and [Theorem 1 of the 21 December preprint](https://arxiv.org/pdf/2612.35048v1#page=3) determines the largest interval in this sumset containing $`2`$. Its left endpoint is $`7405/10344`$, below the $`2879/3520`$ used here.

This is [Gravgaard and Lee’s Conjecture 2.2](https://arxiv.org/html/2506.12513v2#S2.SS1) on Lüroth digits. [Ma and Zhang](https://zenodo.org/records/25510053/files/note-v2.pdf#page=1) discuss Conjecture 2.8 on continued fractions, where the mixed sum covers just the irrational residues. The digit systems differ. [Conjecture 2.6](../gravgaard-lee-upper-lower-luroth/) is a separate Lüroth result in this collection.

- [Complete proof](PROOF.md)
- [Lean proof of the interval and every real residue](../../lean/Conjectures/GravgaardLeeMixedLuroth.lean)
- [Exact rational checker](check.py)
- [Independent audit and earlier work](AUDIT.md)
- [Discovery issue #455](https://github.com/1337isnot1337/solved-conjectures/issues/455)

## Prove2Me submissions

- [Closed interval for the mixed bounded-digit sum](../../integrations/prove2me/missions/gravgaard-lee-mixed-luroth/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_0b/hex_16/Sol_Prove2MeMixedLurothInterval_mixed_interval.lean) · [@entmoot](https://prove2.me/submissions/809699bd-c7cd-473f-baf6-b853fda588ca) · 2026-12-12

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
