# Gyárfás–Lehel tree packing conjecture: nested labels

**Partial result on [Erdős 743](https://www.erdosproblems.com/743).** Can a complete graph on $`n`$ vertices be decomposed into any prescribed trees of orders $`2,\ldots,n`$?

**Lean status:** partial. [Lean checks the packing criterion for supplied nested labels and the condition on the largest word](FORMALIZATION.md). No independent review or priority claim.

**Finite checks.** [Paweł Kwaczyński’s September archive](https://zenodo.org/records/22658988) reports exhaustive verification through $`n=12`$. [Ahmet Koç’s 28 December archive](https://zenodo.org/records/25725914) supplies placements and a checker through $`n=15`$. The structural results below concern families of unbounded order. We have not replayed those enumerations.

Parity constraints exactly recognize translated nested labelings, and give a packing for a largest broom with all smaller trees paths. A packable infinite family rules out the method even when either caterpillar spine direction is allowed. The unrestricted conjecture remains open.

[Proof and audit](PROOF.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/2327)

[Double brooms, spiders, and rooted switches](LARGEST-DOUBLE-BROOMS-AND-SPIDERS.md). Zigzag path switches pack any largest double broom or spider with all smaller paths, and handle further branching families.
