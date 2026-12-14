# Least conformal cycle ear supplements: scope and verification

These written partial results concern the [Erdős–Gyárfás conjecture](https://www.erdosproblems.com/64), tracked in [issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296). They are separate from the Lean-verified abelian-cover result. They do **not** resolve the general conjecture. Direct self-audit; neither independent mathematical review, Lean formalization nor a priority claim is asserted.

- [Least conformal rim and ear-run intervals](LEAST-CONFORMAL-CYCLE-EARS.md): both alternating sub-ear closures are conformal, shortest four-divisible rims are induced, and the run construction produces literal physical cycles.
- [Sharp short-ear scaffold](SHARP-SHORT-EAR-SCAFFOLD.md), [five-ear budget](ADJACENT-FIVE-EAR-BUDGET.md), and [seam bridges](FIVE-EAR-SEAM-BRIDGES.md): exact gain intervals, a triangle-free conflict graph bound, and circular-hole subcubic examples.
- [Seven-ear exclusion](SEVEN-EAR-MIDDLE-BLOCK.md): all free-to-free seven-ears are ruled out under the simultaneous sharp hypotheses; a finite boundary certificate handles the small modular wraps.
- [Disjoint nine-ear geometry](NINE-EAR-FREE-PORT-SCAFFOLD.md) and [shared nine-ear exclusion](NINE-EAR-SHARED-BLOCK-EXCLUSION.md): exact disjoint exceptions and exclusion of shared short blocks at sharp saturation.
- [Disjoint eleven-ear geometry](ELEVEN-EAR-FREE-PORT-SCAFFOLD.md) and [shared eleven-ear classification](ELEVEN-EAR-SHARED-BLOCK-CLASSIFICATION.md): the exact single-ear scaffold exceptions, the shared overlap classification, and the improved exterior-routing lower bound. None of the dyadic-free scaffolds is cubic. Where the short rim remains least conformal on an example, this still need not persist under a cubic completion.

The [vacant-port note](EXCEPTIONAL-EAR-VACANT-PORTS.md), [five-exit routing](EXCEPTIONAL-EAR-EXIT-ROUTING.md), and [pair-gluing obstruction](EXCEPTIONAL-EAR-PAIR-GLUING.md) restrict cubic completions of the exceptional scaffold. They bound its five-route budget below by 41 and explain why cubicity outside the local patch is still essential; none excludes the exceptional scaffold itself.

## Proof order and replay

Read the least-cycle result before the scaffold and later ears; the sharper statements assume both the count and length-interval equalities, not just shortest conformality. In particular, the strengthened exterior bound from the shared eleven-ear result assumes that the next dyadic length is at least eight greater than the rim length. The code checks expanded physical cycles rather than identifying abstract return lengths with actual cycles. The finite modular boundary checks are stated as such in the proofs.

Run from the repository root:

```sh
cd results/erdos-gyarfas-abelian-covers
python3 verify_conformal_cycle_ears.py
python3 verify_adjacent_five_ear_budget.py
python3 verify_five_ear_seam_bridges.py
python3 verify_seven_ear_middle_block.py
python3 verify_nine_ear_scaffold.py
python3 verify_shared_nine_ears.py
python3 verify_disjoint_eleven_ears.py
python3 verify_shared_eleven_ears.py
python3 verify_exceptional_ear_exit_routing.py
python3 verify_exceptional_ear_pair_gluings.py
```

## Provenance and prior work

The original source is [Erdős, Discrete Mathematics 165–166 (1997)](https://doi.org/10.1016/S0012-365X(96)00173-2). The [Ducoffe–Dumitru](https://arxiv.org/abs/2609.28594), [Tranquilli](https://arxiv.org/abs/2608.02675), and [MathLab/Fang](https://hexagonmath.org/pdf/2612.01080v1) results restrict different situations and do not prove the unrestricted statement. The relevant comparisons, classical theorem citations, overlap conditions, limitations and replay counts are recorded in the individual notes. The prior-resolution check is bounded. Research history and proof attribution remain in the source commits and #296.
