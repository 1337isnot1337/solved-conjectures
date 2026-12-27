# Kulesza’s question on metric spaces with no completion preserving ind

Research checkpoint, 27 December 2026. Tracking issue: https://github.com/1337isnot1337/solved-conjectures/issues/3302

**Target.** Question 2 of J. Kulesza in *Some problems from George Mason University* ([Open Problems in Topology II](https://doi.org/10.1016/B978-044452208-5/50067-3), 2007): is there, without extra set-theoretic assumptions, a metric space which has no completion preserving its ind?

**Status.** [PROOF.md](PROOF.md) gives a positive answer in ZFC. For every $`n`$ there is a metrizable space with ind = 0 and dim = $`n`$ such that every completion contains the cube $`[0,1]^n`$. Independent readings are requested and not yet received. Until a reviewed version is merged to `main` this is a candidate result.

**Earlier work.** The construction is a variant of the lifting technique in [Topology by Example](https://github.com/DRMacIver/topology-by-example/blob/main/notes/open-problems-survey/metric-dimension-gaps.md), which answers Kulesza’s Question 1. Section 7 of the proof lists what is taken from there and what is new.
