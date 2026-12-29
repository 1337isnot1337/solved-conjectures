# Erdős 176 at every fixed positive proportion

[Fixed-length proof](PAIRED-SCALES.md) · [One coloring for all lengths](ONE-COLORING.md) · [Sources and audit](AUDIT.md) · [Integer checks](check_scales.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1498)

**Related work.** [Adam Henriksson’s draft](https://zenodo.org/records/24969575/files/Erdos-176-progression-discrepancy.pdf#page=1) treats discrepancy two and a square-root threshold. [Alejandro Perez-Valseca’s Lean proof](https://github.com/alejandroperezvalseca/erdos-176/blob/70947c2e96b4250b9ef0294216f5df530a1fe716/formal/Erdos176/Goss/Universal.lean#L9-L20) proves [Matthew J. Goss, Jr.’s conjecture](https://doi.org/10.5281/zenodo.21430486) for discrepancy two. Every signing of the first $`k^2`$ integers forces absolute discrepancy at least two on some progression of length $`k\ge2`$. This is [sharp at Mersenne lengths](https://github.com/alejandroperezvalseca/erdos-176/blob/70947c2e96b4250b9ef0294216f5df530a1fe716/formal/Erdos176/Goss/Mersenne.lean#L29-L31). The [12 December lower construction](https://github.com/thpvz1437/erdos-176-quadratic-discrepancy/blob/652b20ca18ee09cc144ce4b7bac7f4c4fef1b97f/README.md#L19-L28), in a release coordinated by Hua Tu, gives the matching obstruction at those lengths. See [the earlier bounds at smaller thresholds](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-176-proportional/AUDIT.md#bounds-for-smaller-discrepancies). The result here prescribes a fixed positive fraction of the progression length.

**Lean status:** full. For every positive discrepancy proportion, one signing of all integers works for every sufficiently large length, all starting points and all positive steps up to the stated exponential bound. At each fixed interior proportion the forcing length eventually exceeds every fixed exponential. [Lean source](../../lean/Conjectures/Erdos176Simultaneous.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#erdos176simultaneous)

**Negative answer.** Fix $`0<\varepsilon<1`$. For all sufficiently large $`k`$ one can two-color an interval of length

```math
 \left\lfloor\exp\left(c_\varepsilon\frac{k^{3/2}}{\sqrt{\log k}}\right)\right\rfloor
```

so that **every** $`k`$-term arithmetic progression of positive step has strictly less than $`\varepsilon k`$ absolute discrepancy. In fact one signing of all the integers works for every sufficiently large length and every positive step up to the displayed bound, with a suitable $`c_\varepsilon>0`$.

In the notation of [Erdős 176](https://www.erdosproblems.com/176), $`N(k,\varepsilon k)`$ is the least interval length forcing an absolute sum of at least $`\varepsilon k`$. Its $`k`$-th root tends to infinity for every fixed $`\varepsilon`$ in the given range. For example, take $`\varepsilon=1/2`$. Each progression has more than $`k/4`$ terms of **each** color even on intervals growing faster than any fixed exponential.

## How the proof works

Record coarse digits and fractional parts of scaled squared lengths. Two indices control each squared length. Their sum selects the precision needed to detect three repeated labels. One index alone controls the correction from reducing the coordinates modulo one. Sharing those corrections lets us count the label sequences on a progression cheaply enough to assign independent signs to the labels.

## Scope and verification

This answers the fixed-interior question posed by Erdős and Graham. The related two-color van der Waerden lower bound is a consequence. This result does not determine the optimal growth or address forcing at discrepancy two or at the square-root scale.

Written proof by OpenAI Codex for Cinna Davis's collection, 12 December 2026. No independent mathematical review. Run `python3 -I -B -O check_scales.py` in this directory for the supporting exact-arithmetic checks.
