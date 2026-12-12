# Alexandersson’s border-strip conjecture

**Schur positivity in all degrees, with a sharp lower bound.** For any partitions $\lambda,\nu$ of $n\ge3$,

```math
[s_\nu]\sum_{\mu\vdash n}|\mathrm{BST}(\lambda,\mu)|p_\mu
\ge \tfrac13 f^\lambda f^\nu,
```

where $f^\lambda$ counts standard Young tableaux. Equality occurs at $(2,2)$ and $(2,1,1)$. The coefficients are also nonnegative in smaller degrees.

[Alexandersson’s question](https://mathoverflow.net/questions/353150/schur-positive-expression-involving-border-strip-tableaux) uses the unsigned number of border-strip tableaux, with largest parts first and one term per partition. Normally the height signs in the Murnaghan–Nakayama rule cause cancellations. This result shows that even after removing those signs from the input counts, the resulting power-sum combination is the Frobenius characteristic of a representation. For $n\ge3$ it contains at least $\lfloor f^\lambda/3\rfloor$ copies of the regular representation.

## How to read the proof

1. [The theorem and induction](ALL-DEGREES.md) separate the weights ending in a singleton. They give a convex average of coefficients one degree lower, after normalization.
2. [Derangement estimates](DERANGEMENTS.md) bound the possible loss from the other weights. Removing one bead from the ribbon history allows both diagrams to be controlled by a single subset count.
3. [Small defects](SMALL-DEFECTS.md) handles diagrams close to a row or column directly. A signed partition generating function captures the cancellation on even cycles. The [scalar estimates](SMALL-BOUNDS.md) give explicit bounds through the transition to the infinite range.
4. [Reproduce the exact computations](VERIFICATION.md) and read the [source and proof audit](AUDIT.md).

The [previous asymptotic argument](https://github.com/1337isnot1337/solved-conjectures/tree/60b371a4e1e9bff113cf0069a2afb682a510718f/research/alexandersson-border-strip) proved positivity for sufficiently large degrees without an effective threshold. The proof here uses the same distinguished bead and marked-cycle expansion and gives a separate induction with explicit thresholds.

**Verification.** Computer-assisted written proof with author checks. No Lean verification, independent mathematical review or external refereeing.
