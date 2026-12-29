# Erdős–Sós on gaps between triangle Ramsey numbers

**Lean status:** full. The four-vertex construction proves R(3, k + 1) − R(3, k) ≥ 4 for every k ≥ 4. This is the published lower bound. Whether the gaps tend to infinity lies beyond this theorem. [Lean source](../../lean/Conjectures/RamseyGapFour.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#ramseygapfour)

**Partial theorem.** For every integer $`k\ge4`$,

```math
R(3,k+1)-R(3,k)\ge4.
```

The constant is best possible over this whole range because the gap from $`k=5`$ to $`k=6`$ is four. [Erdős and Sós](https://users.renyi.hu/~p_erdos/1981-32.pdf#page=3) asked whether the gaps tend to infinity. That limit remains open here.

**Same bound by a different construction.** [Zifan Yang, Theorem 1](https://zenodo.org/records/25314089/files/Ramsey-Composition-v1.1.pdf#page=1) gives $`R(3,s+t-1)\ge R(3,s)+R(3,t)+s-1`$ for $`2\le s\le t`$ and $`t\ge4`$ by duplicating the endpoints of an edge. Setting $`s=2`$ gives exactly the bound above. Both accounts bear the date 12 December 2026. Yang’s linked version records a correction on 17 December. We make no claim of priority.

**Why the limit matters.** Setting $`s=t`$ in Yang’s inequality gives

```math
\frac{R(3,2t-1)}{2t-2}\ge \frac{R(3,t)}{t-1}+\frac12 .
```

Iterating from $`t=4`$ makes these ratios arbitrarily large. A uniform upper bound on the consecutive gaps would give a linear upper bound on $`R(3,t)`$ by summation, so the gaps are unbounded. Erdős and Sós ask for more. For every fixed threshold, **every** sufficiently late gap must exceed it. The argument here only shows that some gaps exceed it.

The key step replaces a four-cycle by the eight-vertex Wagner graph. Each outside vertex that saw opposite corners now sees three vertices in the replacement. The two omitted contacts are chosen so that every independent set projects back with a loss of at most one vertex. When there is no four-cycle, deleting a vertex separates the neighborhoods of its neighbors.

- [Proof, including the seven attachment rules](PROOF.md)
- [Sources, attribution and author review](REVIEW.md)
- [Finite checks of the two constructions](check_four.py)
- [Tracking issue #1486](https://github.com/1337isnot1337/solved-conjectures/issues/1486) and [Erdős Problem 544](https://www.erdosproblems.com/544)

Written proof with author-side checks. No independent mathematical review or external refereeing.
