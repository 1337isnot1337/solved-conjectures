# Bollobás–Eldridge–Catlin: recognizing bounded-error near-clique components

**Status:** Proved a recognition-and-packing theorem for uniformly near-regular, locally clique-like graphs, with a checkable count condition. It allows any fixed coefficient in the linear neighborhood-defect bound. Direct written self-audit only; no independent mathematical review, Lean, priority claim, or unrestricted resolution.

Fix constants $`C,D\ge0`$ and a cap-ratio bound $`J\ge1`$. In a graph of cap-plus-one A suppose every vertex has degree at least A−1−D and every open neighborhood has at most CA missing pairs. Join ordinary neighboring vertices in a strong graph if their closed neighborhoods intersect in at least $`9A/10`$ vertices. For sufficiently large A the strong components have orders $`A+O_{C,D}(1)`$ and every vertex has exterior degree $`O_{C,D}(1)`$.

Now let two such graphs have order $`AB-1`$, with A and B comparable within factor J, both sufficiently large. Compute their strong component counts P and Q respectively. If $`P\ge B`$ and $`Q\ge A`$, then the graphs pack. There are no supplied partitions or prescribed component sizes. The inequality on the computed counts is the extra assumption; it is not automatic for arbitrary C.

## Recognition and a bounded size error

For any u the sum of $`|N[u]\setminus N[v]|`$ over neighbors v is twice the number of missing pairs inside $`N(u)`$. Any incident edge that is not strong contributes more than A/10−D to that sum. For $`A\ge20D`$ it contributes more than A/20, so at most $`b=\lceil40C\rceil`$ incident edges are weak. Along a strong edge each one-direction closed-neighborhood difference is at most A/10. Endpoints of a strong three-edge path thus have at least $`7A/10-D-2-2b`$ common strong neighbors; for large A this is positive. The diameter of each strong component is at most two. Every ordinary exterior edge is weak, and the component order is at least $`A-D-b`$.

If a component C₀ has order m>A, its internal nonedge count is at least $`m(m-A)/2`$ by the degree cap. Each internal nonedge has at least $`4A/5-D-2b`$ common strong neighbors, by diameter two. Charge each such pair to all those witnesses inside C₀. The total charge is at most mCA. For sufficiently large A the witness bound is at least A/2, which gives $`m-A\le4C`$. This is the same recognition mechanism as the [strict near-clique theorem](NEAR-CLIQUE-RECOGNITION.md), but uses the surplus permitted by a larger coefficient instead of trying to rule it out.

## Apply the oversized-grid theorem

Take a fixed integer $`w\ge \max(D+b,4C)`$. Since every source component has order at least A−w, the count satisfies $`P\le(AB-1)/(A-w)\le B+2wB/A`$ for sufficiently large A. Similarly $`Q\le A+2wA/B`$. With comparable caps the differences $`P-B,Q-A`$ are bounded by 2wJ. Relative to Q and P as the grid dimensions, the absolute piece deviations are bounded by a constant, say $`w+2wJ`$. They meet the one-thirty-second bounds in the [oversized-grid theorem](OVERSIZED-BASE-GRID.md) once both caps are sufficiently large.

If either count is strictly above its reference value, the common deletion total $`PQ-(AB-1)`$ is at least $`\min(A,B)+1`$. It then exceeds the product of the two bounded maximum deficit magnitudes, so the common layer is automatic. If both counts equal the reference values, the common deficit is one and a negative part exists on each side; the one-edge common layer works. The carrier loads in the oversized-grid theorem are bounded by constants because the deviations are bounded and P,Q are comparable. Therefore the bounded exterior degrees meet its load-sensitive exterior condition for large caps. This proves packing.

Compared with strict recognition for coefficients below 1/2, this admits wider local defect budgets and components larger than the exact cap sizes. The tradeoff is the count check and an additive, not fractional, minimum-degree slack.

**Attribution.** Strong-edge decomposition is related to [Harris–Schneider–Su](https://groups.csail.mit.edu/tds/papers/Su/coloralg50.pdf); the integer surplus estimate uses missing-pair witness charging. Original BEC attribution is to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin. Compare [Kim–Liu](https://arxiv.org/abs/2612.10346) for the general asymptotic and bounded-cap exact cases. A targeted primary-source check did not establish priority.

[Research provenance](https://github.com/1337isnot1337/solved-conjectures/blob/4ac4d2a9874fb5ef90fd3903f8dd22ed31beac74/research/bec-bounded-error-recognition.md). [Audit](AUDIT.md#low-degree-and-bounded-error-recognition).
