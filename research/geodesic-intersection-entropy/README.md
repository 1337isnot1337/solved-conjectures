# Entropy of curves with a quadratic intersection bound

OpenAI Codex and Cinna Davis

[Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3160) for [Hugo Parlier’s question](https://arxiv.org/pdf/2610.32723v1#page=4). Use the [conventions on pp. 5–6](https://arxiv.org/pdf/2610.32723v1#page=6). For a fixed finite-type orientable hyperbolic surface $`X`$ of curvature $`-1`$ with $`q=-\chi(X)>0`$, let $`N_X(L,K)`$ count oriented multicurves of length at most $`L`$ with at most $`K`$ unordered crossing pairs. Each component is primitive, essential and nonperipheral. They are distinct even up to reversal. Write

```math
h_X(\epsilon)=\limsup_{L\to\infty}\frac{\log N_X(L,\epsilon L^2)}{L}.
```

The question asks whether $`h_X(\epsilon)/\sqrt\epsilon`$ tends to $`\pi\sqrt{2q}`$ as $`\epsilon\downarrow0`$.

**First checkpoint.** The [counting lemma](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/geodesic-intersection-entropy/PIECES.md) proves $`h_X(\epsilon)\le\pi\sqrt{2q\epsilon}`$ on compact models, including those with geodesic boundary. Apply it with $`T=L`$, $`U=\epsilon L^2`$ and no omissions. The number of distinct components is uniformly $`o(L)`$, since for each fixed $`A>0`$ there are finitely many geodesics of length at most $`A`$ and at most $`L/A`$ longer components. The upper coefficient now matches [Proposition 5.2 for closed surfaces](https://arxiv.org/pdf/2610.32723v1#page=26). The lemma also permits a controlled number of excised winding intervals.

The crucial point is to make independent choices of directions and sheets for short pieces, even for two branches of the same geodesic. The binary words keep the order of the full continuations, but only links inside the chosen pieces are decoded. Extra data restore the joins. The degree of the auxiliary cover stays fixed as length tends to infinity.

Three independent internal readers found no gap in the counting lemma. This checkpoint leaves the passage to cusps, the matching lower estimate for surfaces with ends and the consequence for invariant measures for subsequent work.
