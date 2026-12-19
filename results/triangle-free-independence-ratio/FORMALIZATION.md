# Lean formalization of the linear bound

The module `TriangleFreeIndependenceRatio` formalizes the first result of the [written proof](PROOF.md): for a nonempty finite triangle-free graph on $`n`$ vertices with independence number $`a`$, the mean size $`m`$ of a uniformly random independent set, including the empty set, satisfies $`289m\lt n+208a`$. The proof uses one published theorem that is not formalized, the Radziszowski–Kreher minimum edge bound. It is an explicit hypothesis of the Lean theorems, so this is a **conditional formalization**, not a complete one.

## Definitions

* `RadziszowskiKreherBound` states the [Radziszowski–Kreher theorem](https://cs.rit.edu/~spr/PUBL/paper18.pdf#page=1) for every finite type `W` and graph `H : SimpleGraph W`. If `H.CliqueFree 3` and `H.indepNum ≤ k`, then `6 * Nat.card W ≤ Nat.card H.edgeSet + 13 * k`. This is the bound $`e(3,k+1,n)\ge6n-13k`$.
* `indepSets G` is the finset of all finsets $`s`$ with `G.IsIndepSet s`, the empty set included.
* `meanIndepSize G : ℚ` is the sum of their sizes divided by their number. This is the mean $`m`$ of the uniform distribution.
* The independence number is Mathlib's `SimpleGraph.indepNum`, and the triangle-free condition is `G.CliqueFree 3`.

## Main theorems

**Lean excerpt**

```lean
theorem linear_bound_of_radziszowskiKreher (hRK : RadziszowskiKreherBound.{u})
    [Nonempty V] (hG : G.CliqueFree 3) :
    289 * meanIndepSize G < (Fintype.card V : ℚ) + 208 * (G.indepNum : ℚ)

theorem linear_bound_nat_of_radziszowskiKreher (hRK : RadziszowskiKreherBound.{u})
    [Nonempty V] (hG : G.CliqueFree 3) :
    289 * ∑ I ∈ indepSets G, I.card <
      (Fintype.card V + 208 * G.indepNum) * (indepSets G).card

theorem four_thirds_of_density_of_radziszowskiKreher (hRK : RadziszowskiKreherBound.{u})
    [Nonempty V] (hG : G.CliqueFree 3)
    (hdens : (4 : ℚ) / 35 ≤ (G.indepNum : ℚ) / (Fintype.card V : ℚ)) :
    4 * meanIndepSize G / 3 < (G.indepNum : ℚ)
```

Here `V : Type u` has instances `[Fintype V] [DecidableEq V]`, and `G : SimpleGraph V` is arbitrary. The three statements are the linear bound, the same bound with denominators cleared, and the corollary $`a>4m/3`$ when $`a/n\ge4/35`$.

The other steps of the written argument are proved without `RadziszowskiKreherBound`. Each needs at most the ambient hypotheses of the main theorems: `sum_pow_nbr` assumes `G.CliqueFree 3`, `exists_low_degree` assumes `G.CliqueFree 3` and `Nonempty V`, `rk_residual` assumes `G.CliqueFree 3` and the bound itself, and the rest assume nothing beyond the finite graph. For an independent set $`I`$, `avail G I` is the vertex set of the residual graph $`H`$ and `nbr G I v` is the neighbourhood of $`v`$ in it.

* `sum_card_avail` proves the identity $`\mathbb E|V(H)|=m`$ in counting form.
* `sum_pow_nbr` proves $`\mathbb E\sum_{v\in V(H)}2^{d_H(v)}=n-m`$ for triangle-free graphs in counting form.
* `indepNum_induce_avail_add_le` proves $`\alpha(H)+|I|\le a`$.
* `eight_mul_le_pow` proves $`8d\le2^d+16`$.
* `exists_low_degree` proves the strictness step for a nonempty triangle-free graph: deleting one vertex from a maximum independent set leaves a residual vertex of residual degree at most one.
* `two_mul_card_edgeSet_induce` proves the handshake identity for an induced subgraph: twice its edge count is the sum over its vertices of their degrees inside it.
* `rk_residual` applies the hypothesis to the induced residual graph, through the handshake identity.

## Coverage

* Covered, conditional on `RadziszowskiKreherBound`: the inequality $`289m\lt n+208a`$ for every nonempty finite triangle-free simple graph, and the consequence $`a>4m/3`$ when $`a/n\ge4/35`$.
* Not covered: the Radziszowski–Kreher theorem itself, which is a published computer-assisted result, and the Shearer degree-sequence corollary for maximum degree at most 21 and order at most 192. The simultaneous local extension at arbitrary activities, which depends on Martinsson and Steiner, is also not covered, nor is the [large-girth limitation](LIMIT.md) and its asymptotic statements.

## Checks

These checks were run on 2026-12-18 in the repository's `lean` package.

* Toolchain: `leanprover/lean4:v4.35.0` (Lake 5.0.0). Mathlib `v4.35.0`, at revision `56a005855ea17e0b0958f73ec801ae140b0a1679` in `lean/lake-manifest.json`.
* Source: SHA-256 `ab34dd91e36e2a08feacc1b7143e11284e9daf50df2d51a3b015a7db46a5d291`, 464 lines.
* `cd lean && lake env lean -DwarningAsError=true Conjectures/TriangleFreeIndependenceRatio.lean` exits with status 0 and prints only the axiom report.
* `cd lean && lake build Conjectures.TriangleFreeIndependenceRatio` ends with `Build completed successfully (1286 jobs).`
* The `#print axioms` lines at the end of the file report `[propext, Classical.choice, Quot.sound]` for each of the three main theorems.
* The source contains no `sorry`, `admit`, custom `axiom`, `native_decide`, `implemented_by` or `opaque` declaration.

The module is imported by `lean/Conjectures.lean`, its main theorems are listed in `lean/ProofAudit.lean`, and it is part of `scripts/verify_lean.sh`. This page reports a local check; no hosted CI run is recorded here yet.

[Lean source](../../lean/Conjectures/TriangleFreeIndependenceRatio.lean)
