# Lean formalization of the density Folkman disproof and uniform hitting theorem

Twenty-one Lean modules under [`lean/Conjectures/DensityFolkman.lean`](../../lean/Conjectures/DensityFolkman.lean) prove the Hàn–Rödl–Szabó density Folkman disproof, the uniform hitting and Erdős–Rogers bounds, the deletion-resistant coloring lemma and the Valiant–Brebner routing lemma in [`results/bollobas-erdos-tuza-maximum-sets/`](README.md) (`density-folkman.md`, `lines.md`, `coloring.md`, `routing.md`). Every main theorem is proved unconditionally with only the standard axioms `propext`, `Classical.choice` and `Quot.sound` (no `sorry` and no custom axioms).

In Lean, `HasIndepNum G s` says $`\alpha(G)=s`$, `HasCliqueNum H k` says $`\omega(H)=k`$ (including `H.CliqueFree (k + 1)`), `HasHittingAtLeast G h` says every hitting set of all maximum independent sets has size at least $`h`$, `DensityFolkmanGraph H r k` says every subset $`S`$ with $`\lvert V\rvert\le r\lvert S\rvert`$ contains a $`K_k`$, and `VertexFolkmanGraph H r k` says every $`r`$-coloring of the vertices has a monochromatic $`K_k`$. `vertexFolkman_card_lower` and `vertexFolkman_of_densityFolkman` prove $`r(k-1)+1\le F(r,k,k+1)\le CP_1(1/r,k)`$.

## Main theorems

### Density Folkman upper bound and disproof of Conjecture 1 (`density-folkman.md`)

`DensityFolkman.densityFolkman_main` proves $`r(k-1)+1\le n\le B r^3 k(\log(2k))^B`$ for all $`r,k\ge2`$, and `han_rodl_szabo_conjecture1_disproof` derives the literal disproof of Hàn–Rödl–Szabó Conjecture 1.

**Lean excerpt**

```lean
theorem densityFolkman_main :
    ∃ B : ℕ, 0 < B ∧ ∀ r k : ℕ, 2 ≤ r → 2 ≤ k →
      ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
        r ∣ n ∧
        r * (k - 1) + 1 ≤ n ∧
        (n : ℝ) ≤ (B : ℝ) * (r : ℝ) ^ 3 * (k : ℝ) * (Real.log (2 * (k : ℝ))) ^ B ∧
        HasCliqueNum H k ∧
        DensityFolkmanGraph H r k ∧
        VertexFolkmanGraph H r k

theorem han_rodl_szabo_conjecture1_disproof :
    ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
        ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
          r ∣ n ∧
          (n : ℝ) < (k : ℝ) ^ (2 - ε) ∧
          HasCliqueNum H k ∧
          DensityFolkmanGraph H r k ∧
          VertexFolkmanGraph H r k
```

### Uniform hitting and Erdős–Rogers bounds (`lines.md`)

`uniformHitting_unconditional` proves that for all $`2\le s\le n`$, some $`n`$-vertex graph has $`\alpha(G)=s`$ and $`n-h(G)\le C n^{2/3} s^{1/3}(\log(2s))^A`$. `erdosRogers_uniform` states the equivalent complement bound for $`f_{s,s+1}(n)`$.

**Lean excerpt**

```lean
theorem erdosRogers_uniform :
    ∃ (C : ℝ) (A : ℕ), 1 ≤ C ∧
      ∀ n s : ℕ, 2 ≤ s → s ≤ n →
        ∃ H : SimpleGraph (Fin n),
          HasCliqueNum H s ∧
          ∀ W : Finset (Fin n), (∀ K : Finset (Fin n), K ⊆ W → ¬ H.IsNClique s K) →
            (W.card : ℝ) ≤ C * (n : ℝ) ^ (2 / 3 : ℝ) * (s : ℝ) ^ (1 / 3 : ℝ) *
              (Real.log (2 * (s : ℝ))) ^ A
```

### Coloring lemma and routing (`coloring.md`, `routing.md`)

`coloringLemma_unconditional` proves `ColoringLemmaStatement` unconditionally by constructing the sparse-assignment circuit directly via $`(2L)`$-wise independent degree-$`\lt 2L`$ polynomial hashes over `ZMod p` and $`O(L^3)`$-gate Horner evaluation circuits (`sparseAssignment_unconditional`). The modules also retain the conditional TUZ bucket-replication reductions (`sparseAssignment_of_tuz`, `coloringLemma_of_tuz`, `uniformHitting_of_tuz`, `densityFolkman_main_of_tuz`), `valiant_brebner_routing_lemma` and `global_accounting_bound`.

## Module layout

- **Core definitions & reductions:** [`DensityFolkmanDefs.lean`](../../lean/Conjectures/DensityFolkmanDefs.lean).
- **Symplectic generalized quadrangles `W(p)` & uniform hitting (`lines.md`):** [`DensityFolkmanSymplectic.lean`](../../lean/Conjectures/DensityFolkmanSymplectic.lean), [`DensityFolkmanWp.lean`](../../lean/Conjectures/DensityFolkmanWp.lean), [`DensityFolkmanLinesTools.lean`](../../lean/Conjectures/DensityFolkmanLinesTools.lean), [`DensityFolkmanLinesColor.lean`](../../lean/Conjectures/DensityFolkmanLinesColor.lean), [`DensityFolkmanLinesProb.lean`](../../lean/Conjectures/DensityFolkmanLinesProb.lean), [`DensityFolkmanLinesMain.lean`](../../lean/Conjectures/DensityFolkmanLinesMain.lean).
- **Butterfly routing & accounting (`routing.md`):** [`DensityFolkmanAccounting.lean`](../../lean/Conjectures/DensityFolkmanAccounting.lean), [`DensityFolkmanRouting.lean`](../../lean/Conjectures/DensityFolkmanRouting.lean).
- **Circuits, polynomial-hash sparse assignments & deletion-resistant graph `F` (`coloring.md`):** [`DensityFolkmanCircuit.lean`](../../lean/Conjectures/DensityFolkmanCircuit.lean), [`DensityFolkmanCircBuild.lean`](../../lean/Conjectures/DensityFolkmanCircBuild.lean), [`DensityFolkmanExpander.lean`](../../lean/Conjectures/DensityFolkmanExpander.lean), [`DensityFolkmanColoringGraph.lean`](../../lean/Conjectures/DensityFolkmanColoringGraph.lean), [`DensityFolkmanColoringBuild.lean`](../../lean/Conjectures/DensityFolkmanColoringBuild.lean), [`DensityFolkmanColoringSize.lean`](../../lean/Conjectures/DensityFolkmanColoringSize.lean), [`DensityFolkmanColoringAlphaCert.lean`](../../lean/Conjectures/DensityFolkmanColoringAlphaCert.lean), [`DensityFolkmanColoringAlpha.lean`](../../lean/Conjectures/DensityFolkmanColoringAlpha.lean), [`DensityFolkmanColoringMatch.lean`](../../lean/Conjectures/DensityFolkmanColoringMatch.lean), [`DensityFolkmanColoringHit.lean`](../../lean/Conjectures/DensityFolkmanColoringHit.lean), [`DensityFolkmanColoringMain.lean`](../../lean/Conjectures/DensityFolkmanColoringMain.lean).
- **Root entry point:** [`DensityFolkman.lean`](../../lean/Conjectures/DensityFolkman.lean).

## Coverage and limits

The rank-20 catalogue entry **Hàn–Rödl–Szabó density Folkman conjecture** (`density-folkman.md`, `lines.md`, `coloring.md`, `routing.md`) is formalized completely and unconditionally across all 21 modules (202 audited public declarations, standard axioms only, zero external hypotheses left undischarged).

The separate open-question partial supplements on fixed-ratio and regular Bollobás–Erdős–Tuza graphs ([logarithms.md](logarithms.md), [regular.md](regular.md), [proof.md](proof.md)) remain written proofs with finite checks only.
