import Conjectures.DensityFolkmanDefs
import Conjectures.DensityFolkmanSymplectic
import Conjectures.DensityFolkmanWp
import Conjectures.DensityFolkmanLinesTools
import Conjectures.DensityFolkmanLinesColor
import Conjectures.DensityFolkmanLinesProb
import Conjectures.DensityFolkmanLinesMain
import Conjectures.DensityFolkmanAccounting
import Conjectures.DensityFolkmanRouting
import Conjectures.DensityFolkmanCircuit
import Conjectures.DensityFolkmanCircBuild
import Conjectures.DensityFolkmanExpander
import Conjectures.DensityFolkmanColoringGraph
import Conjectures.DensityFolkmanColoringBuild
import Conjectures.DensityFolkmanColoringSize
import Conjectures.DensityFolkmanColoringAlphaCert
import Conjectures.DensityFolkmanColoringAlpha
import Conjectures.DensityFolkmanColoringMatch
import Conjectures.DensityFolkmanColoringHit
import Conjectures.DensityFolkmanColoringMain

/-!
# Hàn–Rödl–Szabó Density Folkman Conjecture & Uniform Hitting Theorem

Top-level public entry point for the **completely unconditional** Lean 4
formalization of `results/bollobas-erdos-tuza-maximum-sets/`:

- `density-folkman.md`: Hàn–Rödl–Szabó density Folkman upper bound
  `r(k - 1) + 1 ≤ F(r, k, k + 1) ≤ CP₁(1/r, k) ≤ B r³ k (log(2k))^B`
  (`densityFolkman_main`) and literal disproof of Conjecture 1 for every fixed
  `r ≥ 2` and `ε ∈ (0, 1)` (`han_rodl_szabo_conjecture1_disproof`).
- `lines.md`: Uniform hitting theorem `α(G) = s`,
  `n - h(G) ≤ C n^(2/3) s^(1/3) (log(2s))^A` for all `2 ≤ s ≤ n`
  (`uniformHitting_unconditional`), and uniform Erdős–Rogers bound
  `f_{s,s+1}(n) ≤ C n^(2/3) s^(1/3) (log(2s))^A` (`erdosRogers_uniform`).
- `coloring.md`: Deletion-resistant low-chromatic graph `F` with `α(F) = N`,
  `h(F) ≥ N / L^a`, `χ(F) ≤ L^a`, `N ≤ |V(F)| ≤ N L^a`
  (`coloringLemma_unconditional`), discharging §1 unconditionally via
  `(2L)`-wise independent degree-`< 2L` polynomial hashes over `ZMod p` and
  `O(L^3)`-gate Horner evaluation circuits (`sparseAssignment_unconditional`),
  while also proving the TUZ bucket-replication reduction (`sparseAssignment_of_tuz`,
  `coloringLemma_of_tuz`).
- `routing.md`: Valiant–Brebner deletion-resistant butterfly routing,
  binary-tree output ordering, layered path tracing, and failed-route accounting.

All main theorems are completely unconditional, zero-`sorry`, zero-custom-axiom,
depending solely on `{propext, Classical.choice, Quot.sound}`.
-/

namespace DensityFolkman

/-- Main Theorem of `lines.md` (**unconditional**): Uniform Hitting Theorem for all `2 ≤ s ≤ n`. -/
theorem uniformHitting_unconditional : UniformHittingStatement :=
  uniformHitting_of_coloringLemma coloringLemma_unconditional

/-- Uniform Erdős–Rogers corollary (`lines.md`, **unconditional**): for all `2 ≤ s ≤ n`,
there is a `K_{s+1}`-free graph on `n` vertices whose largest `K_s`-free subset has size
at most `C * n^(2/3) * s^(1/3) * (log(2s))^A`. -/
theorem erdosRogers_uniform :
    ∃ (C : ℝ) (A : ℕ), 1 ≤ C ∧
      ∀ n s : ℕ, 2 ≤ s → s ≤ n →
        ∃ H : SimpleGraph (Fin n),
          HasCliqueNum H s ∧
          ∀ W : Finset (Fin n), (∀ K : Finset (Fin n), K ⊆ W → ¬ H.IsNClique s K) →
            (W.card : ℝ) ≤ C * (n : ℝ) ^ (2 / 3 : ℝ) * (s : ℝ) ^ (1 / 3 : ℝ) *
              (Real.log (2 * (s : ℝ))) ^ A :=
  erdosRogers_uniform_of_uniformHitting uniformHitting_unconditional

/-- Main Theorem of `density-folkman.md` (**unconditional**): There is an absolute
constant `B > 0` such that for all integers `r, k ≥ 2`, there exists a graph `H` on
`n` vertices with `r ∣ n`, `r * (k - 1) + 1 ≤ n ≤ B * r^3 * k * (log(2k))^B`, exact
clique number `k`, satisfying both the single-graph density Folkman property
`CP₁(1/r, k)` and the vertex Folkman property `F(r, k, k + 1)`. -/
theorem densityFolkman_main :
    ∃ B : ℕ, 0 < B ∧ ∀ r k : ℕ, 2 ≤ r → 2 ≤ k →
      ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
        r ∣ n ∧
        r * (k - 1) + 1 ≤ n ∧
        (n : ℝ) ≤ (B : ℝ) * (r : ℝ) ^ 3 * (k : ℝ) * (Real.log (2 * (k : ℝ))) ^ B ∧
        HasCliqueNum H k ∧
        DensityFolkmanGraph H r k ∧
        VertexFolkmanGraph H r k :=
  densityFolkman_of_uniformHitting uniformHitting_unconditional

/-- Literal disproof of Hàn–Rödl–Szabó Conjecture 1 (`density-folkman.md`, **unconditional**):
for every fixed `r ≥ 2` and `ε ∈ (0, 1)`, for all sufficiently large `k`, there
exists a `K_{k+1}`-free graph `H` on `n < k^(2 - ε)` vertices (`r ∣ n`) in which
every `1/r`-fraction of vertices contains a `K_k`. -/
theorem han_rodl_szabo_conjecture1_disproof :
    ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
        ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
          r ∣ n ∧
          (n : ℝ) < (k : ℝ) ^ (2 - ε) ∧
          HasCliqueNum H k ∧
          DensityFolkmanGraph H r k ∧
          VertexFolkmanGraph H r k :=
  han_rodl_szabo_conjecture1_disproof_of_uniformHitting uniformHitting_unconditional

/-- Conditional TUZ-based variant of `lines.md` (faithful to `coloring.md` §1). -/
theorem uniformHitting_of_tuz (htuz : TUZDisperserHypothesis) :
    UniformHittingStatement :=
  uniformHitting_of_coloringLemma (coloringLemma_of_tuz htuz)

/-- Conditional TUZ-based variant of `density-folkman.md`. -/
theorem densityFolkman_main_of_tuz (htuz : TUZDisperserHypothesis) :
    ∃ B : ℕ, 0 < B ∧ ∀ r k : ℕ, 2 ≤ r → 2 ≤ k →
      ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
        r ∣ n ∧
        r * (k - 1) + 1 ≤ n ∧
        (n : ℝ) ≤ (B : ℝ) * (r : ℝ) ^ 3 * (k : ℝ) * (Real.log (2 * (k : ℝ))) ^ B ∧
        HasCliqueNum H k ∧
        DensityFolkmanGraph H r k ∧
        VertexFolkmanGraph H r k :=
  densityFolkman_of_uniformHitting (uniformHitting_of_tuz htuz)

end DensityFolkman
