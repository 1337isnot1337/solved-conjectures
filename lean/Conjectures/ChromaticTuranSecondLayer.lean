import Conjectures.ChromaticTuranSecondLayer.CostTest
import Conjectures.ChromaticTuranSecondLayer.Describe
import Conjectures.ChromaticTuranSecondLayer.Spectral
import Conjectures.ChromaticTuranSecondLayer.Written

/-!
# The chromatic Turán problem for edges and for the largest eigenvalue

Consider the graphs on `n` vertices without a clique of order `r + 1` that need at least `r + k`
colors. For `2 ≤ k`, `4 * k ≤ 3 * r` and all sufficiently large `n` the graph with the largest
adjacency eigenvalue is unique up to isomorphism. It is the explicit graph `Extremal r k n`, a join
of `r - k` path blocks, and it also has the largest number of edges.

For every `2 ≤ r` and every number `s` of required colors the submodules prove the bounded structure
of the maximizers, the finite test for the leading costs, and a finite list of descriptions, for each
residue of `n` modulo `r`, of all spectral maximizers of large order.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

/-- Every adjacency eigenvalue is at most `rho` in absolute value. -/
lemma abs_le_rho {V : Type*} [Fintype V] [Nonempty V] [inst : DecidableEq V] (G : SimpleGraph V) {t : ℝ}
    (ht : t ∈ spectrum ℝ (G.adjMatrix ℝ)) : |t| ≤ rho G := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  rw [(adjMatrix_isHermitian G).spectrum_real_eq_range_eigenvalues] at ht
  obtain ⟨i, hi⟩ := ht
  obtain ⟨x, hx⟩ : ∃ x : V → ℝ, x = ⇑((adjMatrix_isHermitian G).eigenvectorBasis i) := ⟨_, rfl⟩
  have h0 : x ≠ 0 := by
    intro h0
    have := (adjMatrix_isHermitian G).eigenvectorBasis.orthonormal.ne_zero i
    exact this (by ext v; rw [← hx, h0]; rfl)
  have he : ∀ v, nsum G x v = t * x v := fun v => by
    have := congrFun ((adjMatrix_isHermitian G).mulVec_eigenvectorBasis i) v
    rw [mulVec_eq_nsum, hi, ← hx] at this
    simpa using this
  have h1 : ∑ v, |x v| ^ 2 = ∑ v, x v ^ 2 := sum_congr rfl fun v _ => sq_abs _
  refine le_rho_of_quad G (x := fun v => |x v|) (fun h => h0 ?_) ?_
  · funext v; simpa using congrFun h v
  · rw [h1, ← abs_of_nonneg (sum_nonneg fun v _ => sq_nonneg (x v) : 0 ≤ ∑ v, x v ^ 2), ← abs_mul,
      ← quad_eq_of_eig G he]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
    split_ifs <;> simp

/-- `rho` is an adjacency eigenvalue. -/
lemma rho_mem_spectrum {V : Type*} [Fintype V] [Nonempty V] [inst : DecidableEq V] (G : SimpleGraph V) :
    rho G ∈ spectrum ℝ (G.adjMatrix ℝ) := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact (rho_isGreatest G).1

/-- **The spectral theorem.** For `2 ≤ k`, `4 * k ≤ 3 * r` and every vertex set of sufficiently large
order `n`, the spectral maximizers among the graphs without a clique of order `r + 1` that need at
least `r + k` colors are exactly the graphs isomorphic to `Extremal r k n`. They also have the
largest number of edges, and this number is `edgeValue r k n`. -/
theorem spectral_theorem (r k : ℕ) (hk : 2 ≤ k) (h : 4 * k ≤ 3 * r) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V], n₀ ≤ Fintype.card V → ∀ G : SimpleGraph V,
      (SpecMax r (r + k) G ↔ Nonempty (G ≃g Extremal r k (Fintype.card V))) ∧
      (SpecMax r (r + k) G → EdgeMax r (r + k) G ∧ (edges G : ℤ) = edgeValue r k (Fintype.card V)) := by
  obtain ⟨n₁, h1⟩ := spectral_unique r k (by omega) h
  obtain ⟨n₂, h2⟩ := edge_theorem r k (by omega) h
  obtain ⟨_, -, n₃, h3⟩ := spec_structure r (r + k) (by omega)
  refine ⟨max n₁ (max n₂ (max n₃ 1)), fun V _ hV G => ?_⟩
  simp only [max_le_iff] at hV
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have huniq := h1 V hV.1
  have hiff : SpecMax r (r + k) G ↔ Nonempty (G ≃g Extremal r k (Fintype.card V)) := by
    refine ⟨huniq G, fun ⟨e⟩ => ?_⟩
    obtain ⟨M, hM⟩ := (h3 V hV.2.2.1).2.1
    obtain ⟨e'⟩ := huniq M hM
    exact hM.of_iso (e'.trans e.symm)
  refine ⟨hiff, fun hG => ?_⟩
  obtain ⟨e⟩ := hiff.1 hG
  obtain ⟨h4, h5⟩ := h2 V hV.2.1
  have h6 : (edges G : ℤ) = edgeValue r k (Fintype.card V) := by rw [edges_eq_of_iso e, h5]
  exact ⟨⟨hG.1, fun H hH => by exact_mod_cast (h4 H hH).trans h6.ge⟩, h6⟩

/-- **One graph attains both maxima.** For `2 ≤ k`, `4 * k ≤ 3 * r` and all sufficiently large `n`
there is an admissible graph `G` on `n` vertices with the stated number of edges and an eigenvalue `ρ`
such that every admissible graph on `n` vertices has at most as many edges, all its eigenvalues are
at most `ρ` in absolute value, and only the graphs isomorphic to `G` reach `ρ`. -/
theorem simultaneous_maxima (r k : ℕ) (hk : 2 ≤ k) (h : 4 * k ≤ 3 * r) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ G : SimpleGraph (Fin n), Admissible r (r + k) G ∧
      (edges G : ℤ) = SimpleGraph.turanNumber (n + k) r - k * n + k - k.choose 2
        - max 0 (max (4 * k - 2 * r : ℤ) (16 * k - 10 * r)) ∧
      ∃ ρ ∈ spectrum ℝ (G.adjMatrix ℝ), ∀ H : SimpleGraph (Fin n), Admissible r (r + k) H →
        edges H ≤ edges G ∧ ∀ t ∈ spectrum ℝ (H.adjMatrix ℝ), |t| ≤ ρ ∧ (|t| = ρ → Nonempty (H ≃g G)) := by
  obtain ⟨n₁, h1⟩ := spectral_theorem r k hk h
  obtain ⟨_, -, n₂, h2⟩ := spec_structure r (r + k) (by omega)
  refine ⟨max n₁ (max n₂ 1), fun n hn => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h3 := h1 (Fin n) (by rw [Fintype.card_fin]; exact hn.1)
  obtain ⟨G, hG⟩ := (h2 (Fin n) (by rw [Fintype.card_fin]; exact hn.2.1)).2.1
  obtain ⟨h4, h5⟩ := (h3 G).2 hG
  rw [Fintype.card_fin] at h5
  refine ⟨G, hG.1, h5, rho G, rho_mem_spectrum G, fun H hH => ⟨h4.2 H hH, fun t ht => ?_⟩⟩
  have h6 := abs_le_rho H ht
  refine ⟨h6.trans (hG.2 H hH), fun h7 => ?_⟩
  have hHmax : SpecMax r (r + k) H := ⟨hH, fun H' hH' => (hG.2 H' hH').trans (h7 ▸ h6)⟩
  obtain ⟨e⟩ := (h3 H).1.1 hHmax
  obtain ⟨e'⟩ := (h3 G).1.1 hG
  exact ⟨e.trans e'.symm⟩

end ChromaticTuranSecondLayer
