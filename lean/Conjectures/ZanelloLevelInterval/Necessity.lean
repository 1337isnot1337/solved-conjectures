import Conjectures.ZanelloLevelInterval.Structure
import Conjectures.ZanelloLevelInterval.Initial
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Necessary conditions for the middle entries

If the outer entries of a level Hilbert function force the block structure, then every middle entry
is `t s + q`, where `s` and `q` are controlled by one common space of forms in `k` variables.
-/

namespace ZanelloLevelInterval

open MvPolynomial Module

variable {K : Type*} [Field K] {σ ι : Type*}

/-- The entries of a level Hilbert function whose outer entries force the block structure. The
number `s j` is the dimension of the contractions of degree `j` of the common space. -/
theorem entries_of_outer {e t k p : ℕ} {h : ℕ → ℕ} (hh : IsLevelHilbert K (e + 1) h) (ht : 2 ≤ t)
    (hnum : NumericalStep e t k p) (h1 : h 1 = t * p + k) (h2 : h e = p + t * k)
    (h3 : h (e + 1) = t) :
    ∃ s q : ℕ → ℕ, s e = p ∧
      (∀ i j, i + j = e + 1 → 1 ≤ i → 1 ≤ j →
        h j = t * s i + q j ∧ s j ≤ q j ∧ q j ≤ Nat.multichoose k j) ∧
      ∀ k' d, k = k' + 1 → e = d + 2 → s 2 + 2 ≤ Nat.multichoose k 2 →
        p + Nat.multichoose (k' + 1) d + Nat.multichoose k' d ≤ Nat.multichoose k e := by
  obtain ⟨n, W₀, hW₀⟩ := isLevelHilbert_iff.1 hh
  obtain ⟨W, hW⟩ := hW₀.exists_baseChange (AlgebraicClosure K)
  obtain ⟨F, C, X, hspan, hB, hC⟩ := hW.exists_blocks ht hnum h1 h2 h3
  have : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
  have hCform : C ≤ Form _ _ e := hB.C_le
  refine ⟨fun j => finrank (AlgebraicClosure K) (Der (e - j) C),
    fun j => finrank (AlgebraicClosure K) ↥(Der (e + 1 - j) W ⊓ basePart X), ?_, ?_, ?_⟩
  · dsimp only
    rw [Nat.sub_self, der_zero, hC]
  · intro i j hij hi hj
    dsimp only
    have h4 := hB.finrank_der (m := e + 1 - j) (j := j - 1) (by omega)
    rw [hspan, Fintype.card_fin, hW.finrank_eq (e + 1 - j) j (by omega),
      show j - 1 = e - i by omega] at h4
    refine ⟨h4, ?_, ?_⟩
    · have h5 := hB.der_C_le (e - j)
      rw [hspan, show e - j + 1 = e + 1 - j by omega] at h5
      have := finite_of_le_form (inf_le_left.trans (der_le_form hW.le_form
        (by omega : e + 1 - j + j = e + 1)) : Der (e + 1 - j) W ⊓ basePart X ≤ _)
      exact Submodule.finrank_mono h5
    · have h5 := hB.finrank_base_le (m := e + 1 - j) (j := j) (by omega)
      rwa [hspan] at h5
  · rintro k' d rfl rfl hs
    obtain ⟨φ, π, hr⟩ := exists_retract (iSup_le hB.le_pol) hB.finrank_add (W := C) (by
      intro c hc l hl
      have : ⨆ i, X i ≤ LinearMap.ker (con.flip c) :=
        iSup_le fun i x hx => hB.kill_C i x hx c hc
      exact this hl)
    have h4 := finrank_le_of_two_quadrics (C := C.map (pull φ)) (by
      rw [Submodule.map_le_iff_le_comap]
      exact fun F hF => pull_mem hr.linear (hCform hF)) (by
      rw [hr.finrank_der]
      exact hs)
    rwa [hr.finrank_map, hC] at h4

/-- The numerical condition of the general proposition on common spaces. -/
theorem numericalStep_of_le {e t k p : ℕ} (hk : 0 < k) (ht : 2 ≤ t) (htk : k * t < k + p)
    (hN : ∀ α, α < k → k * Nat.multichoose α e ≤ p * α) : NumericalStep e t k p := by
  intro a κ b n h1 h2 h3 h4 h5 h6
  have : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
  exact dimensions_of_steps hk h1 h2 h3 h4 hN (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])

/-- The numerical condition for two forms. -/
theorem numericalStep_two {e k p : ℕ}
    (hN : ∀ α, α < k → Nat.multichoose α e + k < p + α) : NumericalStep e 2 k p := by
  intro a κ b n h1 h2 h3 h4 h5 h6
  exact dimensions_of_steps_two (Fintype.card_fin 2) h1 h2 h3 h4 hN
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])

end ZanelloLevelInterval
