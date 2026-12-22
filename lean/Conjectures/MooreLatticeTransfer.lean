import Conjectures.MooreFactorTransfer

/-! Applying a rational functional that is nonzero at 1 recovers
rational coordinates from their real span. -/

namespace MooreGap.Lattice
noncomputable section

theorem rational_span {k : ℕ} {V : Set (Fin k → ℚ)} {c : Fin k → ℝ}
    (rat : ∀ i, ∃ q : ℚ, c i = (q:ℝ))
    (hc : c ∈ Submodule.span ℝ ((fun v : Fin k → ℚ => fun i => (v i:ℝ)) '' V)) :
    ∃ w ∈ Submodule.span ℚ V, ∀ i, (w i:ℝ) = c i := by
  have one : (1:ℝ) ∉ (⊥ : Submodule ℚ ℝ) := by simp
  obtain ⟨L,ne,_⟩ := Submodule.exists_le_ker_of_notMem one
  refine ⟨(L 1)⁻¹ • (fun i => L (c i)),
    (Submodule.span ℚ V).smul_mem _ (Factor.rational_image hc L), ?_⟩
  intro i
  obtain ⟨q,hq⟩ := rat i
  have eq : L (c i) = q * L 1 := by
    have qr : c i = q • (1:ℝ) := by rw [Rat.smul_def,mul_one,hq]
    rw [qr,map_smul,smul_eq_mul]
  change (((L 1)⁻¹ * L (c i):ℚ):ℝ) = c i
  rw [eq,mul_comm q,inv_mul_cancel_left₀ ne,hq]

end
end MooreGap.Lattice
