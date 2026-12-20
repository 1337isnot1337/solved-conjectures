import Conjectures.MubayiReduced
import Conjectures.MubayiMassRange

/-! Apply the uniform mass estimates to every maximizing profile, including
any one selected for the interval comparison. -/

namespace LiuMubayiNonjump.Canopy

variable {b a d D : ℕ} {T : Tree} {s : Profile b a d}

theorem Profile.Optimal.mass (h : s.Optimal T) (big : 100000 ≤ D) (size : D = 2*b+3*a+d)
    (test : 2/27*(1-1/(D:ℝ)) ≤ s.score) :
    (∀ i, 1/(16*(D:ℝ)) ≤ s.x i ∧ s.x i ≤ 24/(D:ℝ) ∧ 3/4 ≤ s.z/s.x i) ∧
    (∀ i, 1/(16*(D:ℝ)) ≤ s.u i ∧ s.u i ≤ 24/(D:ℝ) ∧ 3/4 ≤ s.z/s.u i) ∧
    (∀ i, 1/(16*(D:ℝ)) ≤ s.v i ∧ s.v i ≤ 24/(D:ℝ) ∧ 3/4 ≤ s.z/s.v i) := by
  obtain ⟨R,f⟩ := model T
  obtain ⟨w,hw,eq⟩ := h.weights f
  have lo : Fintype.card (Axes b a d) ≤ D := by simp [Axes]; omega
  have hi : D ≤ 3*Fintype.card (Axes b a d) := by simp [Axes]; omega
  have m := mass_range hw big lo hi (test.trans_eq eq.symm) (blocks_upper f hw)
    (fun _ hy => (h.bound f hy).trans_eq eq.symm)
  exact ⟨fun i => m (.inl i), fun j => m (.inr (.inl j)), fun k => m (.inr (.inr k))⟩

end LiuMubayiNonjump.Canopy
