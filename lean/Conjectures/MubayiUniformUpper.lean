import Conjectures.MubayiUniformSize
import Conjectures.MubayiUniformOverlap
import Conjectures.MubayiReducedBest

/-! The first endpoint is close to the balanced cone value. Adding a
triple increases the optimum by at most the cube of its mass. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

variable {b a d D : ℕ} {T : Tree}

theorem Profile.Optimal.bounds {s : Profile b a d} (h : s.Optimal T)
    (size : D = 2*b+3*a+d) (big : 100000 ≤ D) :
    (∀ i, 1/(16*(D:ℝ)) ≤ s.x i ∧ s.x i ≤ 24/(D:ℝ) ∧ 3/4 ≤ s.z/s.x i) ∧
      ∀ j, s.u j ≤ 24/(D:ℝ) := by
  have test : coneBase D ≤ s.score :=
    le_trans (le_add_of_nonneg_right (by positivity)) (h.lower size big)
  obtain ⟨x,u,_⟩ := h.mass big size test
  exact ⟨x,fun j => (u j).2.1⟩

theorem Profile.Optimal.upper {s : Profile b 0 d} (h : s.Optimal T)
    (size : D = 2*b+3*0+d) (big : 100000 ≤ D) :
    s.score ≤ coneBase D + (b:ℝ)*g*(24/(D:ℝ))^3 :=
  h.toOK.cap size big (fun i => ((h.bounds size big).1 i).2.1)

theorem Profile.Optimal.adjacent {s : Profile b (a+1) d} (h : s.Optimal T)
    {q : Profile b a (d+3)} (hq : q.Optimal T)
    (size : D = 2*b+3*(a+1)+d) (big : 100000 ≤ D) :
    s.score ≤ q.score + (24/(D:ℝ))^3 := by
  obtain ⟨r,hr,eq⟩ := h.toOK.remove
  rw [eq]
  apply add_le_add (hq.best _ hr)
  have h₁ := pow_le_pow_left₀ (h.triples 0) ((h.bounds size big).2 0) 3
  linarith only [h₁,pow_nonneg (h.triples 0) 3]

end
end LiuMubayiNonjump.Canopy
