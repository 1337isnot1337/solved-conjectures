import Conjectures.MubayiConsecutive
import Conjectures.MubayiFixed
import Conjectures.MubayiTree

/-! Give each of the D parts the same mass and each tree its
half-root test. The triple blocks alone supply the stated gain. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

variable {b a d D : ℕ} {T : Tree}

theorem Profile.Optimal.lower {s : Profile b a d} (h : s.Optimal T)
    (size : D = 2*b+3*a+d) (big : 100000 ≤ D) :
    coneBase D + 8*(a:ℝ)/(27*(D:ℝ)^3) ≤ s.score := by
  let c := 2/(3*(D:ℝ))
  have hd : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hc : 0 ≤ c := by unfold c; positivity
  have tot : (D:ℝ) = 2*b+3*a+d := by exact_mod_cast size
  let q : Profile b a d := ⟨1/3,fun _ => 2*c,fun _ => 3*c,fun _ => c,
    fun _ => 1/2,fun _ => 3/64⟩
  have valid : q.OK T := by
    refine ⟨by norm_num [q],fun i => ?_,fun i => ?_,fun i => hc,?_,fun _ => basic_test T⟩
    · change 0 ≤ 2*c; positivity
    · change 0 ≤ 3*c; positivity
    simp [q]
    have eq : (D:ℝ)*c = 2/3 := by unfold c; field_simp
    rw [tot] at eq
    linarith only [eq]
  refine le_trans ?_ (h.best q valid)
  have base : 2/27 - (2*(b:ℝ)+3*a+d)*c^2/6 + a*c^3 =
      coneBase D + 8*(a:ℝ)/(27*(D:ℝ)^3) := by
    rw [← tot]
    unfold c coneBase
    field_simp
    ring
  rw [← base]
  simp [Profile.score,q]
  have extra : 0 ≤ (b:ℝ)*c^3 := by positivity
  linarith only [extra]

end
end LiuMubayiNonjump.Canopy
