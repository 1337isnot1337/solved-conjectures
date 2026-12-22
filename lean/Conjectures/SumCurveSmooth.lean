import Conjectures.SumCurveExcess

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
open Rohrbach

theorem Profile.normalized (h : Profile n w) (hn : 0 < n) (hp : 0 < total n w) :
    Law n (fun i => w i / total n w) :=
  ⟨h.shrink hp.le,hn,by rw [total_div,div_self hp.ne']⟩

theorem Profile.test (h : Profile n w) (hn : 0 < n) (hp : 0 < total n w)
    (hb : ∀ i, Rohrbach.square w i ≤ a) :
    height * (total n w)^2 ≤ n * a := by
  rw [← le_div_iff₀ (by positivity : 0 < (total n w)^2)]
  refine height_le ⟨n,_,h.normalized hn hp,fun i => ?_⟩
  rw [square_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hb i) (by positivity))
    (sq_nonneg _)

theorem Inside.local_count (ha : Inside n A) (m s : ℕ) :
    window m (Rohrbach.square (marks A)) s ≤ 2*(m:ℝ)+collisions A := by
  have he := (ha.marks_profile.spill.window_le m s).trans ha.leftover
  have hh : window m (Rohrbach.square (marks A)) s ≤
      ∑ t ∈ range m, (2+translate t (spill (marks A)) s) := by
    apply sum_le_sum
    intro t _
    by_cases ht : t ≤ s
    · rw [translate,translate,ite_eq_left ht,ite_eq_left ht,spill,capped]
      linarith [min_le_left (1:ℝ) (Rohrbach.square (marks A) (s-t) / 2)]
    simp [translate,ht]
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← window] at hh
  linarith only [he,hh]

theorem Inside.smooth (ha : Inside n A) (hm : 0 < m) (hp : 0 < A.card) :
    height * A.card^2 * m ≤ (n+m:ℝ) * (2*m+collisions A) := by
  have hv : 0 < total (n+m) (window m (marks A)) := by
    rw [ha.marks_profile.window_mass,ha.total_marks]
    positivity
  have hh (i) : Rohrbach.square (window m (marks A)) i ≤ m * (2*(m:ℝ)+collisions A) := by
    rw [square_window,window]
    have he : ∀ t ∈ range m, translate t (window m (Rohrbach.square (marks A))) i ≤
        2*(m:ℝ)+collisions A := by
      intro t _
      rw [translate]
      split
      · exact ha.local_count _ _
      exact add_nonneg (by positivity) ha.collision_pos
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum he
  have hl := (ha.marks_profile.window m).test (by omega) hv hh
  rw [ha.marks_profile.window_mass,ha.total_marks,Nat.cast_add] at hl
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (m:ℝ))).mp
  linarith only [hl]

end
end SumCurve
