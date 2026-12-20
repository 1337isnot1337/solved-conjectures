import Conjectures.ErdosFaudreeOrdmanSixData

/-! Demand bounds on the two affine score intervals. -/

namespace ErdosFaudreeOrdmanRectangle.Allocation.Six
noncomputable section

variable {G B a b s t R P : ℝ}

theorem demand_nn (G s : ℝ) (hb : 0 < B) : 0 ≤ demand G B s :=
  div_nonneg (le_max_left _ _) hb.le

private theorem segment {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr' : 2*R^2 ≤ a*(1+a)) (hp' : 2*P^2 ≤ b*(1+b)) :
    2*(u*R+v*P)^2 ≤ (u*a+v*b)*(1+(u*a+v*b)) := by
  have hmul : (2*R*P)^2 ≤ (a*(1+a))*(b*(1+b)) := by
    calc
      _ ≤ (2*R^2)*(2*P^2) := by exact le_of_eq (by ring)
      _ ≤ _ := mul_le_mul hr' hp' (by positivity) (by positivity)
  have hcross : 4*R*P ≤ a*(1+b)+b*(1+a) := by
    nlinarith only [hmul,sq_nonneg (a*(1+b)-b*(1+a)),
      mul_nonneg ha (add_nonneg zero_le_one hb),mul_nonneg hb (add_nonneg zero_le_one ha)]
  have eq : 1+(u*a+v*b) = u*(1+a)+v*(1+b) := by linarith
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left hr' (sq_nonneg u),
    mul_le_mul_of_nonneg_left hp' (sq_nonneg v),
    mul_le_mul_of_nonneg_left hcross (mul_nonneg hu hv)]

private theorem demand_raw (G s : ℝ) (hb : 0 < B) :
    (1+s)/2 - G * line ((1+s)/2) - K ≤ demand G B s * B := by
  rw [demand,div_mul_cancel₀ _ hb.ne']
  exact le_max_right _ _

private theorem seg_line (ha : a ≤ s) (hb : s ≤ b) (h : b ≤ 2/5 ∨ 2/5 ≤ a)
    {u v : ℝ} (hs : u+v=1) (he : u*a+v*b=s) :
    line ((1+s)/2) = u * line ((1+a)/2) + v * line ((1+b)/2) := by
  unfold line
  rcases h with h|h
  · rw [max_eq_left (by linarith),max_eq_left (by linarith),max_eq_left (by linarith)]
    linarith
  rw [max_eq_right (by linarith),max_eq_right (by linarith),max_eq_right (by linarith)]
  linarith

private theorem demand_seg (hp : 0 < B) (ha : 0 ≤ a) (hab : a < b)
    (has : a ≤ s) (hsb : s ≤ b) (h : b ≤ 2/5 ∨ 2/5 ≤ a)
    (h1 : 2*demand G B a ^ 2 ≤ a*(1+a)) (h2 : 2*demand G B b ^ 2 ≤ b*(1+b))
    (ho : demand G B a ≤ demand G B b) :
    demand G B s ≤ demand G B b ∧ 2*demand G B s ^ 2 ≤ s*(1+s) := by
  let u := (b-s)/(b-a)
  let v := (s-a)/(b-a)
  have hz := sub_pos.mpr hab
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hsb) hz.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr has) hz.le
  have hs : u+v=1 := by unfold u v; field_simp; ring
  have he : u*a+v*b=s := by unfold u v; field_simp; ring
  have hl := seg_line has hsb h hs he
  have nn := demand_nn G a hp
  have mm := demand_nn G b hp
  have hle : demand G B s ≤ u*demand G B a + v*demand G B b := by
    rw [demand,div_le_iff₀ hp]
    refine max_le (by positivity) ?_
    rw [hl]
    linarith only [mul_le_mul_of_nonneg_left (demand_raw G a hp) hu,
      mul_le_mul_of_nonneg_left (demand_raw G b hp) hv,he,hs,congrArg (· * K) hs]
  refine ⟨hle.trans ?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left ho hu,congrArg (· * demand G B b) hs]
  have hf := segment hu hv hs ha (ha.trans hab.le) h1 h2
  rw [he] at hf
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (demand_nn G s hp) hle 2)
    (by norm_num : (0:ℝ) ≤ 2)).trans hf

theorem demand_bounds (hp : 0 < B) (hg : 143/1000 ≤ G) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h0 : demand G B (1/25) = 0) (hm : 2*demand G B (2/5)^2 ≤ 14/25)
    (ho : demand G B (2/5) ≤ demand G B 1) (he : demand G B 1 ≤ 1) :
    (s ≤ 1/25 → demand G B s = 0) ∧ demand G B s ≤ demand G B 1 ∧
      2*demand G B s^2 ≤ s*(1+s) := by
  have hz : demand G B 0 = 0 := by
    unfold demand line K
    rw [max_eq_left (by norm_num : (1414:ℝ)/1000 - 238/100*(1-(1+0)/2) ≤ (1+0)/2),
      max_eq_left (by linarith),zero_div]
  have h1 : 2*demand G B 0^2 ≤ 0*(1+0) := by rw [hz]; norm_num
  have h2 : 2*demand G B (2/5)^2 ≤ 2/5*(1+2/5) := by linarith
  constructor
  · intro hu
    have hl := demand_seg hp le_rfl (by norm_num) hs hu (Or.inl (by norm_num)) h1
      (by rw [h0]; norm_num) (by rw [hz,h0])
    exact le_antisymm (hl.1.trans h0.le) (demand_nn G s hp)
  rcases le_total s (2/5) with hu|hu
  · have hl := demand_seg hp le_rfl (by norm_num) hs hu (Or.inl le_rfl) h1 h2
      (by rw [hz]; exact demand_nn G _ hp)
    exact ⟨hl.1.trans ho,hl.2⟩
  exact demand_seg hp (by norm_num) (by norm_num) hu hs' (Or.inr le_rfl) h2
    (by nlinarith [demand_nn G 1 hp]) ho

end
end ErdosFaudreeOrdmanRectangle.Allocation.Six
