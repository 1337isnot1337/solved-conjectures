import Conjectures.ErdosFaudreeOrdmanEdgeMeans

/-! Split the residual mass at a chosen edge into the neighbors of
each endpoint and the remaining types. The exchange inequality controls
the sum of the two mean incident weights. -/

namespace ErdosFaudreeOrdmanRectangle.Matching
open Finset
open scoped Classical
noncomputable section

variable {I C : Type} [Fintype I] {S : C → Finset I} {Y p : I → I → ℝ}
  {s : Finset I} {r u : I → ℝ} {i j : I}

def side (Y : I → I → ℝ) (r : I → ℝ) (i k : I) :=
  if 0 < bonus Y i k then r k else 0

omit [Fintype I] in
private theorem side_pos {k : I} (h : 0 < side Y r i k) : 0 < bonus Y i k ∧ 0 < r k := by
  unfold side at h
  split at h
  · exact ⟨by assumption,h⟩
  exact (lt_irrefl _ h).elim

omit [Fintype I] in
private theorem side_on (hr : On s r) (Y : I → I → ℝ) (i : I) : On s (side Y r i) := by
  refine ⟨fun k => ?_,fun k hk => hr.mem k (side_pos hk).2⟩
  unfold side
  split
  · exact hr.nn k
  exact le_rfl

private theorem side_norm (hr : On s r) {k : I} (h : 0 < norm (side Y r i) k) :
    0 < bonus Y i k ∧ 0 < r k := by
  have hu := side_on hr Y i
  by_cases hz : side Y r i k = 0
  · simp [norm,hz] at h
  exact side_pos (lt_of_le_of_ne (hu.nn _) (Ne.symm hz))

omit [Fintype I] in
private theorem disjoint_sides (h : Dual S Y) (cl : Clique S s) (hr : On s r)
    (hi : i ∈ s) (hj : j ∈ s) (hij : 0 < bonus Y i j) :
    On s (r - (side Y r i + side Y r j)) := by
  have aux (k : I) : 0 ≤ (r - (side Y r i + side Y r j)) k := by
    simp only [Pi.sub_apply,Pi.add_apply,side]
    by_cases h₁ : 0 < bonus Y i k
    · by_cases h₂ : 0 < bonus Y j k
      · rw [bonus_sym h i k] at h₁
        rw [bonus_sym h j k] at h₂
        exact (hij.ne' (triangle h h₁ h₂ (cl _ hi _ hj))).elim
      simp [h₁,h₂]
    simp only [ite_eq_right h₁,zero_add]
    split <;> linarith [hr.nn k]
  refine ⟨aux,fun k hk => hr.mem k ?_⟩
  simp only [Pi.sub_apply,Pi.add_apply] at hk
  linarith [(side_on hr Y i).nn k,(side_on hr Y j).nn k]

def gift (Y : I → I → ℝ) (u : I → ℝ) (a : ℝ) :=
  gain (a * ∑ k, u k) * (-bilinear (norm u) Y (norm u))

def reward (Y : I → I → ℝ) (r : I → ℝ) (i j : I) (a : ℝ) :=
  gift Y (side Y r i) a + gift Y (side Y r j) a

theorem residual (h : Dual S Y) (cl : Clique S s) (hr : On s r)
    (hi : i ∈ s) (hj : j ∈ s) (hij : 0 < bonus Y i j) {a : ℝ} (ha : 0 ≤ a) :
    Realized s Y (a • r) (reward Y r i j a) := by
  have h₁ := (realized_zero h cl).group h.sym (side_on hr Y i) ha
  have h₂ := h₁.group h.sym (side_on hr Y j) ha
  have h₃ := h₂.free h cl (disjoint_sides h cl hr hi hj hij) ha
  rw [zero_add,← smul_add,← smul_add,add_sub_cancel] at h₃
  unfold reward gift
  convert h₃ using 1
  ring

def incident (Y : I → I → ℝ) (r : I → ℝ) (i : I) :=
  ∑ k, norm (side Y r i) k * bonus Y i k

private theorem incident_nn (hr : On s r) (Y : I → I → ℝ) (i : I) :
    0 ≤ incident Y r i :=
  sum_nonneg fun k _ => mul_nonneg (div_nonneg ((side_on hr Y i).nn k) (side_on hr Y i).total)
    (bonus_nn Y i k)

private theorem incident_eq (hr : On s r) (Y : I → I → ℝ) (i : I) :
    (∑ k, side Y r i k) * incident Y r i = mass (bonus Y) r i := by
  unfold incident mass
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  have he := congrFun (side_on hr Y i).recover k
  rw [Pi.smul_apply,smul_eq_mul] at he
  rw [← mul_assoc,he,mul_comm]
  rcases (bonus_nn Y i k).eq_or_lt with hz|hp
  · rw [← hz,zero_mul,zero_mul]
  rw [side,ite_eq_left hp]

private theorem incident_max (hr : On s r) (hn : ∃ k, 0 < r k) (Y : I → I → ℝ) (i : I) :
    ∃ k, 0 < r k ∧ incident Y r i ≤ bonus Y i k := by
  let t := univ.filter fun k => 0 < r k
  obtain ⟨l,hl⟩ := hn
  obtain ⟨k,hk,top⟩ := exists_max_image t (bonus Y i) ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩⟩
  refine ⟨k,(mem_filter.mp hk).2,?_⟩
  rcases (side_on hr Y i).norm_law with hu|hu
  · calc
      _ ≤ ∑ j, norm (side Y r i) j * bonus Y i k := by
        refine sum_le_sum fun j _ => ?_
        rcases (hu.nn j).eq_or_lt with hz|hp
        · simp [← hz]
        exact mul_le_mul_of_nonneg_left (top j (mem_filter.mpr
          ⟨mem_univ _,(side_norm hr hp).2⟩)) hp.le
      _ = _ := by rw [← sum_mul,hu.one,one_mul]
  simp [incident,hu,bonus_nn]

private theorem incident_sum (hm : MatchingLaw s (bonus Y) p r) (he : 0 < p i j) :
    incident Y r i + incident Y r j ≤ bonus Y i j := by
  by_cases hn : ∃ k, 0 < r k
  · obtain ⟨k,hk,h₁⟩ := incident_max hm.rest hn Y i
    obtain ⟨l,hl,h₂⟩ := incident_max hm.rest hn Y j
    exact (add_le_add h₁ h₂).trans (hm.spare i j k l he hk hl)
  push Not at hn
  have hz : r = 0 := funext fun k => (hn k).antisymm (hm.rest.nn k)
  simp [incident,norm,side,hz,bonus_nn]

private theorem incident_bound (h : Dual S Y) (cl : Clique S s) (hr : On s r) (i : I) :
    incident Y r i ≤ -bilinear (norm (side Y r i)) Y (norm (side Y r i)) := by
  let u := norm (side Y r i)
  rcases (side_on hr Y i).norm_law with hu|hu
  · have hu' : Law s u := hu
    let F (k l : I) := bonus Y i k + bonus Y i l + 2*Y k l
    have hsum : (∑ k, u k * ∑ l, u l * F k l) ≤ 0 := by
      refine sum_nonpos fun k _ => ?_
      rcases (hu'.nn k).eq_or_lt with h₀|hk
      · simp [← h₀]
      refine mul_nonpos_of_nonneg_of_nonpos hk.le (sum_nonpos fun l _ => ?_)
      rcases (hu'.nn l).eq_or_lt with h₀|hl
      · simp [← h₀]
      apply mul_nonpos_of_nonneg_of_nonpos hl.le
      have ht := neighbors h (side_norm hr hk).1 (side_norm hr hl).1
        (cl _ (hu'.mem k hk) _ (hu'.mem l hl))
      unfold F
      linarith
    have aux (k : I) : (∑ l, u l * F k l) =
        bonus Y i k + incident Y r i + 2 * ∑ l, u l * Y k l := by
      simp only [F,mul_add,sum_add_distrib,← sum_mul,hu'.one,one_mul,
        mul_left_comm (u _) (2:ℝ),← mul_sum]
      rfl
    simp only [aux,mul_add,sum_add_distrib,← sum_mul,hu'.one,one_mul,
      mul_left_comm (u _) (2:ℝ),← mul_sum] at hsum
    change incident Y r i + incident Y r i + 2 * bilinear u Y u ≤ 0 at hsum
    change incident Y r i ≤ -bilinear u Y u
    linarith
  simp [incident,hu,bilinear]

private theorem gift_bound (h : Dual S Y) (cl : Clique S s) (hr : On s r) (i : I) :
    2*c*mass (bonus Y) r i - c^2*incident Y r i ≤
      blend * gift Y (side Y r i) 1 + (1-blend) * gift Y (side Y r i) 2 / 4 := by
  let u := side Y r i
  let t := ∑ k, u k
  have ht : 0 ≤ t := (side_on hr Y i).total
  have hn : 0 ≤ blend*gain t + (1-blend)*gain (2*t)/4 :=
    add_nonneg (mul_nonneg blend_bounds.1 (gain_nn _))
      (div_nonneg (mul_nonneg blend_bounds.2 (gain_nn _)) (by norm_num))
  have h₁ := mul_le_mul_of_nonneg_right (rounded_gain ht) (incident_nn hr Y i)
  have h₂ := mul_le_mul_of_nonneg_left (incident_bound h cl hr i) hn
  have hh := h₁.trans h₂
  rw [← incident_eq hr]
  unfold gift
  simp only [one_mul]
  unfold t u at hh
  linarith only [hh]

theorem reward_bound (h : Dual S Y) (cl : Clique S s) (hm : MatchingLaw s (bonus Y) p r)
    (he : 0 < p i j) :
    2*c*row (bonus Y) r i j - c^2*bonus Y i j ≤
      blend * reward Y r i j 1 + (1-blend)*reward Y r i j 2/4 := by
  unfold row reward
  linarith only [gift_bound h cl hm.rest i,gift_bound h cl hm.rest j,
    mul_le_mul_of_nonneg_left (incident_sum hm he) (sq_nonneg c)]

end
end ErdosFaudreeOrdmanRectangle.Matching
