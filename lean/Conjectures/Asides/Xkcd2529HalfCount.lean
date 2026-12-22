import Conjectures.Asides.Xkcd2529Partitions
import Conjectures.Asides.Xkcd2529Inputs
import Mathlib.Tactic.FieldSimp

/-! # Estimating the number of half-space walks -/

namespace MarbleWalk.Bridges
open Filter Finset
open scoped Classical
noncomputable section

private theorem tip_bound {n : ℕ} {b : Path} (hb : SAW n b) :
    ((tip b).2:ℝ) ≤ diameter b := by
  have h : (tip b).2 ≤ (diameter b : ℤ) := by
    have := le_diameter hb.has_tip hb.has_origin
    unfold dist origin at this
    simp only [sub_zero] at this
    omega
  exact_mod_cast h

theorem half_split {n : ℕ} (hn : 0 < n) (t : ℝ) :
    volume n Half ≤ ((bridges n).card:ℝ) * (codes n t).card +
      volume n (fun w => t < diameter w) * (codes n n).card := by
  let X := (space n).filter fun w => t < (diameter w:ℝ)
  let dec (x : Path × Finset ℕ) := rewind n 0 x.2 x.1
  have cov : (space n).filter Half ⊆
      (bridges n ×ˢ codes n t).image dec ∪ (X ×ˢ codes n n).image dec := by
    intro w hw
    obtain ⟨hw,hh⟩ := mem_filter.mp hw
    obtain ⟨b,hb,S,hs,eq,ew⟩ := unfold_half hn (mem_space.mp hw) hh
    have hsb := mem_space.mp (mem_filter.mp hb).1
    have ee : (↑(∑ i ∈ S, i):ℝ) = ((tip b).2:ℝ) := by exact_mod_cast eq
    have he : (tip b).2 ≤ n := hsb.high _ hsb.has_tip
    by_cases ht : ((tip b).2:ℝ) ≤ t
    · exact mem_union_left _ (mem_image.mpr ⟨(b,S),mem_product.mpr ⟨hb,
        mem_filter.mpr ⟨mem_powerset.mpr hs,ee.trans_le ht⟩⟩,ew⟩)
    · have hx : b ∈ X := mem_filter.mpr ⟨mem_space.mpr hsb,
        lt_of_lt_of_le (lt_of_not_ge ht) (tip_bound hsb)⟩
      exact mem_union_right _ (mem_image.mpr ⟨(b,S),mem_product.mpr ⟨hx,
        mem_filter.mpr ⟨mem_powerset.mpr hs,ee.trans_le (by exact_mod_cast he)⟩⟩,ew⟩)
  have h := ((card_le_card cov).trans (card_union_le _ _)).trans
    (Nat.add_le_add card_image_le card_image_le)
  rw [card_product,card_product] at h
  rw [volume_eq,volume_eq]
  exact_mod_cast h

private theorem small_code {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    ((codes n ((a/2)^2*n)).card : ℝ) ≤ Real.exp (a * Real.sqrt n) := by
  have h : 0 < Real.sqrt n := by positivity
  apply (codes_bound _ _ (show 0 < 2/(a*Real.sqrt n) by positivity)).trans
  rw [Real.exp_le_exp]
  apply le_of_eq
  field_simp
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]

private theorem fast_code (sb : SubBallistic) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ n : ℕ in atTop, volume n (fun w => v*n < diameter w) * (codes n n).card ≤
      Real.exp (n * Real.log μ) := by
  obtain ⟨d,hd,hd'⟩ := sb.diam hv
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (show 0 < d/4 by positivity)
  filter_upwards [hd',log_growth.eventually_lt_const
    (show Real.log μ < Real.log μ+d/4 by linarith),
    ht.eventually (eventually_ge_atTop (1/(d/2))),eventually_gt_atTop (0:ℕ)]
    with n he hc hg hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [chance,div_le_iff₀ (count_pos _)] at he
  apply (mul_le_mul he (codes_bound n n (half_pos hd))
    (Nat.cast_nonneg _) (by positivity)).trans
  rw [← Real.exp_log (count_pos n), ← Real.exp_add, ← Real.exp_add,Real.exp_le_exp]
  rw [div_lt_iff₀ hn',logCount] at hc
  linarith

theorem half_eventual (sb : SubBallistic) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, volume n Half ≤ Real.exp (n * Real.log μ + a*Real.sqrt n + 1) := by
  filter_upwards [fast_code sb (show 0 < (a/2)^2 by positivity),
    eventually_gt_atTop (0:ℕ)] with n hf hn
  have h := (half_split hn ((a/2)^2*n)).trans
    (add_le_add (mul_le_mul (bridge_bound n) (small_code ha hn)
      (Nat.cast_nonneg _) (Real.exp_pos _).le) hf)
  apply h.trans
  rw [← Real.exp_add,Real.exp_add _ 1]
  have he : Real.exp (n*Real.log μ) ≤ Real.exp (n*Real.log μ + a * Real.sqrt n) :=
    Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1)
    (Real.exp_pos (n*Real.log μ+a*Real.sqrt n)).le]

theorem half_bound (sb : SubBallistic) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, ∀ n : ℕ, volume n Half ≤ Real.exp (n * Real.log μ + a*Real.sqrt n + C) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (half_eventual sb ha)
  obtain ⟨i,_,hi⟩ := (range (m+1)).exists_max_image logCount ⟨0,mem_range.mpr (by omega)⟩
  refine ⟨max 1 (logCount i),fun n => ?_⟩
  by_cases he : m ≤ n
  · exact (hm n he).trans (Real.exp_le_exp.mpr (add_le_add le_rfl (le_max_left _ _)))
  · have e : volume n Half ≤ volume n (fun _ => True) := volume_mono fun _ _ _ => trivial
    apply e.trans
    rw [volume_all,← Real.log_le_iff_le_exp (count_pos n)]
    apply (hi n (mem_range.mpr (by omega))).trans
    have := log_mu_pos
    exact le_add_of_nonneg_of_le (by positivity) (le_max_right _ _)

end
end MarbleWalk.Bridges
