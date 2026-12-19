import Conjectures.NonpowerWordMarkedComparison

/-! Continuous bounds for the marked-cycle CDF. At an interior threshold,
two piecewise linear tests bracket the desired event. The comparison law
is the exact uniform grid already proved for a uniform permutation. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

def atMost (t x : ℝ) : ℝ := if x ≤ t then 1 else 0

def softCut (a b x : ℝ) := min 1 (max 0 ((b-x) / (b-a)))

theorem continuous_softCut (a b : ℝ) : Continuous (softCut a b) :=
  continuous_const.min (continuous_const.max ((continuous_const.sub continuous_id).div_const _))

theorem softCut_one {a b x : ℝ} (hab : a < b) (hx : x ≤ a) : softCut a b x = 1 := by
  refine min_eq_left (le_max_of_le_right ?_)
  rw [le_div_iff₀ (sub_pos.mpr hab),one_mul]
  exact sub_le_sub_left hx b

theorem softCut_bounds {a b : ℝ} (hab : a < b) (x : ℝ) :
    atMost a x ≤ softCut a b x ∧ softCut a b x ≤ atMost b x := by
  constructor
  · unfold atMost
    split
    · next hx => rw [softCut_one hab hx]
    · exact le_min zero_le_one (le_max_left _ _)
  · unfold atMost
    split
    · exact min_le_left _ _
    · next hx =>
      exact min_le_of_right_le (max_le le_rfl (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (le_of_not_ge hx)) (sub_nonneg.mpr hab.le)))

theorem uniform_grid (t : ℝ) (N : ℕ) :
    uniformMark (atMost t) N =
      (⌊min 1 (max 0 t) * (N+1)⌋₊ : ℝ) / (N+1) := by
  rw [← uniform_marked_cdf]
  unfold uniformMark uniformMean atMost localMass
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro W _
  split <;> simp

theorem uniform_grid_limit {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (uniformMark (atMost t)) atTop (𝓝 t) := by
  have hz := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hl := (tendsto_const_nhds (x := t)).sub hz
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
  · intro N
    rw [uniform_grid, max_eq_right ht.1, min_eq_right ht.2, sub_le_iff_le_add, ← add_div,
      le_div_iff₀ (by positivity)]
    exact (Nat.lt_floor_add_one _).le
  · intro N
    rw [uniform_grid, max_eq_right ht.1, min_eq_right ht.2, div_le_iff₀ (by positivity)]
    exact Nat.floor_le (mul_nonneg ht.1 (by positivity))

variable {n : ℕ} [NeZero n] {w : Fin n → Bool}

theorem word_softCut (hw : RankedLimit w) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun N => wordMark w (softCut a b) N - uniformMark (softCut a b) N) atTop (𝓝 0) :=
  marked_comparison hw (continuous_softCut a b) ha fun _ hx =>
    (softCut_one hab hx).trans (softCut_one hab ha.le).symm

theorem marked_interior (hw : RankedLimit w) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (wordMark w (atMost t)) atTop (𝓝 t) := by
  apply tendsto_order.mpr
  constructor
  · intro u hu
    obtain ⟨a,hlo,hat⟩ := exists_between (max_lt ht.1 hu)
    have ha : 0 < a := (le_max_left _ _).trans_lt hlo
    have hua : u < a := (le_max_right _ _).trans_lt hlo
    have he := (word_softCut hw ha hat).add (uniform_grid_limit ⟨ha.le,(hat.trans ht.2).le⟩)
    rw [zero_add] at he
    filter_upwards [he.eventually (lt_mem_nhds hua)] with N hN
    have hw' : wordMark w (softCut a t) N ≤ wordMark w (atMost t) N :=
      mean_mono fun _ => (softCut_bounds hat _).2
    have hu' : uniformMark (atMost a) N ≤ uniformMark (softCut a t) N :=
      mean_mono fun _ => (softCut_bounds hat _).1
    linarith
  · intro u hu
    obtain ⟨b,htb,hhi⟩ := exists_between (lt_min ht.2 hu)
    have hb : b < 1 := hhi.trans_le (min_le_left _ _)
    have hbu : b < u := hhi.trans_le (min_le_right _ _)
    have he := (word_softCut hw ht.1 htb).add (uniform_grid_limit ⟨(ht.1.trans htb).le,hb.le⟩)
    rw [zero_add] at he
    filter_upwards [he.eventually (gt_mem_nhds hbu)] with N hN
    have hw' : wordMark w (atMost t) N ≤ wordMark w (softCut t b) N :=
      mean_mono fun _ => (softCut_bounds htb _).1
    have hu' : uniformMark (softCut t b) N ≤ uniformMark (atMost b) N :=
      mean_mono fun _ => (softCut_bounds htb _).2
    linarith

/-- For any fixed positive word, the ranked-cycle limit alone implies the
full marked-cycle CDF limit, at every real threshold including both endpoints. -/
theorem marked_of_ranked (hw : RankedLimit w) (t : ℝ) :
    Tendsto (wordMark w (atMost t)) atTop (𝓝 (min 1 (max 0 t))) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [max_eq_left ht, min_eq_right zero_le_one]
    refine tendsto_const_nhds.congr (fun N => ?_)
    unfold wordMark atMost
    have he (W : Perm (Fin (N+1))) : ¬ localMass W 0 ≤ t :=
      not_le.mpr (ht.trans_lt (localMass_bounds W _).1)
    simp only [he,ite_false,mean_const]
  rw [max_eq_right ht.le]
  rcases le_or_gt 1 t with h | h
  · rw [min_eq_left h]
    refine tendsto_const_nhds.congr (fun N => ?_)
    unfold wordMark atMost
    have he (W : Perm (Fin (N+1))) : localMass W 0 ≤ t :=
      (localMass_bounds W _).2.trans h
    simp only [he,ite_true,mean_const]
  rw [min_eq_right h.le]
  exact marked_interior hw ⟨ht,h⟩

end
end FerayNonpower
