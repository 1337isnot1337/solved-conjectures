import Conjectures.AckelsbergRichterStability.Basic
import Conjectures.AckelsbergRichterStability.Classes

/-!
# Densities of rotation sets

`rot h r θ d ρ` is the set of positive integers in the class `r` modulo `h` with phase at distance
at most `ρ` from `d`, and `cot h y θ e ρ` consists of all other classes together with such a set in
the class `y`.  For a phase `θ` of infinite order both have the expected natural densities.
-/

namespace AckelsbergRichterStability

open Finset Filter Topology
open scoped Pointwise

local notation "𝕋" => UnitAddCircle

/-- A rotation interval inside a residue class. -/
def rot (h r : ℕ) (θ d : 𝕋) (ρ : ℝ) : Set ℕ := {n | 1 ≤ n ∧ n % h = r ∧ ‖n • θ - d‖ ≤ ρ}

/-- All classes but one together with a rotation interval inside the remaining class. -/
def cot (h y : ℕ) (θ e : 𝕋) (ρ : ℝ) : Set ℕ := {n | 1 ≤ n ∧ (n % h = y → ‖n • θ - e‖ ≤ ρ)}

/-- The density changes little if the counts differ by a bounded amount. -/
theorem HasDensity.of_close {S T : Set ℕ} {d : ℝ} (hS : HasDensity S d) {c : ℝ}
    (h : ∀ M, |(cnt T M : ℝ) - cnt S M| ≤ c) : HasDensity T d := by
  have h1 : Tendsto (fun M : ℕ => c / M) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop c
  have h2 : Tendsto (fun M => dens T M - dens S M) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun M => ?_) h1
    rw [dens, dens, ← sub_div, Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (h M) (Nat.cast_nonneg _)
  have h3 := h2.add hS
  rw [zero_add] at h3
  exact h3.congr fun M => by ring

theorem cnt_eq_card {S : Set ℕ} {M : ℕ} {F : Finset ℕ}
    (h : ∀ n, (1 ≤ n ∧ n ≤ M) ∧ n ∈ S ↔ n ∈ F) : cnt S M = #F := by
  classical
  unfold cnt
  congr 1
  ext n
  rw [mem_filter, mem_Icc]
  exact h n

theorem cnt_sdiff {S T : Set ℕ} (h : S ⊆ T) (M : ℕ) : cnt (T \ S) M + cnt S M = cnt T M := by
  classical
  have h1 := card_filter_add_card_filter_not (s := (Icc 1 M).filter fun n => n ∈ T)
    (fun n => n ∈ S)
  rw [filter_filter, filter_filter] at h1
  rw [cnt_eq_card (S := S) (F := (Icc 1 M).filter fun n => n ∈ T ∧ n ∈ S) fun n => by
      rw [mem_filter, mem_Icc]; exact ⟨fun h' => ⟨h'.1, h h'.2, h'.2⟩, fun h' => ⟨h'.1, h'.2.2⟩⟩,
    cnt_eq_card (S := T \ S) (F := (Icc 1 M).filter fun n => n ∈ T ∧ n ∉ S) fun n => by
      rw [mem_filter, mem_Icc]; rfl, add_comm]
  exact h1

theorem HasDensity.sdiff {S T : Set ℕ} {s t : ℝ} (hT : HasDensity T t) (hS : HasDensity S s)
    (h : S ⊆ T) : HasDensity (T \ S) (t - s) := by
  refine (Tendsto.sub hT hS).congr fun M => ?_
  have h1 : (cnt (T \ S) M : ℝ) + cnt S M = cnt T M := by exact_mod_cast cnt_sdiff h M
  rw [dens, dens, dens, ← h1]; ring

theorem HasDensity.le {S T : Set ℕ} {s t : ℝ} (hS : HasDensity S s) (hT : HasDensity T t)
    (h : S ⊆ T) : s ≤ t :=
  le_of_tendsto_of_tendsto' hS hT fun M => div_le_div_of_nonneg_right
    (Nat.cast_le.2 (cnt_mono h M)) (Nat.cast_nonneg _)

theorem HasDensity.union {S T : Set ℕ} {s t : ℝ} (hS : HasDensity S s) (hT : HasDensity T t)
    (h : Disjoint S T) : HasDensity (S ∪ T) (s + t) := by
  refine (Tendsto.add hS hT).congr fun M => ?_
  have h1 := cnt_sdiff (Set.subset_union_right (s := S) (t := T)) M
  rw [Set.union_sdiff_right, h.sdiff_eq_left] at h1
  have h2 : (cnt S M : ℝ) + cnt T M = cnt (S ∪ T) M := by exact_mod_cast h1
  rw [dens, dens, dens, ← h2]; ring

/-- The residue classes have the expected density. -/
theorem density_class {h r : ℕ} (hr : r < h) : HasDensity {n | n % h = r} (1 / h) := by
  classical
  have hhR : (0 : ℝ) < h := Nat.cast_pos.2 (by omega)
  have h1 : Tendsto (fun M : ℕ => 1 / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop 1
  have h2 : Tendsto (fun M => dens {n | n % h = r} M - 1 / h) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_gt_atTop 0] with M hM
    have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
    have h3 := card_cls (a := 1) (b := M + 1) hr (by omega)
    have h4 : cnt {n | n % h = r} M = #(cls 1 (M + 1) h r) := cnt_eq_card fun n => by
      rw [mem_cls, Nat.lt_succ_iff]; rfl
    rw [← h4] at h3
    push_cast at h3
    rw [add_sub_cancel_right] at h3
    have h5 : dens {n | n % h = r} M - 1 / h = (cnt {n | n % h = r} M - M / h) / M := by
      rw [dens]; field_simp
    rw [h5, Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hM'.le
  have h3 := h2.add_const (1 / (h : ℝ))
  rw [zero_add] at h3
  exact h3.congr fun M => by ring

variable {h r y : ℕ} {θ : 𝕋}

theorem equi_single (hθ : ¬ IsOfFinAddOrder θ) (hr : r < h) :
    EquiAlong atTop (fun M => cls 1 (M + 1) h r) fun _ : ℕ => θ := by
  refine equi_interval hr (Eventually.of_forall fun M => by omega) fun k hk => ?_
  have h1 : 0 < ‖(k * h) • θ‖ := norm_pos_iff.2 fun h0 =>
    hθ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨k * h, Nat.mul_pos hk (by omega), h0⟩)
  refine (tendsto_natCast_atTop_atTop.atTop_mul_const h1).congr fun M => ?_
  push_cast; ring

theorem density_rot (hθ : ¬ IsOfFinAddOrder θ) (hr : r < h) (d : 𝕋) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1 / 2) : HasDensity (rot h r θ d ρ) (2 * ρ / h) := by
  classical
  have h2 := ((equi_single hθ hr).arc d h0 h1).mul (density_class hr)
  rw [mul_one_div] at h2
  refine h2.congr fun M => ?_
  have h4 : cnt {n | n % h = r} M = #(cls 1 (M + 1) h r) := cnt_eq_card fun n => by
    rw [mem_cls, Nat.lt_succ_iff]; rfl
  have h5 : cnt (rot h r θ d ρ) M = #((cls 1 (M + 1) h r).filter fun t => ‖t • θ - d‖ ≤ ρ) := cnt_eq_card fun n => by
    rw [mem_filter, mem_cls, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨⟨h.1, h.2.2.1⟩, h.2.2.2⟩, fun h => ⟨h.1.1, h.1.1.1, h.1.2, h.2⟩⟩
  rw [dens, dens, h4, h5]
  rcases Nat.eq_zero_or_pos #(cls 1 (M + 1) h r) with h6 | h6
  · have h7 : #((cls 1 (M + 1) h r).filter fun t => ‖t • θ - d‖ ≤ ρ) = 0 :=
      Nat.le_zero.1 ((card_filter_le _ _).trans_eq h6)
    rw [h6, h7]; simp
  · have h7 : (#(cls 1 (M + 1) h r) : ℝ) ≠ 0 := by exact_mod_cast h6.ne'
    field_simp

theorem density_univ : HasDensity {n | 1 ≤ n} 1 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have h1 : cnt {n | 1 ≤ n} M = M := by
    rw [cnt_eq_card (F := Icc 1 M) fun n => by rw [mem_Icc]; exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩,
      Nat.card_Icc, Nat.add_sub_cancel]
  rw [dens, h1, div_self]; exact_mod_cast hM.ne'

theorem density_other (hy : y < h) : HasDensity {n | 1 ≤ n ∧ n % h ≠ y} (1 - 1 / h) := by
  have h1 : HasDensity {n | 1 ≤ n ∧ n % h = y} (1 / h) := by
    refine (density_class hy).of_close (c := 0) fun M => ?_
    have : cnt {n | 1 ≤ n ∧ n % h = y} M = cnt {n | n % h = y} M := by
      rw [cnt_eq_card (F := (Icc 1 M).filter fun n => n % h = y) fun n => by
          rw [mem_filter, mem_Icc]
          exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.1, h.2⟩⟩,
        cnt_eq_card (F := (Icc 1 M).filter fun n => n % h = y) fun n => by
          rw [mem_filter, mem_Icc]; rfl]
    rw [this, sub_self, abs_zero]
  have h2 := density_univ.sdiff h1 fun n hn => hn.1
  have h3 : {n | 1 ≤ n} \ {n | 1 ≤ n ∧ n % h = y} = {n | 1 ≤ n ∧ n % h ≠ y} := by
    ext n; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]; tauto
  rwa [h3] at h2

theorem density_cot (hθ : ¬ IsOfFinAddOrder θ) (hy : y < h) (e : 𝕋) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1 / 2) : HasDensity (cot h y θ e ρ) (1 - 1 / h + 2 * ρ / h) := by
  have h2 := (density_other hy).union (density_rot hθ hy e h0 h1) (Set.disjoint_left.2 fun n h h' =>
    h.2 h'.2.1)
  have h3 : {n | 1 ≤ n ∧ n % h ≠ y} ∪ rot h y θ e ρ = cot h y θ e ρ := by
    ext n; simp only [Set.mem_union, Set.mem_ofPred_eq, rot, cot]; tauto
  rwa [h3] at h2

/-- Every arc contains phases of arbitrarily large elements of a class. -/
theorem exists_phase (hθ : ¬ IsOfFinAddOrder θ) (hr : r < h) (c : 𝕋) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ n, 1 ≤ n ∧ n % h = r ∧ ‖n • θ - c‖ ≤ ρ := by
  by_contra! hcon
  have hhR : (0 : ℝ) < h := Nat.cast_pos.2 (by omega)
  have h1 := density_rot hθ hr c (ρ := min ρ (1 / 2)) (by positivity) (min_le_right _ _)
  have h2 : HasDensity (rot h r θ c (min ρ (1 / 2))) 0 := by
    refine tendsto_const_nhds.congr fun M => ?_
    have : cnt (rot h r θ c (min ρ (1 / 2))) M = 0 := by
      classical
      unfold cnt
      rw [card_eq_zero, filter_eq_empty_iff]
      intro n _ hn
      exact (hcon n hn.1 hn.2.1).not_ge (hn.2.2.trans (min_le_left _ _))
    rw [dens, this, Nat.cast_zero, zero_div]
  have h3 := tendsto_nhds_unique h1 h2
  have : 0 < 2 * min ρ (1 / 2) / (h : ℝ) := by positivity
  linarith

end AckelsbergRichterStability
