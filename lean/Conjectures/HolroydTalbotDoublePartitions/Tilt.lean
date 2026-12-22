import Conjectures.HolroydTalbotDoublePartitions.Cyclic

/-!
# Tilting trace sizes

A decreasing weight on the trace size can only lower the ratio between an intersecting up-set
and a star. The proof works in each cyclic order and averages.
-/

set_option linter.unusedSectionVars false

namespace HolroydTalbotDoublePartitions

open Finset

/-- Completions of a `t`-set to an `R`-set by `2R - s` dummy points. -/
def comp (s R t : ℕ) : ℝ := if t ≤ R then ((2 * R - s).choose (R - t) : ℝ) else 0

/-- Number of `t`-sets of an `s`-set through a given point. -/
def cc (s t : ℕ) : ℝ := if t = 0 then 0 else ((s - 1).choose (t - 1) : ℝ)

theorem comp_nonneg (s R t : ℕ) : 0 ≤ comp s R t := by unfold comp; split_ifs <;> positivity

theorem cc_nonneg (s t : ℕ) : 0 ≤ cc s t := by unfold cc; split_ifs <;> positivity

theorem mul_cc {s : ℕ} (hs : 0 < s) (t : ℕ) : (s : ℝ) * cc s t = s.choose t * t := by
  unfold cc
  rcases t with _ | t
  · simp
  · obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
    have := Nat.add_one_mul_choose_eq n t
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    exact_mod_cast this

/-- Combined weight of the trace size `t`. -/
def wt (s R t : ℕ) : ℝ := (s.choose t : ℝ) * comp s R t

theorem wt_nonneg (s R t : ℕ) : 0 ≤ wt s R t := mul_nonneg (by positivity) (comp_nonneg s R t)

theorem wt_symm {s R t : ℕ} (hR : s ≤ 2 * R) (ht : t ≤ s) : wt s R (s - t) = wt s R t := by
  unfold wt comp
  rw [Nat.choose_symm ht]
  congr 1
  split_ifs with h1 h2 h2
  · have : R - (s - t) = (2 * R - s) - (R - t) := by omega
    rw [this, Nat.choose_symm (by omega)]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  · rfl

theorem wt_pos {s R t : ℕ} (h1 : t ≤ s) (h2 : t ≤ R) (h3 : s ≤ R + t) : 0 < wt s R t := by
  unfold wt comp
  rw [ite_eq_left h2]
  have a := Nat.choose_pos h1
  have b : 0 < (2 * R - s).choose (R - t) := Nat.choose_pos (by omega)
  positivity

theorem sum_wt_id_pos {s R : ℕ} (hs : 0 < s) (hR : s ≤ 2 * R) :
    0 < ∑ t ∈ range (s + 1), wt s R t * t := by
  refine sum_pos' (fun t _ => mul_nonneg (wt_nonneg s R t) (by positivity)) ?_
  refine ⟨min R s, mem_range.2 (by omega), mul_pos (wt_pos (by omega) (by omega) (by omega)) ?_⟩
  have : 0 < min R s := by omega
  exact_mod_cast this

theorem two_sum_reflect {s R : ℕ} (hR : s ≤ 2 * R) (g : ℕ → ℝ) :
    2 * ∑ t ∈ range (s + 1), wt s R t * g t =
      ∑ t ∈ range (s + 1), wt s R t * (g t + g (s - t)) := by
  have h : ∑ t ∈ range (s + 1), wt s R t * g t =
      ∑ t ∈ range (s + 1), wt s R t * g (s - t) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun t ht => ?_
    have ht' : t ≤ s := Nat.lt_succ_iff.1 (mem_range.1 ht)
    rw [Nat.add_sub_cancel, wt_symm hR ht']
  simp only [mul_add, sum_add_distrib]
  rw [← h]; ring

theorem two_sum_wt_id {s R : ℕ} (hR : s ≤ 2 * R) :
    2 * ∑ t ∈ range (s + 1), wt s R t * t = s * ∑ t ∈ range (s + 1), wt s R t := by
  rw [two_sum_reflect hR (fun t => (t : ℝ)), mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [Nat.cast_sub (Nat.lt_succ_iff.1 (mem_range.1 ht))]
  ring

theorem sum_wt {s R : ℕ} (hR : s ≤ 2 * R) :
    ∑ t ∈ range (s + 1), wt s R t = (2 * R).choose R := by
  have h := Nat.add_choose_eq s (2 * R - s) R
  rw [show s + (2 * R - s) = 2 * R by omega, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => s.choose i * (2 * R - s).choose j)] at h
  rw [h]
  push_cast
  have e1 : ∀ n, s ≤ n → R ≤ n → ∑ t ∈ range (s + 1), wt s R t = ∑ t ∈ range (n + 1), wt s R t := by
    intro n hn _
    refine sum_subset (range_subset_range.2 (by omega)) fun t _ ht => ?_
    rw [mem_range, not_lt] at ht
    unfold wt; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have e2 : ∑ t ∈ range (R + 1), wt s R t = ∑ t ∈ range (s + R + 1), wt s R t := by
    refine sum_subset (range_subset_range.2 (by omega)) fun t _ ht => ?_
    rw [mem_range, not_lt] at ht
    unfold wt comp; rw [ite_eq_right (by omega)]; simp
  rw [e1 (s + R) (by omega) (by omega), ← e2]
  refine sum_congr rfl fun t ht => ?_
  unfold wt comp
  rw [ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 ht))]

/-- Total star weight: half of all `R`-sets of `2R` points. -/
theorem two_sum_comp_cc {s R : ℕ} (hs : 0 < s) (hR : s ≤ 2 * R) :
    2 * ∑ t ∈ range (s + 1), comp s R t * cc s t = (2 * R).choose R := by
  have h1 : (s : ℝ) * ∑ t ∈ range (s + 1), comp s R t * cc s t =
      ∑ t ∈ range (s + 1), wt s R t * t := by
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_left_comm, mul_cc hs]; unfold wt; ring
  have h2 := two_sum_wt_id (s := s) hR
  rw [← h1, sum_wt hR] at h2
  have hs' : (s : ℝ) ≠ 0 := by positivity
  refine mul_left_cancel₀ hs' ?_
  rw [← h2]; ring

section Order

variable {s : ℕ} [NeZero s] {α : Type*} [Fintype α] [DecidableEq α]
variable {A : Finset α → Prop} (hA : ∀ T T', A T → A T' → (T ∩ T').Nonempty)
  (hup : ∀ T T', A T → T ⊆ T' → A T') {R : ℕ} (hR : s ≤ 2 * R)

/-- The number of windows of each length, as a real number. -/
noncomputable def hh (A : Finset α → Prop) (σ : ZMod s ≃ α) (t : ℕ) : ℝ := (starts A σ t).card

include hA hR in
theorem order_total (σ : ZMod s ≃ α) :
    ∑ t ∈ range (s + 1), wt s R t * hh A σ t ≤ ∑ t ∈ range (s + 1), wt s R t * t := by
  have h1 := two_sum_reflect hR (hh A σ)
  have h2 := two_sum_wt_id (s := s) hR
  have h3 : ∑ t ∈ range (s + 1), wt s R t * (hh A σ t + hh A σ (s - t)) ≤
      s * ∑ t ∈ range (s + 1), wt s R t := by
    rw [mul_sum]
    refine sum_le_sum fun t ht => ?_
    rw [mul_comm (s : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg s R t)
    have := starts_compl hA σ (Nat.lt_succ_iff.1 (mem_range.1 ht))
    unfold hh; exact_mod_cast this
  linarith

include hup in
theorem good_succ (σ : ZMod s ≃ α) {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) {t : ℕ} (ht : 0 < t)
    (hts : t + 1 ≤ s) (h : r * t ≤ hh A σ t) : r * (t + 1 : ℕ) ≤ hh A σ (t + 1) := by
  have hpos : 0 < (starts A σ t).card := by
    have h2 : (0 : ℝ) < hh A σ t := lt_of_lt_of_le (by positivity) h
    unfold hh at h2; exact_mod_cast h2
  have h3 := starts_succ hup σ t hpos
  have h4 : min (s : ℝ) (hh A σ t + 1) ≤ hh A σ (t + 1) := by
    unfold hh; exact_mod_cast h3
  refine le_trans (le_min ?_ ?_) h4
  · have : ((t + 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast hts
    have h5 : (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  · push_cast; linarith

include hup in
theorem good_mono (σ : ZMod s ≃ α) {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) {t t' : ℕ} (ht : 0 < t)
    (htt : t ≤ t') (hts : t' ≤ s) (h : r * t ≤ hh A σ t) : r * t' ≤ hh A σ t' := by
  induction t', htt using Nat.le_induction with
  | base => exact h
  | succ n hn ih => exact good_succ hup σ h0 h1 (by omega) hts (ih (by omega))

include hA in
theorem hh_zero (σ : ZMod s ≃ α) : hh A σ 0 = 0 := by
  unfold hh; rw [starts_zero hA]; simp

include hA hup hR in
theorem order_tilt (σ : ZMod s ≃ α) (f : ℕ → ℝ) (hf0 : ∀ t, 0 ≤ f t) (hf : Antitone f) :
    (∑ t ∈ range (s + 1), wt s R t * (f t * hh A σ t)) * (∑ t ∈ range (s + 1), wt s R t * t) ≤
      (∑ t ∈ range (s + 1), wt s R t * hh A σ t) *
        ∑ t ∈ range (s + 1), wt s R t * (f t * t) := by
  have hs : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have hT := sum_wt_id_pos hs hR
  have hle := order_total hA hR σ
  set T := ∑ t ∈ range (s + 1), wt s R t * (t : ℝ)
  set H := ∑ t ∈ range (s + 1), wt s R t * hh A σ t with hH
  have hh0 : ∀ t, 0 ≤ hh A σ t := fun t => by unfold hh; positivity
  have hH0 : 0 ≤ H := sum_nonneg fun t _ => mul_nonneg (wt_nonneg s R t) (hh0 t)
  rcases hH0.eq_or_lt with h0 | h0
  · have h1 : ∀ t ∈ range (s + 1), wt s R t * hh A σ t = 0 :=
      (sum_eq_zero_iff_of_nonneg fun t _ => mul_nonneg (wt_nonneg s R t) (hh0 t)).1 h0.symm
    rw [← h0, zero_mul, sum_eq_zero, zero_mul]
    intro t ht
    rw [mul_left_comm, h1 t ht, mul_zero]
  · set r := H / T
    have hr0 : 0 < r := div_pos h0 hT
    have hr1 : r ≤ 1 := (div_le_one hT).2 hle
    have hrT : r * T = H := div_mul_cancel₀ _ hT.ne'
    have hz : ∑ t ∈ range (s + 1), wt s R t * (hh A σ t - r * t) = 0 := by
      have : ∑ t ∈ range (s + 1), wt s R t * (hh A σ t - r * t) = H - r * T := by
        rw [hH, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun t _ => by ring
      rw [this, hrT, sub_self]
    have key : ∑ t ∈ range (s + 1), wt s R t * (f t * (hh A σ t - r * t)) ≤ 0 := by
      classical
      by_cases hex : ∃ t, 0 < t ∧ t ≤ s ∧ r * t ≤ hh A σ t
      · set τ := Nat.find hex
        obtain ⟨p1, p2, p3⟩ := Nat.find_spec hex
        have : ∑ t ∈ range (s + 1), wt s R t * (f t * (hh A σ t - r * t)) ≤
            f τ * ∑ t ∈ range (s + 1), wt s R t * (hh A σ t - r * t) := by
          rw [mul_sum]
          refine sum_le_sum fun t ht => ?_
          have ht' : t ≤ s := Nat.lt_succ_iff.1 (mem_range.1 ht)
          rw [mul_left_comm (f τ)]
          refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg s R t)
          rcases lt_or_ge t τ with h | h
          · rcases Nat.eq_zero_or_pos t with rfl | hpos
            · rw [hh_zero hA]; simp
            · have h2 := Nat.find_min hex h
              push Not at h2
              have h3 := h2 hpos ht'
              have := hf h.le
              nlinarith
          · have h3 := good_mono hup σ hr0 hr1 p1 h ht' p3
            have := hf h
            nlinarith
        rwa [hz, mul_zero] at this
      · push Not at hex
        refine sum_nonpos fun t ht => mul_nonpos_of_nonneg_of_nonpos (wt_nonneg s R t) ?_
        have ht' : t ≤ s := Nat.lt_succ_iff.1 (mem_range.1 ht)
        refine mul_nonpos_of_nonneg_of_nonpos (hf0 t) ?_
        rcases Nat.eq_zero_or_pos t with rfl | hpos
        · rw [hh_zero hA]; simp
        · linarith [hex t hpos ht']
    have h1 : ∑ t ∈ range (s + 1), wt s R t * (f t * (hh A σ t - r * t)) =
        ∑ t ∈ range (s + 1), wt s R t * (f t * hh A σ t) -
          r * ∑ t ∈ range (s + 1), wt s R t * (f t * t) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun t _ => by ring
    rw [h1] at key
    rw [← hrT]
    nlinarith

include hA hup in
/-- Equality for the truncated weight forces each order to be empty or saturated. -/
theorem order_dichotomy (σ : ZMod s ≃ α) (h2R : 2 ≤ R) (hRs : R < s) (hs2 : s < 2 * R)
    (heq : (∑ t ∈ range (s + 1), wt s R t * ((if t < R then 1 else 0) * hh A σ t)) *
        (∑ t ∈ range (s + 1), wt s R t * t) =
      (∑ t ∈ range (s + 1), wt s R t * hh A σ t) *
        ∑ t ∈ range (s + 1), wt s R t * ((if t < R then 1 else 0) * t)) :
    ∑ t ∈ range (s + 1), wt s R t * hh A σ t = 0 ∨ (starts A σ (s - R)).card = s - R := by
  have hs : 0 < s := by omega
  have hR : s ≤ 2 * R := hs2.le
  have hT := sum_wt_id_pos hs hR
  have hle := order_total hA hR σ
  have hcompl := two_sum_reflect hR (hh A σ)
  have hid := two_sum_wt_id (s := s) hR
  set T := ∑ t ∈ range (s + 1), wt s R t * (t : ℝ) with hTdef
  set H := ∑ t ∈ range (s + 1), wt s R t * hh A σ t with hH
  have hh0 : ∀ t, 0 ≤ hh A σ t := fun t => by unfold hh; positivity
  have hH0 : 0 ≤ H := sum_nonneg fun t _ => mul_nonneg (wt_nonneg s R t) (hh0 t)
  rcases hH0.eq_or_lt with h0 | h0
  · left
    exact h0.symm
  set r := H / T with hr
  have hr0 : 0 < r := div_pos h0 hT
  have hr1 : r ≤ 1 := (div_le_one hT).2 hle
  have hrT : r * T = H := div_mul_cancel₀ _ hT.ne'
  have z1 : ∑ t ∈ range (s + 1), wt s R t * (hh A σ t - r * t) = 0 := by
    have : ∑ t ∈ range (s + 1), wt s R t * (hh A σ t - r * t) = H - r * T := by
      rw [hH, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun t _ => by ring
    rw [this, hrT, sub_self]
  have z2 : ∑ t ∈ range (s + 1), wt s R t * ((if t < R then 1 else 0) * (hh A σ t - r * t)) =
      0 := by
    have : ∑ t ∈ range (s + 1), wt s R t * ((if t < R then 1 else 0) * (hh A σ t - r * t)) =
        ∑ t ∈ range (s + 1), wt s R t * ((if t < R then 1 else 0) * hh A σ t) -
          r * ∑ t ∈ range (s + 1), wt s R t * ((if t < R then 1 else 0) * t) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun t _ => by ring
    rw [this]
    refine mul_right_cancel₀ hT.ne' ?_
    rw [sub_mul, heq, ← hrT]; ring
  have wR : 0 < wt s R R := wt_pos hRs.le le_rfl (by omega)
  have hRr : hh A σ R = r * R := by
    have h1 : wt s R R * (hh A σ R - r * R) = 0 := by
      have h2 := congrArg₂ (· - ·) z1 z2
      simp only [← sum_sub_distrib, sub_zero] at h2
      rw [sum_eq_single R] at h2
      · simpa using h2
      · intro t _ htR
        rcases lt_or_gt_of_ne htR with h | h
        · simp [h]
        · have : wt s R t = 0 := by unfold wt comp; rw [ite_eq_right (by omega)]; simp
          rw [this]; simp
      · intro h; exact absurd (mem_range.2 (by omega)) h
    have := (mul_eq_zero.1 h1).resolve_left wR.ne'
    linarith
  rcases hr1.eq_or_lt with h1 | h1
  · right
    have h1' : H = T := by rw [← hrT, h1, one_mul]
    have h3 : ∑ t ∈ range (s + 1), wt s R t * (s - (hh A σ t + hh A σ (s - t))) = 0 := by
      have : ∑ t ∈ range (s + 1), wt s R t * (s - (hh A σ t + hh A σ (s - t))) =
          s * ∑ t ∈ range (s + 1), wt s R t -
            ∑ t ∈ range (s + 1), wt s R t * (hh A σ t + hh A σ (s - t)) := by
        rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun t _ => by ring
      rw [this, ← hcompl, ← hid, h1', sub_self]
    have h4 := (sum_eq_zero_iff_of_nonneg (fun t ht => mul_nonneg (wt_nonneg s R t) (by
      have := starts_compl hA σ (Nat.lt_succ_iff.1 (mem_range.1 ht))
      unfold hh
      have h' : ((starts A σ t).card : ℝ) + (starts A σ (s - t)).card ≤ s := by exact_mod_cast this
      linarith))).1 h3 R (mem_range.2 (by omega))
    have h5 := (mul_eq_zero.1 h4).resolve_left wR.ne'
    rw [hRr, h1, one_mul] at h5
    have h6 : hh A σ (s - R) = (s - R : ℕ) := by
      rw [Nat.cast_sub hRs.le]; linarith
    unfold hh at h6; exact_mod_cast h6
  · exfalso
    have hRc : ((R - 1 : ℕ) : ℝ) = R - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have b1 : hh A σ (R - 1) < r * (R - 1 : ℕ) := by
      by_contra hcon
      push Not at hcon
      have hR1 : (0 : ℝ) < (R - 1 : ℕ) := by exact_mod_cast (by omega : 0 < R - 1)
      have hpos : 0 < (starts A σ (R - 1)).card := by
        have h2 : (0 : ℝ) < hh A σ (R - 1) := lt_of_lt_of_le (by positivity) hcon
        unfold hh at h2; exact_mod_cast h2
      have h3 := starts_succ hup σ (R - 1) hpos
      rw [show R - 1 + 1 = R by omega] at h3
      have h4 : min (s : ℝ) (hh A σ (R - 1) + 1) ≤ hh A σ R := by unfold hh; exact_mod_cast h3
      have hsR : (R : ℝ) < s := by exact_mod_cast hRs
      have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
      rw [hRr] at h4
      rcases min_le_iff.1 h4 with h5 | h5
      · nlinarith
      · rw [hRc] at hcon; nlinarith
    have b2 : ∀ t, 0 < t → t < R → hh A σ t < r * t := by
      intro t h2 h3
      by_contra hcon
      push Not at hcon
      exact absurd (good_mono hup σ hr0 hr1 h2 (by omega : t ≤ R - 1) (by omega) hcon)
        (not_le.2 b1)
    have b3 : ∑ t ∈ range (s + 1), wt s R t * ((if t < R then 1 else 0) * (hh A σ t - r * t)) <
        ∑ t ∈ range (s + 1), (0 : ℝ) := by
      refine sum_lt_sum (fun t _ => ?_) ⟨R - 1, mem_range.2 (by omega), ?_⟩
      · refine mul_nonpos_of_nonneg_of_nonpos (wt_nonneg s R t) ?_
        split_ifs with h
        · rcases Nat.eq_zero_or_pos t with rfl | hpos
          · rw [hh_zero hA]; simp
          · linarith [b2 t hpos h]
        · simp
      · refine mul_neg_of_pos_of_neg (wt_pos (by omega) (by omega) (by omega)) ?_
        rw [ite_eq_left (by omega)]; linarith
    rw [z2, sum_const_zero] at b3
    exact lt_irrefl _ b3

open Classical in
/-- Number of `t`-sets in the family. -/
noncomputable def acount (A : Finset α → Prop) (t : ℕ) : ℕ :=
  ((univ : Finset α).powersetCard t |>.filter A).card

/-- All positions of a window sweep every `t`-set equally often. -/
theorem sum_orders (A : Finset α → Prop) (hs : Fintype.card α = s) {t : ℕ} (hts : t ≤ s) :
    (∑ σ : ZMod s ≃ α, hh A σ t) * (s.choose t : ℝ) =
      s * Fintype.card (ZMod s ≃ α) * acount A t := by
  classical
  -- the number of orders carrying a fixed `t`-window to a fixed `t`-set
  have hcard : ∀ i : ZMod s, ∀ T T' : Finset α, T.card = t → T'.card = t →
      (univ.filter fun σ : ZMod s ≃ α => (win i t).map σ.toEmbedding = T).card =
      (univ.filter fun σ : ZMod s ≃ α => (win i t).map σ.toEmbedding = T').card := by
    intro i T T' hT hT'
    let e : {x // x ∈ T} ≃ {x // x ∈ T'} := Finset.equivOfCardEq (hT.trans hT'.symm)
    let g : Equiv.Perm α := e.extendSubtype
    have hg : T.map g.toEmbedding = T' := by
      refine eq_of_subset_of_card_le ?_ (by rw [card_map, hT, hT'])
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
      exact e.extendSubtype_mem x hx
    refine card_bij (fun σ _ => σ.trans g) ?_ ?_ ?_
    · intro σ h
      rw [mem_filter] at h ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [← hg, ← h.2, map_map]; rfl
    · intro σ _ σ' _ h
      ext x
      have := congrArg (fun f : ZMod s ≃ α => f x) h
      exact g.injective this
    · intro σ h
      rw [mem_filter] at h
      refine ⟨σ.trans g.symm, ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        have h2 : (win i t).map (σ.trans g.symm).toEmbedding =
            ((win i t).map σ.toEmbedding).map g.symm.toEmbedding := by rw [map_map]; rfl
        rw [h2, h.2, ← hg, map_map]
        ext x; simp
      · ext x; simp
  have hone : ∀ i : ZMod s,
      (univ.filter fun σ : ZMod s ≃ α => A ((win i t).map σ.toEmbedding)).card * s.choose t =
        Fintype.card (ZMod s ≃ α) * acount A t := by
    intro i
    have hm : ∀ B : Finset α → Prop,
        (univ.filter fun σ : ZMod s ≃ α => B ((win i t).map σ.toEmbedding)).card =
        ∑ T ∈ (univ : Finset α).powersetCard t with B T,
          (univ.filter fun σ : ZMod s ≃ α => (win i t).map σ.toEmbedding = T).card := by
      intro B
      rw [card_eq_sum_card_fiberwise (f := fun σ : ZMod s ≃ α => (win i t).map σ.toEmbedding)
        (t := (univ : Finset α).powersetCard t |>.filter B)]
      · refine sum_congr rfl fun T hT => ?_
        congr 1
        ext σ
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ (mem_filter.1 hT).2, h⟩⟩
      · intro σ hσ
        have := (mem_filter.1 (mem_coe.1 hσ)).2
        refine mem_coe.2 (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, this⟩)
        rw [card_map, card_win _ hts]
    obtain ⟨T₀, hT₀⟩ : ∃ T₀ : Finset α, T₀.card = t := by
      obtain ⟨T₀, -, h⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := t)
        (by rw [card_univ, hs]; exact hts)
      exact ⟨T₀, h⟩
    set N := (univ.filter fun σ : ZMod s ≃ α => (win i t).map σ.toEmbedding = T₀).card
    have c1 : ∀ B : Finset α → Prop,
        (univ.filter fun σ : ZMod s ≃ α => B ((win i t).map σ.toEmbedding)).card =
        ((univ : Finset α).powersetCard t |>.filter B).card * N := by
      intro B
      rw [hm B, sum_const_nat]
      intro T hT
      exact hcard i T T₀ (mem_powersetCard.1 (mem_filter.1 hT).1).2 hT₀
    have c2 := c1 fun _ => True
    simp only [filter_true, card_univ, card_powersetCard, hs] at c2
    rw [c1 A, c2]
    unfold acount
    ring
  have hsum : ∑ σ : ZMod s ≃ α, (starts A σ t).card =
      ∑ i : ZMod s, (univ.filter fun σ : ZMod s ≃ α => A ((win i t).map σ.toEmbedding)).card := by
    unfold starts
    simp only [card_filter]
    rw [sum_comm]
  have : (∑ σ : ZMod s ≃ α, (starts A σ t).card) * s.choose t =
      s * Fintype.card (ZMod s ≃ α) * acount A t := by
    rw [hsum, sum_mul, sum_congr rfl fun i _ => hone i, sum_const, card_univ, ZMod.card,
      smul_eq_mul, mul_assoc]
  unfold hh
  exact_mod_cast this

theorem sum_orders_wt (A : Finset α → Prop) (hs : Fintype.card α = s) (g : ℕ → ℝ) :
    ∑ σ : ZMod s ≃ α, ∑ t ∈ range (s + 1), wt s R t * (g t * hh A σ t) =
      s * Fintype.card (ZMod s ≃ α) *
        ∑ t ∈ range (s + 1), comp s R t * (g t * acount A t) := by
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have h := sum_orders A hs (Nat.lt_succ_iff.1 (mem_range.1 ht))
  rw [← mul_sum, ← mul_sum]
  unfold wt
  linear_combination (comp s R t * g t) * h

theorem sum_wt_star (g : ℕ → ℝ) :
    ∑ t ∈ range (s + 1), wt s R t * (g t * t) =
      s * ∑ t ∈ range (s + 1), comp s R t * (g t * cc s t) := by
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have := mul_cc (Nat.pos_of_ne_zero (NeZero.ne s)) t
  unfold wt
  linear_combination -(comp s R t * g t) * this

theorem orders_pos (hs : Fintype.card α = s) : (0 : ℝ) < s * Fintype.card (ZMod s ≃ α) := by
  have h1 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have : Nonempty (ZMod s ≃ α) := ⟨Fintype.equivOfCardEq (by rw [ZMod.card, hs])⟩
  have h2 : 0 < Fintype.card (ZMod s ≃ α) := Fintype.card_pos
  positivity

include hA hup hR in
/-- **Tilting.** A decreasing weight on the trace size lowers the ratio to the star count. -/
theorem tilt (hs : Fintype.card α = s) (f : ℕ → ℝ) (hf0 : ∀ t, 0 ≤ f t) (hf : Antitone f) :
    (∑ t ∈ range (s + 1), comp s R t * (f t * acount A t)) *
        (∑ t ∈ range (s + 1), comp s R t * cc s t) ≤
      (∑ t ∈ range (s + 1), comp s R t * acount A t) *
        ∑ t ∈ range (s + 1), comp s R t * (f t * cc s t) := by
  have h := sum_le_sum fun (σ : ZMod s ≃ α) (_ : σ ∈ univ) => order_tilt hA hup hR σ f hf0 hf
  rw [← sum_mul, ← sum_mul, sum_orders_wt A hs f] at h
  have e1 := sum_orders_wt (R := R) A hs (fun _ => 1)
  have e2 := sum_wt_star (s := s) (R := R) (fun _ => 1)
  simp only [one_mul] at e1 e2
  rw [e1, e2, sum_wt_star] at h
  have h1 : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
  have h2 := orders_pos (s := s) (α := α) hs
  refine le_of_mul_le_mul_left ?_ (mul_pos h2 h1)
  linarith

include hA hup in
/-- Equality in the truncated comparison makes every order empty or saturated at the
complementary size. -/
theorem tilt_dichotomy (hs : Fintype.card α = s) (h2R : 2 ≤ R) (hRs : R < s) (hs2 : s < 2 * R)
    (heq : (∑ t ∈ range (s + 1), comp s R t * ((if t < R then 1 else 0) * acount A t)) *
        (∑ t ∈ range (s + 1), comp s R t * cc s t) =
      (∑ t ∈ range (s + 1), comp s R t * acount A t) *
        ∑ t ∈ range (s + 1), comp s R t * ((if t < R then 1 else 0) * cc s t))
    (σ : ZMod s ≃ α) :
    ∑ t ∈ range (s + 1), wt s R t * hh A σ t = 0 ∨ (starts A σ (s - R)).card = s - R := by
  have hf : Antitone fun t : ℕ => if t < R then (1 : ℝ) else 0 := by
    intro a b hab
    dsimp only
    split_ifs <;> first | omega | norm_num
  have hle : ∀ σ ∈ (univ : Finset (ZMod s ≃ α)), _ := fun σ _ =>
    order_tilt hA hup hs2.le σ (fun t => if t < R then 1 else 0)
      (fun t => by split_ifs <;> norm_num) hf
  have e1 := sum_orders_wt (R := R) A hs (fun _ => 1)
  have e2 := sum_wt_star (s := s) (R := R) (fun _ => 1)
  simp only [one_mul] at e1 e2
  refine order_dichotomy hA hup σ h2R hRs hs2 ((sum_eq_sum_iff_of_le hle).1 ?_ σ (mem_univ _))
  rw [← sum_mul, ← sum_mul, sum_orders_wt A hs, e1, e2, sum_wt_star]
  linear_combination (s * Fintype.card (ZMod s ≃ α) * s : ℝ) * heq

theorem starts_eq_zero_of_sum {σ : ZMod s ≃ α} (hRs : R < s) (hs2 : s < 2 * R)
    (h : ∑ t ∈ range (s + 1), wt s R t * hh A σ t = 0) : (starts A σ (s - R)).card = 0 := by
  have hh0 : ∀ t, 0 ≤ hh A σ t := fun t => by unfold hh; positivity
  have h1 := (sum_eq_zero_iff_of_nonneg fun t _ => mul_nonneg (wt_nonneg s R t) (hh0 t)).1 h
  have h2 := h1 (s - R) (mem_range.2 (by omega))
  have h3 := (mul_eq_zero.1 h2).resolve_left (wt_pos (by omega) (by omega) (by omega)).ne'
  unfold hh at h3; exact_mod_cast h3

include hA in
/-- Extremal size below half forces every order to be saturated. -/
theorem saturated_of_card (hs : Fintype.card α = s) {t : ℕ} (hts : 2 * t ≤ s) (ht : 0 < t)
    (hc : (acount A t : ℝ) = cc s t) (σ : ZMod s ≃ α) : (starts A σ t).card = t := by
  have hle : ∀ σ ∈ (univ : Finset (ZMod s ≃ α)), hh A σ t ≤ t := fun σ _ => by
    unfold hh; exact_mod_cast card_starts_le_of_two_mul hA σ hts
  have h1 := sum_orders A hs (t := t) (by omega)
  have h2 := mul_cc (Nat.pos_of_ne_zero (NeZero.ne s)) t
  have h3 : (0 : ℝ) < s.choose t := by exact_mod_cast Nat.choose_pos (by omega)
  have h4 : ∑ σ : ZMod s ≃ α, hh A σ t = ∑ _σ : ZMod s ≃ α, (t : ℝ) := by
    refine mul_right_cancel₀ h3.ne' ?_
    rw [h1, hc, sum_const, card_univ, nsmul_eq_mul]
    linear_combination (Fintype.card (ZMod s ≃ α) : ℝ) * h2
  have h5 := (sum_eq_sum_iff_of_le hle).1 h4 σ (mem_univ _)
  unfold hh at h5; exact_mod_cast h5

end Order

end HolroydTalbotDoublePartitions
