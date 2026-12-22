import Conjectures.BellSkandera.Cascade
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Bell–Skandera: a discrete approximation to the binomial shadow bound

Write `rb y p` for the binomial coefficient `C(y, p)` with real top argument. `Approx p l` says:
if `m = C(y, p)` with `y ≥ p` real, then any `n` with `(p + 1) n ≤ m (y - p - l)` satisfies
`minShadow (p + 1) n ≤ m` (with a bound on the ground set needed for the induction). The
theorem of Shing and Xie (Theorem 3.1 of their paper) is the case `l = 1`. The proof here is
different and gives weaker constants for `p ≥ 4`, which are enough for the cell check:

* `approx_cascade`: `l = (a + 2) / (p + 1)` when `a ≤ y ≤ a + 1`, `a` an integer, from the cascade bound and a chord estimate;
* `approx_two`, `approx_quarter`: `l = (p + 1) / 4` for `p ≥ 2`;
* `approx_const`: `l = 2` for `p ≥ 6`.
-/

namespace BellSkandera

open Finset

/-- The binomial coefficient `C(y, p)` with real top argument. -/
noncomputable def rb (y : ℝ) (p : ℕ) : ℝ := ∏ i ∈ range p, (y - i) / (i + 1)

lemma rb_succ (y : ℝ) (p : ℕ) : rb y (p + 1) = rb y p * (y - p) / (p + 1) := by
  rw [rb, prod_range_succ, ← rb]; ring

lemma rb_succ_mul (y : ℝ) (p : ℕ) : rb y (p + 1) * (p + 1) = rb y p * (y - p) := by
  rw [rb_succ]; field_simp

lemma rb_one (y : ℝ) : rb y 1 = y := by simp [rb]

lemma rb_nat (n p : ℕ) : rb n p = n.choose p := by
  induction p with
  | zero => simp [rb]
  | succ p ih =>
    have h1 : rb n (p + 1) * (p + 1) = ((n.choose (p + 1) : ℕ) : ℝ) * (p + 1) := by
      rw [rb_succ_mul, ih]
      rcases le_or_gt p n with h | h
      · have := Nat.choose_succ_right_eq n p
        have h2 : ((n.choose (p + 1) * (p + 1) : ℕ) : ℝ) = ((n.choose p * (n - p) : ℕ) : ℝ) := by
          rw [this]
        push_cast [Nat.cast_sub h] at h2
        linarith
      · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
    have : (0 : ℝ) < p + 1 := by positivity
    exact mul_right_cancel₀ this.ne' h1

/-- Shifting both arguments. -/
lemma rb_shift (y : ℝ) (p : ℕ) : rb (y + 1) (p + 1) * (p + 1) = rb y p * (y + 1) := by
  induction p with
  | zero => simp [rb]
  | succ p ih =>
    have h1 := rb_succ_mul (y + 1) (p + 1)
    have h2 := rb_succ_mul y p
    have hp : (0 : ℝ) < p + 1 := by positivity
    push_cast at h1 ⊢
    apply mul_right_cancel₀ hp.ne'
    rw [h1]
    linear_combination (y - p) * ih - (y + 1) * h2

lemma rb_pos {y : ℝ} {p : ℕ} (hy : (p : ℝ) ≤ y) : 0 < rb y p := by
  refine prod_pos fun i hi => ?_
  have : (i : ℝ) + 1 ≤ p := by exact_mod_cast mem_range.1 hi
  apply div_pos <;> first | positivity | linarith

/-- Lower bound for the growth of `C(·, p)`. -/
lemma rb_growth {y a : ℝ} {p : ℕ} (hy : (p : ℝ) ≤ y) (hya : y ≤ a) :
    rb y p * (1 + (a - y) * ∑ j ∈ range p, 1 / (a - j)) ≤ rb a p := by
  induction p with
  | zero => simp [rb]
  | succ p ih =>
    push_cast at hy
    have hih := ih (by linarith)
    have hr := rb_pos (show (p : ℝ) ≤ y by linarith)
    have hS : 0 ≤ ∑ j ∈ range p, 1 / (a - j) := by
      refine sum_nonneg fun j hj => ?_
      have : (j : ℝ) + 1 ≤ p := by exact_mod_cast mem_range.1 hj
      apply div_nonneg <;> linarith
    rw [sum_range_succ, rb_succ, rb_succ, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    set S := ∑ j ∈ range p, 1 / (a - j)
    have hap : 0 < a - p := by linarith
    have hyp : 0 ≤ y - p := by linarith
    have hay : 0 ≤ a - y := by linarith
    have h1 : (y - p) * (1 / (a - p)) ≤ 1 := by
      rw [mul_one_div, div_le_one hap]; linarith
    have h2 : (y - p) * (1 + (a - y) * (S + 1 / (a - p))) ≤ (1 + (a - y) * S) * (a - p) := by
      have := mul_le_mul_of_nonneg_left h1 hay
      have h3 := mul_nonneg hay (mul_nonneg hay hS)
      nlinarith
    calc rb y p * (y - p) * (1 + (a - y) * (S + 1 / (a - p)))
        = rb y p * ((y - p) * (1 + (a - y) * (S + 1 / (a - p)))) := by ring
      _ ≤ rb y p * ((1 + (a - y) * S) * (a - p)) := mul_le_mul_of_nonneg_left h2 hr.le
      _ = rb y p * (1 + (a - y) * S) * (a - p) := by ring
      _ ≤ rb a p * (a - p) := mul_le_mul_of_nonneg_right hih hap.le

lemma rb_mono {y a : ℝ} {p : ℕ} (hy : (p : ℝ) ≤ y) (hya : y ≤ a) : rb y p ≤ rb a p := by
  refine prod_le_prod₀ (fun i hi => ?_) fun i hi => ?_
  · have : (i : ℝ) + 1 ≤ p := by exact_mod_cast mem_range.1 hi
    apply div_nonneg <;> first | positivity | linarith
  · apply div_le_div_of_nonneg_right _ (by positivity); linarith

lemma rb_strictMono {y a : ℝ} {p : ℕ} (hp : 1 ≤ p) (hy : (p : ℝ) ≤ y) (hya : y < a) :
    rb y p < rb a p := by
  refine lt_of_lt_of_le ?_ (rb_growth hy hya.le)
  have hS : 0 < ∑ j ∈ range p, 1 / (a - j) := by
    refine sum_pos (fun j hj => ?_) ⟨0, mem_range.2 hp⟩
    have : (j : ℝ) + 1 ≤ p := by exact_mod_cast mem_range.1 hj
    apply div_pos <;> linarith
  have := mul_pos (rb_pos hy) (mul_pos (sub_pos.2 hya) hS)
  linarith

/-- The chord estimate: `C(a + t, p) ≥ C(a, p) (a + 1) / (a + 1 - p t)` for `0 ≤ t ≤ 1`. -/
lemma rb_chord {a t : ℝ} {p : ℕ} (hp : (p : ℝ) ≤ a) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (a + 1) * rb a p ≤ rb (a + t) p * (a + 1 - p * t) := by
  induction p with
  | zero => simp [rb]
  | succ p ih =>
    push_cast at hp ⊢
    have hih := ih (by linarith)
    have hr := rb_pos (show (p : ℝ) ≤ a + t by linarith)
    rw [rb_succ, rb_succ, mul_div_assoc', div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hk : (a - p) * (a + 1 - p * t) ≤ (a + t - p) * (a + 1 - (p + 1) * t) := by
      have : 0 ≤ t * ((p + 1) * (1 - t)) := mul_nonneg h0 (mul_nonneg (by positivity) (by linarith))
      nlinarith
    calc (a + 1) * (rb a p * (a - p)) = (a + 1) * rb a p * (a - p) := by ring
      _ ≤ rb (a + t) p * (a + 1 - p * t) * (a - p) :=
          mul_le_mul_of_nonneg_right hih (by linarith)
      _ = rb (a + t) p * ((a - p) * (a + 1 - p * t)) := by ring
      _ ≤ rb (a + t) p * ((a + t - p) * (a + 1 - (p + 1) * t)) := mul_le_mul_of_nonneg_left hk hr.le
      _ = _ := by ring

lemma continuous_rb (p : ℕ) : Continuous fun y => rb y p := by
  unfold rb; fun_prop

lemma exists_rb_eq {a p m : ℕ} (h1 : a.choose p ≤ m) (h2 : m ≤ (a + 1).choose p) :
    ∃ y : ℝ, (a : ℝ) ≤ y ∧ y ≤ a + 1 ∧ rb y p = m := by
  have h := intermediate_value_Icc (show (a : ℝ) ≤ a + 1 by linarith)
    (continuous_rb p).continuousOn
  have hm : (m : ℝ) ∈ Set.Icc (rb a p) (rb (a + 1) p) := by
    rw [show (a : ℝ) + 1 = ((a + 1 : ℕ) : ℝ) by push_cast; ring, rb_nat, rb_nat]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  obtain ⟨y, hy, hy2⟩ := h hm
  exact ⟨y, hy.1, hy.2, hy2⟩

/-- Every `m ≥ 1` lies between two consecutive binomial coefficients `C(a, p)`, `C(a + 1, p)`
with `a ≥ p`. If `m ≤ C(b, p)` with `b > p`, then `a < b`. -/
lemma exists_choose_bracket {p m : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) :
    ∃ a, p ≤ a ∧ a.choose p ≤ m ∧ m ≤ (a + 1).choose p ∧
      ∀ b, p < b → m ≤ b.choose p → a < b := by
  have hex : ∃ a, p ≤ a ∧ m ≤ (a + 1).choose p :=
    ⟨m + p, by omega, (le_choose_add m p hp).trans (Nat.choose_le_choose p (by omega))⟩
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, (Nat.find_spec hex).2, ?_⟩
  · by_cases h : Nat.find hex = p
    · rw [h, Nat.choose_self]; exact hm
    · have h1 := (Nat.find_spec hex).1
      have h2 := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [not_and] at h2
      have h3 := h2 (by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at h3
      omega
  · intro b hb hmb
    have := Nat.find_min' hex (m := b - 1) ⟨by omega, by rwa [show b - 1 + 1 = b by omega]⟩
    omega

/-- The approximation property at top index `a`. -/
def ApproxAt (p a : ℕ) (l : ℝ) : Prop :=
  ∀ m n : ℕ, ∀ y : ℝ, (a : ℝ) ≤ y → y ≤ a + 1 → rb y p = m →
    (p + 1 : ℝ) * n ≤ m * (y - p - l) → minShadowOn (a + 1) (p + 1) n ≤ m

/-- The approximation property at rank `p` with loss `l`. -/
def Approx (p : ℕ) (l : ℝ) : Prop := ∀ a, p ≤ a → ApproxAt p a l

lemma ApproxAt.mono {p a : ℕ} {l l' : ℝ} (h : ApproxAt p a l) (hl : l ≤ l') : ApproxAt p a l' := by
  intro m n y h1 h2 h3 h4
  refine h m n y h1 h2 h3 (h4.trans ?_)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma approx_size {p a m n : ℕ} {y l : ℝ} (hl : 0 ≤ l) (hpa : p ≤ a) (h1 : (a : ℝ) ≤ y)
    (h2 : y ≤ a + 1) (h3 : rb y p = m) (h4 : (p + 1 : ℝ) * n ≤ m * (y - p - l)) :
    n ≤ (a + 1).choose (p + 1) := by
  have hpa' : (p : ℝ) ≤ a := by exact_mod_cast hpa
  have hm : (m : ℝ) ≤ rb (a + 1) p := by rw [← h3]; exact rb_mono (by linarith) h2
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h5 : (p + 1 : ℝ) * n ≤ (p + 1) * rb (a + 1) (p + 1) := by
    rw [mul_comm (p + 1 : ℝ) (rb _ _), rb_succ_mul]
    calc (p + 1 : ℝ) * n ≤ m * (y - p - l) := h4
      _ ≤ m * (a + 1 - p) := mul_le_mul_of_nonneg_left (by linarith) hm0
      _ ≤ _ := mul_le_mul_of_nonneg_right hm (by linarith)
  have h6 := le_of_mul_le_mul_left h5 (by positivity)
  rw [show (a : ℝ) + 1 = ((a + 1 : ℕ) : ℝ) by push_cast; ring, rb_nat] at h6
  exact_mod_cast h6

lemma minShadowOn_zero (N h : ℕ) : minShadowOn N h 0 = 0 := by
  have := minShadowOn_le (N := N) (h := h) (A := ∅) (empty_subset _)
  simpa using this

/-- At top index `a = p`, loss one suffices trivially. -/
lemma approx_self {p : ℕ} {l : ℝ} (hl : 1 ≤ l) : ApproxAt p p l := by
  intro m n y h1 h2 h3 h4
  have h5 : (p + 1 : ℝ) * n ≤ 0 :=
    h4.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  have h6 : (n : ℝ) ≤ 0 := by
    by_contra h; push Not at h
    have : 0 < (p + 1 : ℝ) * n := by positivity
    linarith
  have : n = 0 := by exact_mod_cast le_antisymm h6 (by positivity)
  subst this
  rw [minShadowOn_zero]; exact Nat.zero_le _

/-- The approximation from the cascade bound: at top index `a` the loss `(a + 2) / (p + 1)`
suffices. -/
lemma approx_cascade {p a : ℕ} (hpa : p ≤ a) {l : ℝ} (hl : (a + 2 : ℝ) / (p + 1) ≤ l) :
    ApproxAt p a l := by
  have hp1 : (0 : ℝ) < p + 1 := by positivity
  have hpa' : (p : ℝ) ≤ a := by exact_mod_cast hpa
  rcases Nat.eq_or_lt_of_le hpa with rfl | hlt
  · refine approx_self (le_trans ?_ hl)
    rw [le_div_iff₀ hp1]; linarith
  intro m n y h1 h2 h3 h4
  obtain ⟨j, rfl⟩ : ∃ j, a = p + j := ⟨a - p, by omega⟩
  have hl0 : 0 ≤ l := le_trans (by positivity) hl
  have hn := approx_size hl0 hpa h1 h2 h3 h4
  have hc := cascade_on (p + j + 1) p j rfl n hn
  set S := minShadowOn (p + j + 1) (p + 1) n
  have hV : (0 : ℝ) < (p + j + 1).choose (p + 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hUV : ((p + j + 1).choose (p + 1) : ℝ) * (p + 1) = (p + j + 1).choose p * (j + 1) := by
    have := Nat.choose_succ_right_eq (p + j + 1) p
    rw [show p + j + 1 - p = j + 1 by omega] at this
    exact_mod_cast this
  have hVa : ((p + j + 1).choose (p + 1) : ℝ) * (p + 1) = rb (p + j : ℕ) p * ((p + j : ℕ) + 1) := by
    rw [← rb_shift, ← rb_nat]; push_cast; ring
  have hc' : (p + 1 : ℝ) * j * (p + j + 1).choose (p + 1) * S ≤
      (j + 1) * (p + 1) * n * (p + j + 1).choose p +
        (j + 1) * (p + j + 1).choose p * (p + j + 1).choose (p + 1) := by exact_mod_cast hc
  set V : ℝ := (((p + j + 1).choose (p + 1) : ℕ) : ℝ)
  set U : ℝ := (((p + j + 1).choose p : ℕ) : ℝ)
  have h5 : (j : ℝ) * S ≤ (p + 1) * n + V := by
    have : (V * (p + 1)) * (j * S) ≤ (V * (p + 1)) * ((p + 1) * n + V) := by
      calc (V * (p + 1)) * (j * S) = (p + 1 : ℝ) * j * V * S := by ring
        _ ≤ _ := hc'
        _ = (U * (j + 1)) * ((p + 1) * n + V) := by ring
        _ = _ := by rw [← hUV]
    exact le_of_mul_le_mul_left this (by positivity)
  have hch := rb_chord (a := (p + j : ℕ)) (t := y - (p + j : ℕ)) (p := p)
    (by push_cast; linarith) (by linarith) (by linarith)
  rw [add_sub_cancel, h3] at hch
  push_cast at *
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hly : (y + 1) / (p + 1) ≤ l := 
    le_trans (div_le_div_of_nonneg_right (by linarith) hp1.le) hl
  have h6 : (p + 1 : ℝ) * n + V ≤ j * m := by
    have h7 : V * (p + 1) ≤ m * (p + j + 1 - p * (y - (p + j))) := by rw [hVa]; linarith
    have h8 : V ≤ m * ((p + j + 1 - p * (y - (p + j))) / (p + 1)) := by
      rw [mul_div_assoc', le_div_iff₀ hp1]; exact h7
    have h9 : (p + 1 : ℝ) * n ≤ m * (y - p - (y + 1) / (p + 1)) :=
      h4.trans (mul_le_mul_of_nonneg_left (by linarith) hm0)
    have h10 : (y - p - (y + 1) / (p + 1)) + (p + j + 1 - p * (y - (p + j))) / (p + 1) = (j : ℝ) := by
      field_simp; ring
    calc _ ≤ m * (y - p - (y + 1) / (p + 1)) + m * ((p + j + 1 - p * (y - (p + j))) / (p + 1)) :=
          add_le_add h9 h8
      _ = m * ((y - p - (y + 1) / (p + 1)) + (p + j + 1 - p * (y - (p + j))) / (p + 1)) := by ring
      _ = _ := by rw [h10]; ring
  have hj : (0 : ℝ) < j := by
    have : 0 < j := by omega
    exact_mod_cast this
  exact_mod_cast le_of_mul_le_mul_left (h5.trans h6) hj

/-- The induction step from rank `P` to rank `P + 1`. -/
lemma approx_step {P a : ℕ} {l l' : ℝ} (hP : 1 ≤ P) (ha : P + 1 ≤ a) (hl : 0 ≤ l) (hl' : 0 ≤ l')
    (h : Approx P l')
    (hstar : ∀ r : ℕ, ∀ y : ℝ, 1 ≤ r → (P : ℝ) ≤ y → y ≤ a → rb y P = r →
      r * (a - y + l') * (P + 2) ≤ l * (P + 1) * (rb a (P + 1) + r)) :
    ApproxAt (P + 1) a l := by
  intro m n y h1 h2 h3 h4
  have haR : (P : ℝ) + 1 ≤ a := by exact_mod_cast ha
  have hsz := approx_size hl ha h1 h2 h3 h4
  have hMm : a.choose (P + 1) ≤ m := by
    have : rb a (P + 1) ≤ rb y (P + 1) := rb_mono (by push_cast; linarith) h1
    rw [h3, rb_nat] at this; exact_mod_cast this
  have hmM : m ≤ (a + 1).choose (P + 1) := by
    have : rb y (P + 1) ≤ rb (a + 1) (P + 1) := rb_mono (by push_cast; linarith) h2
    rw [h3, show (a : ℝ) + 1 = ((a + 1 : ℕ) : ℝ) by push_cast; ring, rb_nat] at this
    exact_mod_cast this
  by_cases hsmall : n ≤ a.choose (P + 1 + 1)
  · exact ((minShadowOn_le_of_le (Nat.le_succ a) hsmall).trans (minShadowOn_le_choose hsmall)).trans
      hMm
  push Not at hsmall
  obtain ⟨u, rfl⟩ : ∃ u, n = a.choose (P + 1 + 1) + u := ⟨n - a.choose (P + 1 + 1), by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, m = a.choose (P + 1) + r := ⟨m - a.choose (P + 1), by omega⟩
  have hu1 : 1 ≤ u := by omega
  have hrle : r ≤ a.choose P := by have := Nat.choose_succ_succ' a P; omega
  have hule : u ≤ a.choose (P + 1) := by have := Nat.choose_succ_succ' a (P + 1); omega
  -- the chord bound on `u`
  have hch := rb_chord (a := a) (t := y - a) (p := P + 1) (by push_cast; linarith)
    (by linarith) (by linarith)
  rw [add_sub_cancel, h3] at hch
  have hK := rb_succ_mul a (P + 1)
  have hM : ((a.choose (P + 1) : ℕ) : ℝ) = rb a (P + 1) := (rb_nat _ _).symm
  have hW : ((a.choose (P + 1 + 1) : ℕ) : ℝ) = rb a (P + 1 + 1) := (rb_nat _ _).symm
  push_cast at h4 hch hK
  rw [hM] at h4 hch
  rw [hW] at h4
  set M := rb a (P + 1)
  set W := rb a (P + 1 + 1)
  have hP1 : (0 : ℝ) < P + 1 := by positivity
  have hub : (P + 1 : ℝ) * (P + 2) * u ≤ r * (a - P) * (P + 2) - l * (P + 1) * (M + r) := by
    nlinarith
  have hr1 : 1 ≤ r := by
    by_contra h0
    have : r = 0 := by omega
    subst this
    have hu0 : (1 : ℝ) ≤ u := by exact_mod_cast hu1
    have hM0 : 0 ≤ M := (rb_pos (by push_cast; linarith)).le
    have h5 : 0 ≤ l * (P + 1) * M := by positivity
    have h6 : 0 < (P + 1 : ℝ) * (P + 2) * u := by positivity
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_sub] at hub
    linarith
  obtain ⟨a', ha'1, ha'2, ha'3, ha'4⟩ := exists_choose_bracket hP hr1
  have ha' : a' < a := ha'4 a (by omega) hrle
  obtain ⟨y', hy1, hy2, hy3⟩ := exists_rb_eq ha'2 ha'3
  have ha'R : (P : ℝ) ≤ a' := by exact_mod_cast ha'1
  have ha''R : (a' : ℝ) + 1 ≤ a := by exact_mod_cast ha'
  have hs := hstar r y' hr1 (by linarith) (by linarith) hy3
  have hu2 : (P + 1 : ℝ) * u ≤ r * (y' - P - l') := by
    have h2 : (0 : ℝ) < P + 2 := by positivity
    refine le_of_mul_le_mul_right ?_ h2
    linarith
  have hrec := h a' ha'1 r u y' hy1 hy2 hy3 hu2
  have husz := approx_size hl' ha'1 hy1 hy2 hy3 hu2
  exact (minShadowOn_cone hule).trans
    (Nat.add_le_add_left ((minShadowOn_le_of_le ha' husz).trans hrec) _)

lemma approx_one : Approx 1 0 := by
  intro a ha m n y h1 h2 h3 h4
  rw [rb_one] at h3
  subst h3
  have hma : m ≤ a + 1 := by exact_mod_cast h2
  have h5 : n ≤ m.choose 2 := by
    have := two_mul_choose_two m
    have hm1 : 1 ≤ m := by
      have : a ≤ m := by exact_mod_cast h1
      omega
    have h6 : 2 * n ≤ m * (m - 1) := by
      rw [← Nat.cast_le (α := ℝ)]; push_cast [Nat.cast_sub hm1]; push_cast at h4; linarith
    omega
  have := (minShadowOn_le_of_le hma h5).trans (minShadowOn_le_choose h5)
  simpa using this

lemma approx_two : Approx 2 (3 / 4) := by
  intro a ha
  refine approx_step (P := 1) le_rfl ha (by norm_num) le_rfl approx_one ?_
  intro r y hr hy hya h
  rw [rb_one] at h; subst h
  have hC := two_mul_choose_two a
  have hC' : (2 : ℝ) * rb a 2 = a * (a - 1) := by
    rw [rb_nat]
    have : ((2 * a.choose 2 : ℕ) : ℝ) = ((a * (a - 1) : ℕ) : ℝ) := by rw [hC]
    push_cast [Nat.cast_sub (show 1 ≤ a by omega)] at this
    exact this
  have hint : (0 : ℝ) ≤ ((a : ℝ) - 2 * r) * ((a : ℝ) - 2 * r - 1) := by
    have : (0 : ℤ) ≤ ((a : ℤ) - 2 * r) * ((a : ℤ) - 2 * r - 1) := by
      rcases le_or_gt ((a : ℤ) - 2 * r) 0 with h | h
      · nlinarith
      · nlinarith
    exact_mod_cast this
  push_cast
  norm_num
  nlinarith

/-- The key inequality for `approx_quarter`. -/
lemma quarter_key (P : ℕ) (hP : 3 ≤ P) : ∀ a y : ℝ, (P : ℝ) + 2 ≤ a → (P : ℝ) ≤ y → y ≤ a →
    4 * rb y P * (a - y) ≤ rb a P * (a - P) := by
  induction P, hP using Nat.le_induction with
  | base =>
    intro a y ha hy hya
    have e : ∀ z : ℝ, rb z 3 = z * (z - 1) * (z - 2) / 6 := by
      intro z; simp only [rb, prod_range_succ, prod_range_zero]; push_cast; ring
    rw [e, e]
    push_cast at *
    obtain ⟨t, rfl⟩ : ∃ t, a = y + t := ⟨a - y, by ring⟩
    have ht : 0 ≤ t := by linarith
    obtain ⟨w, rfl⟩ : ∃ w, y = w + 3 := ⟨y - 3, by ring⟩
    have hw : 0 ≤ w := by linarith
    have key : 4 * ((w + 3) * (w + 2) * (w + 1)) * t ≤
        (w + 3 + t) * (w + 2 + t) * (w + 1 + t) * (w + t) := by
      have h2 : 2 ≤ w + t := by linarith
      nlinarith [mul_nonneg hw ht, sq_nonneg (w - 3 * t), sq_nonneg (w + 1 - 3 * t),
        mul_nonneg hw (sq_nonneg (w - 3 * t)), mul_nonneg ht (sq_nonneg (w - 3 * t)),
        mul_nonneg (mul_nonneg hw ht) (sub_nonneg.2 h2), mul_nonneg hw (sub_nonneg.2 h2),
        mul_nonneg ht (sub_nonneg.2 h2), sq_nonneg (w ^ 2 - 3 * w * t), sq_nonneg (w - t),
        sq_nonneg (t - 1), mul_nonneg ht (sq_nonneg (t - 1)), mul_nonneg hw (sq_nonneg (t - 1)),
        sq_nonneg (w * t), sq_nonneg (t ^ 2 - t), mul_nonneg ht (sq_nonneg (w - t)),
        mul_nonneg hw (sq_nonneg (w - t))]
    nlinarith
  | succ P hP ih =>
    intro a y ha hy hya
    push_cast at ha hy
    have h := ih (a - 1) (y - 1) (by linarith) (by linarith) (by linarith)
    have e1 := rb_shift (a - 1) P
    have e2 := rb_shift (y - 1) P
    rw [sub_add_cancel] at e1 e2
    have hp : (0 : ℝ) < P + 1 := by positivity
    have hP3 : (3 : ℝ) ≤ P := by exact_mod_cast hP
    refine le_of_mul_le_mul_right ?_ hp
    have hr := rb_pos (show (P : ℝ) ≤ y - 1 by linarith)
    have hr' := rb_pos (show (P : ℝ) ≤ a - 1 by linarith)
    push_cast
    calc 4 * rb y (P + 1) * (a - y) * (P + 1)
        = 4 * (rb y (P + 1) * (P + 1)) * (a - y) := by ring
      _ = 4 * rb (y - 1) P * (a - 1 - (y - 1)) * y := by rw [e2]; ring
      _ ≤ rb (a - 1) P * (a - 1 - P) * y := mul_le_mul_of_nonneg_right h (by linarith)
      _ ≤ rb (a - 1) P * (a - 1 - P) * a :=
          mul_le_mul_of_nonneg_left hya (mul_nonneg hr'.le (by linarith))
      _ = (rb a (P + 1) * (P + 1)) * (a - 1 - P) := by rw [e1]; ring
      _ = _ := by ring

lemma approx_three : Approx 3 1 := by
  intro a ha
  rcases Nat.eq_or_lt_of_le ha with rfl | ha4
  · exact approx_self le_rfl
  refine approx_step (P := 2) (by norm_num) ha (by norm_num) (by norm_num) approx_two ?_
  intro r y hr hy hya h
  have e2 : ∀ z : ℝ, rb z 2 = z * (z - 1) / 2 := by
    intro z; simp only [rb, prod_range_succ, prod_range_zero]; push_cast; ring
  have e3 : rb a 3 = a * (a - 1) * (a - 2) / 6 := by
    simp only [rb, prod_range_succ, prod_range_zero]; push_cast; ring
  rw [e2] at h
  push_cast at *
  norm_num
  rw [e3]
  suffices hs : 4 * r * (a - y) ≤ (a : ℝ) * (a - 1) * (a - 2) / 2 by linarith
  have ha4' : (4 : ℝ) ≤ a := by exact_mod_cast ha4
  rcases Nat.eq_or_lt_of_le ha4 with h4 | h5
  · have h4' : (a : ℝ) = 4 := by exact_mod_cast h4.symm
    rw [h4'] at hya ⊢
    -- `r (4 - y) ≤ 3` for integers `r`
    suffices (r : ℝ) * (4 - y) ≤ 3 by linarith
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    by_contra hcon
    push Not at hcon
    have hr6 : (r : ℝ) ≤ 6 := by nlinarith
    have hr6' : r ≤ 6 := by exact_mod_cast hr6
    interval_cases r <;> push_cast at * <;> nlinarith
  · have h5' : (5 : ℝ) ≤ a := by exact_mod_cast h5
    rw [← h]
    clear e3
    generalize (a : ℝ) = A at *
    obtain ⟨t, rfl⟩ : ∃ t, A = y + t := ⟨A - y, by ring⟩
    have ht0 : 0 ≤ t := by linarith
    obtain ⟨w, rfl⟩ : ∃ w, y = w + 2 := ⟨y - 2, by ring⟩
    have hw : 0 ≤ w := by linarith
    have h3 : 3 ≤ w + t := by linarith
    have key : 4 * ((w + 2) * (w + 1)) * t ≤ (w + 2 + t) * (w + 1 + t) * (w + t) := by
      nlinarith [mul_nonneg hw ht0, sq_nonneg (w - 2 * t), sq_nonneg (w - t),
        mul_nonneg hw (sq_nonneg (w - t)), mul_nonneg ht0 (sq_nonneg (w - 2 * t)),
        mul_nonneg hw (sub_nonneg.2 h3), mul_nonneg ht0 (sub_nonneg.2 h3),
        mul_nonneg hw (sq_nonneg (w - 2 * t)), mul_nonneg ht0 (sq_nonneg (w - t)),
        sq_nonneg (t - 1), sq_nonneg (w + 1 - 2 * t)]
    nlinarith

/-- Loss `(p + 1) / 4` for every rank `p ≥ 2`. -/
theorem approx_quarter (p : ℕ) (hp : 2 ≤ p) : Approx p ((p + 1) / 4) := by
  induction p, hp using Nat.le_induction with
  | base => have := approx_two; norm_num; exact this
  | succ P hP ih =>
    rcases Nat.eq_or_lt_of_le hP with rfl | hP3
    · have := approx_three; norm_num; exact this
    have hP3' : (3 : ℝ) ≤ P := by exact_mod_cast hP3
    intro a ha
    rcases Nat.eq_or_lt_of_le ha with rfl | ha2
    · exact approx_self (by push_cast; linarith)
    have ha2' : (P : ℝ) + 2 ≤ a := by exact_mod_cast ha2
    refine approx_step (by omega) ha (by positivity) (by positivity) ih ?_
    intro r y hr hy hya h
    have hk := quarter_key P hP3 a y ha2' hy hya
    have e := rb_succ_mul a P
    rw [h] at hk
    push_cast
    have h1 : 4 * r * (a - y) ≤ rb a (P + 1) * (P + 1) := by rw [e]; exact hk
    have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (P + 2) / 4 by positivity)
    linarith

/-- The reciprocal sum bound used for `approx_const`. -/
lemma sum_inv_ge {a : ℝ} {P : ℕ} (hP : 1 ≤ P) (ha : (P : ℝ) ≤ a) :
    P / (a - (P - 1) / 2) ≤ ∑ j ∈ range P, 1 / (a - j) := by
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  set s := a - (P - 1) / 2 with hs
  have hs0 : 0 < s := by linarith
  have hsum : ∑ j ∈ range P, (a - j) = P * s := by
    have h1 : ∀ n : ℕ, ∑ j ∈ range n, (a - j) = n * (a - (n - 1) / 2) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
    exact h1 P
  calc P / s = ∑ j ∈ range P, (2 / s - (a - j) / s ^ 2) := by
        rw [sum_sub_distrib, ← sum_div _ _ (s ^ 2), hsum, sum_const, card_range, nsmul_eq_mul]
        field_simp; ring
    _ ≤ _ := by
        refine sum_le_sum fun j hj => ?_
        have : (j : ℝ) + 1 ≤ P := by exact_mod_cast mem_range.1 hj
        have haj : 0 < a - j := by linarith
        rw [div_sub_div _ _ hs0.ne' (by positivity), div_le_div_iff₀ (by positivity) haj]
        have := mul_nonneg hs0.le (sq_nonneg (s - (a - j)))
        nlinarith

/-- Loss `2` for every rank `p ≥ 6`. -/
theorem approx_const (p : ℕ) (hp : 6 ≤ p) : Approx p 2 := by
  induction p, hp using Nat.le_induction with
  | base => exact fun a ha => (approx_quarter 6 (by norm_num) a ha).mono (by norm_num)
  | succ P hP ih =>
    intro a ha
    have hP6 : (6 : ℝ) ≤ P := by exact_mod_cast hP
    by_cases hsmall : a ≤ 2 * (P + 1)
    · refine approx_cascade ha ?_
      have : (a : ℝ) ≤ 2 * (P + 1) := by exact_mod_cast hsmall
      push_cast
      rw [div_le_iff₀ (by positivity)]; linarith
    have ha3 : (2 : ℝ) * P + 3 ≤ a := by
      have : 2 * P + 3 ≤ a := by omega
      exact_mod_cast this
    refine approx_step (by omega) ha (by norm_num) (by norm_num) ih ?_
    intro r y hr hy hya h
    have hg := rb_growth hy hya
    have hS := sum_inv_ge (P := P) (a := a) (by omega) (by linarith)
    set S := ∑ j ∈ range P, 1 / ((a : ℝ) - j)
    set s := (a : ℝ) - (P - 1) / 2 with hs
    have hs0 : 0 < s := by linarith
    have ht : 0 ≤ (a : ℝ) - y := by linarith
    have hr0 : (0 : ℝ) ≤ r := by positivity
    have e := rb_succ_mul a P
    rw [h] at hg
    have h1 : ((P : ℝ) + 2) ≤ 2 * (a - P) * S := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hS (by linarith))
      rw [mul_div_assoc', le_div_iff₀ hs0, hs]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ P - 2 by linarith) (sub_nonneg.2 ha3)]
    have h2 : (a - y + 2) * (P + 2) ≤ 2 * (a - P) * (1 + (a - y) * S) := by
      have := mul_le_mul_of_nonneg_left h1 ht
      nlinarith
    calc r * (a - y + 2) * (P + 2) = r * ((a - y + 2) * (P + 2)) := by ring
      _ ≤ r * (2 * (a - P) * (1 + (a - y) * S)) := mul_le_mul_of_nonneg_left h2 hr0
      _ = 2 * (a - P) * (r * (1 + (a - y) * S)) := by ring
      _ ≤ 2 * (a - P) * rb a P := mul_le_mul_of_nonneg_left hg (by linarith)
      _ = 2 * (P + 1) * rb a (P + 1) := by linarith
      _ ≤ _ := by
          have : 0 ≤ 2 * ((P : ℝ) + 1) * r := by positivity
          linarith

/-- The approximation in the form used below: `C(y, p) ≤ m` and `(p + 1) n ≤ m (y - p - l)`
give `minShadow (p + 1) n ≤ m`. -/
theorem Approx.minShadow_le {p : ℕ} {l : ℝ} (h : Approx p l) (hp : 1 ≤ p) (hl : 0 ≤ l)
    {y : ℝ} (hy : (p : ℝ) ≤ y) {m n : ℕ} (hm : rb y p ≤ m)
    (hn : (p + 1 : ℝ) * n ≤ m * (y - p - l)) : minShadow (p + 1) n ≤ m := by
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := (rb_pos hy).trans_le hm
    exact_mod_cast this
  obtain ⟨a, ha1, ha2, ha3, -⟩ := exists_choose_bracket hp hm1
  obtain ⟨z, hz1, hz2, hz3⟩ := exists_rb_eq ha2 ha3
  have hpa : (p : ℝ) ≤ a := by exact_mod_cast ha1
  have hyz : y ≤ z := by
    by_contra hlt; push Not at hlt
    have := rb_strictMono hp (by linarith) hlt
    linarith
  have hn' : (p + 1 : ℝ) * n ≤ m * (z - p - l) :=
    hn.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  exact (minShadow_le_minShadowOn (approx_size hl ha1 hz1 hz2 hz3 hn')).trans
    (h a ha1 m n z hz1 hz2 hz3 hn')

end BellSkandera
