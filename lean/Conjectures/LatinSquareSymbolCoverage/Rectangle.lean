import Conjectures.LatinSquareSymbolCoverage.Core
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.Basic

/-!
# Prescribed dimensions

`M_n(a,b) ~ n e^{-ab/n}` under the entropy condition, and `G_n(a,b) ~ n (1 - e^{-ab/n})` for all
sublinear sides (`MISSING.md`).
-/

namespace LatinSquareSymbolCoverage

open Finset Filter
open scoped Topology

variable {n : ℕ}

/-- `λ = ab/n`. -/
noncomputable def lam (n a b : ℕ) : ℝ := (a : ℝ) * b / n

/-- `H = log C(n,a) + log C(n,b)`. -/
noncomputable def entropy (n a b : ℕ) : ℝ := Real.log (n.choose a) + Real.log (n.choose b)

lemma lam_nonneg (n a b : ℕ) : 0 ≤ lam n a b := by unfold lam; positivity

/-- There is a Latin square of every order. -/
lemma exists_isLatin (n : ℕ) : ∃ L : Square n, IsLatin L := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun j => j.elim0⟩
  have : NeZero n := ⟨hn.ne'⟩
  exact ⟨fun i j => i + j, fun i j j' h => add_left_cancel h, fun j i i' h => add_right_cancel h⟩

lemma exists_minMissed (L : Square n) {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    ∃ X Y : Finset (Fin n), X.card = a ∧ Y.card = b ∧ missed L X Y = minMissed L a b := by
  obtain ⟨X, -, hX⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := a)
    (by simpa using ha)
  obtain ⟨Y, -, hY⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := b)
    (by simpa using hb)
  exact Nat.sInf_mem (s := {m | ∃ X Y : Finset (Fin n), X.card = a ∧ Y.card = b ∧
    missed L X Y = m}) ⟨_, X, Y, hX, hY, rfl⟩

/-- A lower bound valid for all rectangles of one square bounds `M_n(a,b)`. -/
lemma le_M_of_forall {L : Square n} (hL : IsLatin L) {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) {r : ℝ}
    (h : ∀ X Y : Finset (Fin n), X.card = a → Y.card = b → r ≤ missed L X Y) :
    r ≤ M n a b := by
  obtain ⟨X, Y, hX, hY, e⟩ := exists_minMissed L ha hb
  refine (h X Y hX hY).trans ?_
  rw [e]
  exact_mod_cast minMissed_le_M hL a b

lemma M_le (n a b : ℕ) : M n a b ≤ n := by
  rw [M, Finset.sup_le_iff]
  intro L _
  rcases Set.eq_empty_or_nonempty {m | ∃ X Y : Finset (Fin n), X.card = a ∧ Y.card = b ∧
    missed L X Y = m} with h | h
  · rw [minMissed, h, Nat.sInf_empty]; exact Nat.zero_le _
  · obtain ⟨X, Y, -, -, e⟩ := Nat.sInf_mem h
    rw [minMissed, ← e]
    exact le_of_le_of_eq (card_le_univ _) (Fintype.card_fin n)

lemma cast_G (n a b : ℕ) : (G n a b : ℝ) = n - M n a b := by
  rw [G, Nat.cast_sub (M_le n a b)]

lemma G_le_mul {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) : G n a b ≤ a * b := by
  obtain ⟨L, hL⟩ := exists_isLatin n
  obtain ⟨X, Y, hX, hY, e⟩ := exists_minMissed L ha hb
  have h1 := missed_add_card_symbols L X Y
  have h2 := card_symbols_le L X Y
  have h3 := minMissed_le_M hL a b
  rw [hX, hY] at h2
  unfold G
  omega

/-! ## Binomial coefficients -/

lemma div_pow_le_choose {n a : ℕ} (h : a ≤ n) : ((n : ℝ) / a) ^ a ≤ n.choose a := by
  induction a generalizing n with
  | zero => simp
  | succ a ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have ham : a ≤ m := by omega
    have e : ((m + 1).choose (a + 1) : ℝ) = (((m + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ))
        * m.choose a := by
      rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
      exact_mod_cast (Nat.add_one_mul_choose_eq m a).symm
    rw [e, pow_succ']
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ a) (ih ham)
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    rw [div_le_div_iff₀ (by positivity) ha']
    have : (a : ℝ) ≤ m := by exact_mod_cast ham
    push_cast
    linarith

lemma mul_log_le_log_choose {n a : ℕ} (ha : 1 ≤ a) (h : a ≤ n) :
    (a : ℝ) * Real.log ((n : ℝ) / a) ≤ Real.log (n.choose a) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [← Real.log_pow]
  exact Real.log_le_log (pow_pos (div_pos hn' ha') _) (div_pow_le_choose h)

lemma log_choose_le {n a : ℕ} (ha : 1 ≤ a) (h : a ≤ n) :
    Real.log (n.choose a) ≤ a * (1 + Real.log ((n : ℝ) / a)) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : (n.choose a : ℝ) ≤ Real.exp a * ((n : ℝ) / a) ^ a := by
    have h2 := Nat.choose_le_pow_div (α := ℝ) a n
    have h3 := Real.pow_div_factorial_le_exp (x := (a : ℝ)) ha'.le a
    refine h2.trans ?_
    have e : (n : ℝ) ^ a / a.factorial = ((a : ℝ) ^ a / a.factorial) * ((n : ℝ) / a) ^ a := by
      rw [div_pow]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have h4 : (0 : ℝ) < n.choose a := by exact_mod_cast Nat.choose_pos h
  refine (Real.log_le_log h4 h1).trans (le_of_eq ?_)
  rw [Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero _ (div_pos hn' ha').ne'), Real.log_exp,
    Real.log_pow]
  ring

/-- `x (1 + log (n/x))` increases on `(0, n]`. -/
lemma mul_one_add_log_mono {x y m : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hym : y ≤ m) :
    x * (1 + Real.log (m / x)) ≤ y * (1 + Real.log (m / y)) := by
  have hy : 0 < y := hx.trans_le hxy
  have hm : 0 < m := hy.trans_le hym
  have h1 : Real.log (m / x) = Real.log (m / y) + Real.log (y / x) := by
    rw [← Real.log_mul (div_pos hm hy).ne' (div_pos hy hx).ne']
    congr 1
    field_simp
  have h2 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have h3 := mul_le_mul_of_nonneg_left h2 hx.le
  rw [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one] at h3
  have h4 : 0 ≤ Real.log (m / y) := Real.log_nonneg ((one_le_div hy).2 hym)
  have h5 := mul_le_mul_of_nonneg_right hxy h4
  rw [h1]
  linarith

/-! ## The theorem -/

/-- **Lower bound, uniform form.** -/
theorem M_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (a : ℝ) ≤ c * n →
      (b : ℝ) ≤ c * n → entropy n a b ≤ c * n * Real.exp (-lam n a b) →
      (1 - ε) * (n * Real.exp (-lam n a b)) ≤ M n a b := by
  set δ : ℝ := min (ε / 8) (1 / 8) with hδdef
  set ξ : ℝ := min (ε / 12) 1 with hξdef
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ8 : δ ≤ 1 / 8 := min_le_right _ _
  have hδε : δ ≤ ε / 8 := min_le_left _ _
  have hξ : 0 < ξ := lt_min (by positivity) one_pos
  have hξε : ξ ≤ ε / 12 := min_le_left _ _
  obtain ⟨κ, hκ, hev⟩ := exists_square_missed δ ξ hδ (by linarith) hξ (min_le_right _ _)
  set c : ℝ := min (κ / 4) (1 / 3) with hcdef
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hcκ : c ≤ κ / 4 := min_le_left _ _
  have hc3 : c ≤ 1 / 3 := min_le_right _ _
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev, eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / δ)] with n hn hn0 hnδ
  intro a b ha hb hac hbc hH
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  set l := lam n a b with hl
  have hl0 : 0 ≤ l := lam_nonneg _ _ _
  have hcn : c * n ≤ n := mul_le_of_le_one_left hn'.le (by linarith)
  have han : a ≤ n := by exact_mod_cast hac.trans hcn
  have hbn : b ≤ n := by exact_mod_cast hbc.trans hcn
  have he : (1 + l) * Real.exp (-l) ≤ 1 := by
    have h1 := Real.add_one_le_exp l
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-l))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    rwa [add_comm] at h2
  have he2 : (1 + l) ^ 2 * Real.exp (-l) ≤ 4 := by
    have h1 := Real.add_one_le_exp (l / 2)
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [← Real.exp_nat_mul] at h2
    have e : ((2 : ℕ) : ℝ) * (l / 2) = l := by push_cast; ring
    rw [e] at h2
    have h3 : (1 + l) ^ 2 ≤ 4 * Real.exp l := by
      have h4 : (1 + l) ^ 2 ≤ (2 * (l / 2 + 1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      rw [mul_pow] at h4
      linarith
    have h5 := mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg (-l))
    rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h5
  -- each side is small even after multiplication by `1 + λ`
  have side : ∀ a : ℕ, 1 ≤ a → a ≤ n → (a : ℝ) ≤ c * n →
      Real.log (n.choose a) ≤ c * n * Real.exp (-l) → (1 + l) * ((a : ℝ) / n) ≤ c := by
    intro a ha han hac hlog
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have h1 : 1 ≤ Real.log ((n : ℝ) / a) := by
      rw [Real.le_log_iff_exp_le (div_pos hn' ha'), le_div_iff₀ ha']
      have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h3 := mul_le_mul_of_nonneg_right h2 ha'.le
      have h4 := mul_le_mul_of_nonneg_right hc3 hn'.le
      linarith
    have h5 : (a : ℝ) ≤ c * n * Real.exp (-l) :=
      (le_mul_of_one_le_right ha'.le h1).trans ((mul_log_le_log_choose ha han).trans hlog)
    have h6 : (a : ℝ) / n ≤ c * Real.exp (-l) := by
      rw [div_le_iff₀ hn']; linarith
    refine (mul_le_mul_of_nonneg_left h6 (by linarith)).trans ?_
    calc (1 + l) * (c * Real.exp (-l)) = c * ((1 + l) * Real.exp (-l)) := by ring
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left he hc.le
      _ = c := mul_one c
  have hla : 0 ≤ Real.log (n.choose a) := Real.log_natCast_nonneg _
  have hlb : 0 ≤ Real.log (n.choose b) := Real.log_natCast_nonneg _
  unfold entropy at hH
  have s1 := side a ha han hac (by linarith)
  have s2 := side b hb hbn hbc (by linarith)
  have h1 : (1 + l) * (((a : ℝ) + b) / n) ≤ κ := by
    rw [add_div, mul_add]; linarith
  have h2 : Real.log (n.choose a) + Real.log (n.choose b) ≤ κ * n * Real.exp (-l) := by
    refine hH.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    exact mul_le_mul_of_nonneg_right (by linarith) hn'.le
  have h3 : Real.log (n.choose a) + Real.log (n.choose b) ≤ κ * n / (1 + l) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h4 := mul_le_mul_of_nonneg_right hH (sq_nonneg (1 + l))
    refine h4.trans ?_
    have h5 := mul_le_mul_of_nonneg_left he2 (mul_nonneg hc.le hn'.le)
    have h6 := mul_le_mul_of_nonneg_right hcκ hn'.le
    calc c * n * Real.exp (-l) * (1 + l) ^ 2
        = c * n * ((1 + l) ^ 2 * Real.exp (-l)) := by ring
      _ ≤ c * n * 4 := h5
      _ ≤ κ * n := by linarith
  obtain ⟨L, hL, hmiss⟩ := hn a b ha hb h1 h2 h3
  refine le_trans ?_ (le_M_of_forall hL han hbn hmiss)
  change (1 - ε) * (n * Real.exp (-l)) ≤ (1 - δ) * ⌊(1 - δ) * n⌋₊ * Real.exp (-l - 3 * ξ)
  have hδn : 1 ≤ δ * n := by
    rw [div_le_iff₀ hδ] at hnδ; linarith
  have hT : (1 - 2 * δ) * n ≤ ⌊(1 - δ) * n⌋₊ := by
    have := Nat.lt_floor_add_one ((1 - δ) * (n : ℝ))
    linarith
  have hx : 1 - 3 * ξ ≤ Real.exp (-(3 * ξ)) := by
    have := Real.add_one_le_exp (-(3 * ξ))
    linarith
  have e : Real.exp (-l - 3 * ξ) = Real.exp (-l) * Real.exp (-(3 * ξ)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have hprod : 1 - ε ≤ (1 - δ) * (1 - 2 * δ) * Real.exp (-(3 * ξ)) := by
    have h4 : 1 - 3 * δ ≤ (1 - δ) * (1 - 2 * δ) := by linarith [sq_nonneg δ]
    have h5 : 0 ≤ (1 - δ) * (1 - 2 * δ) := mul_nonneg (by linarith) (by linarith)
    have h6 : (1 - 3 * δ) * (1 - 3 * ξ) ≤ (1 - δ) * (1 - 2 * δ) * Real.exp (-(3 * ξ)) := by
      rcases le_or_gt (1 - 3 * ξ) 0 with h | h
      · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) h).trans
          (mul_nonneg h5 (Real.exp_nonneg _))
      · exact mul_le_mul h4 hx h.le h5
    have h7 : 0 ≤ δ * ξ := mul_nonneg hδ.le hξ.le
    linarith
  have hE : 0 ≤ (n : ℝ) * Real.exp (-l) := mul_nonneg hn'.le (Real.exp_nonneg _)
  refine (mul_le_mul_of_nonneg_right hprod hE).trans ?_
  have h8 := mul_le_mul_of_nonneg_left hT (by linarith : 0 ≤ 1 - δ)
  have h9 := mul_le_mul_of_nonneg_right h8
    (mul_nonneg (Real.exp_nonneg (-l)) (Real.exp_nonneg (-(3 * ξ))))
  exact le_trans (le_of_eq (by ring)) h9

/-- From `|f - g| ≤ ε g` for every `ε > 0` to `f / g → 1`. -/
lemma tendsto_div_one {f g : ℕ → ℝ} (hg : ∀ᶠ n in atTop, 0 < g n)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (1 - ε) * g n ≤ f n ∧ f n ≤ (1 + ε) * g n) :
    Tendsto (fun n => f n / g n) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hg, h (ε / 2) (by positivity)] with n hg h
  rw [Real.dist_eq, abs_lt]
  have h1 : 1 - ε / 2 ≤ f n / g n := (le_div_iff₀ hg).2 h.1
  have h2 : f n / g n ≤ 1 + ε / 2 := (div_le_iff₀ hg).2 h.2
  constructor <;> linarith

lemma eventually_le_of_tendsto_div {a : ℕ → ℕ}
    (ha : Tendsto (fun n => (a n : ℝ) / n) atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, (a n : ℝ) ≤ c * n := by
  filter_upwards [ha.eventually (gt_mem_nhds hc), eventually_gt_atTop 0] with n h hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_lt_iff₀ hn'] at h
  exact h.le

/-- **The prescribed-dimensions theorem, first part:** `M_n(a,b) ~ n e^{-ab/n}` when
`a, b = o(n)` and `H = o(n e^{-ab/n})`. -/
theorem tendsto_M (a b : ℕ → ℕ) (ha : ∀ᶠ n in atTop, 1 ≤ a n) (hb : ∀ᶠ n in atTop, 1 ≤ b n)
    (ha0 : Tendsto (fun n => (a n : ℝ) / n) atTop (𝓝 0))
    (hb0 : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0))
    (hH : Tendsto (fun n => entropy n (a n) (b n) / (n * Real.exp (-lam n (a n) (b n)))) atTop
      (𝓝 0)) :
    Tendsto (fun n => (M n (a n) (b n) : ℝ) / (n * Real.exp (-lam n (a n) (b n)))) atTop
      (𝓝 1) := by
  refine tendsto_div_one ?_ fun ε hε => ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_pos (by exact_mod_cast hn) (Real.exp_pos _)
  obtain ⟨c, hc, hev⟩ := M_lower ε hε
  filter_upwards [hev, ha, hb, eventually_le_of_tendsto_div ha0 hc,
    eventually_le_of_tendsto_div hb0 hc, eventually_le_of_tendsto_div ha0 one_pos,
    eventually_le_of_tendsto_div hb0 one_pos, hH.eventually (gt_mem_nhds hc),
    eventually_gt_atTop 0] with n h ha hb hac hbc ha1 hb1 hH hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hP : 0 < (n : ℝ) * Real.exp (-lam n (a n) (b n)) := mul_pos hn' (Real.exp_pos _)
  rw [div_lt_iff₀ hP, ← mul_assoc] at hH
  refine ⟨h _ _ ha hb hac hbc hH.le, ?_⟩
  rw [one_mul] at ha1 hb1
  have h1 := M_le_mul_exp (n := n) (a := a n) (b := b n) (by exact_mod_cast ha1)
    (by exact_mod_cast hb1)
  exact h1.trans (le_mul_of_one_le_left hP.le (by linarith))

/-- **Uniform form of the estimate for `G_n`.** -/
theorem G_uniform (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (a : ℝ) ≤ c * n →
      (b : ℝ) ≤ c * n →
      (1 - ε) * (n * (1 - Real.exp (-lam n a b))) ≤ G n a b ∧
        (G n a b : ℝ) ≤ (1 + ε) * (n * (1 - Real.exp (-lam n a b))) := by
  set ε' : ℝ := ε ^ 2 / 2 with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨c1, hc1, hev⟩ := M_lower ε' hε'0
  set Λ : ℝ := Real.log (2 / ε) with hΛ
  set e0 : ℝ := c1 * Real.exp (-Λ) with he0
  have he00 : 0 < e0 := mul_pos hc1 (Real.exp_pos _)
  set c : ℝ := min (min c1 1) ((e0 / 6) ^ 2) with hcdef
  have hc : 0 < c := lt_min (lt_min hc1 one_pos) (by positivity)
  have hcc1 : c ≤ c1 := (min_le_left _ _).trans (min_le_left _ _)
  have hc1' : c ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hce : c ≤ (e0 / 6) ^ 2 := min_le_right _ _
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
  intro a b ha hb hac hbc
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  set l := lam n a b with hl
  have hl0 : 0 ≤ l := lam_nonneg _ _ _
  have hcn : c * n ≤ n := mul_le_of_le_one_left hn'.le hc1'
  have han : a ≤ n := by exact_mod_cast hac.trans hcn
  have hbn : b ≤ n := by exact_mod_cast hbc.trans hcn
  have hex : Real.exp (-l) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hE : 0 ≤ (n : ℝ) * (1 - Real.exp (-l)) := mul_nonneg hn'.le (by linarith)
  have hlow : (n : ℝ) * (1 - Real.exp (-l)) ≤ G n a b := by
    have h := M_le_mul_exp (n := n) han hbn
    rw [cast_G]
    change (M n a b : ℝ) ≤ n * Real.exp (-l) at h
    linarith
  refine ⟨le_trans (mul_le_of_le_one_left hE (by linarith)) hlow, ?_⟩
  have hmul : Real.exp (-l) * (1 + l) ≤ 1 := by
    have h1 := Real.add_one_le_exp l
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-l))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    rwa [add_comm] at h2
  rcases le_or_gt l ε with hsmall | hbig
  · have h1 : (G n a b : ℝ) ≤ (a : ℝ) * b := by exact_mod_cast G_le_mul han hbn
    have e : (a : ℝ) * b = n * l := by rw [hl, lam, mul_div_cancel₀ _ hn'.ne']
    refine h1.trans (e.le.trans ?_)
    have h2 : l ≤ (1 + ε) * (1 - Real.exp (-l)) := by
      have h3 : l ≤ (1 + l) * (1 - Real.exp (-l)) := by linarith
      exact h3.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    have := mul_le_mul_of_nonneg_left h2 hn'.le
    linarith
  rcases le_or_gt Λ l with hlarge | hmid
  · have h1 : (G n a b : ℝ) ≤ n := by
      exact_mod_cast (show G n a b ≤ n from Nat.sub_le _ _)
    have h2 : Real.exp (-l) ≤ ε / 2 := by
      have h3 : Real.exp (-l) ≤ Real.exp (-Λ) := Real.exp_le_exp.2 (by linarith)
      rwa [hΛ, Real.exp_neg (Real.log (2 / ε)), Real.exp_log (by positivity), inv_div] at h3
    have h4 : 1 ≤ (1 + ε) * (1 - Real.exp (-l)) := by
      have h5 : (1 + ε) * (1 - ε / 2) ≤ (1 + ε) * (1 - Real.exp (-l)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h6 : ε * ε ≤ ε * 1 := mul_le_mul_of_nonneg_left hε1 hε.le
      linarith
    have := mul_le_mul_of_nonneg_left h4 hn'.le
    linarith
  · have hside : ∀ a : ℕ, 1 ≤ a → (a : ℝ) ≤ c * n → Real.log (n.choose a) ≤ e0 / 2 * n := by
      intro a ha hac
      have ha' : (0 : ℝ) < a := by exact_mod_cast ha
      have han : a ≤ n := by exact_mod_cast hac.trans hcn
      refine (log_choose_le ha han).trans ?_
      refine (mul_one_add_log_mono ha' hac hcn).trans ?_
      have e : (n : ℝ) / (c * n) = 1 / c := by field_simp
      rw [e]
      have hsq : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
      have h1 : Real.log (1 / c) ≤ 2 * (1 / Real.sqrt c) := by
        have h2 : (1 : ℝ) / c = (1 / Real.sqrt c) ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt hc.le]
        rw [h2, Real.log_pow]
        have h3 := Real.log_le_sub_one_of_pos (one_div_pos.2 hsq)
        push_cast
        linarith
      have h4 : c * (1 + Real.log (1 / c)) ≤ 3 * Real.sqrt c := by
        have h5 := mul_le_mul_of_nonneg_left h1 hc.le
        have h6 : c * (2 * (1 / Real.sqrt c)) = 2 * Real.sqrt c := by
          rw [mul_one_div, mul_div_assoc']
          rw [div_eq_iff hsq.ne', mul_assoc, Real.mul_self_sqrt hc.le, mul_comm]
        have h7 : c ≤ Real.sqrt c := by
          have h8 : Real.sqrt c ≤ 1 := Real.sqrt_le_one.2 hc1'
          calc c = Real.sqrt c * Real.sqrt c := (Real.mul_self_sqrt hc.le).symm
            _ ≤ Real.sqrt c * 1 := mul_le_mul_of_nonneg_left h8 hsq.le
            _ = _ := mul_one _
        linarith
      have h9 : Real.sqrt c ≤ e0 / 6 :=
        (Real.sqrt_le_sqrt hce).trans_eq (Real.sqrt_sq (by positivity))
      have h10 := mul_le_mul_of_nonneg_right (h4.trans (by linarith : 3 * Real.sqrt c ≤ e0 / 2))
        hn'.le
      linarith
    have hH : entropy n a b ≤ c1 * n * Real.exp (-l) := by
      have h1 := hside a ha hac
      have h2 := hside b hb hbc
      have h3 : Real.exp (-Λ) ≤ Real.exp (-l) := Real.exp_le_exp.2 (by linarith)
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hc1.le hn'.le)
      have h5 : e0 * n = c1 * n * Real.exp (-Λ) := by rw [he0]; ring
      unfold entropy
      linarith
    have hcn1 : c * n ≤ c1 * n := mul_le_mul_of_nonneg_right hcc1 hn'.le
    have hM := hn a b ha hb (hac.trans hcn1) (hbc.trans hcn1) hH
    change (1 - ε') * (n * Real.exp (-l)) ≤ M n a b at hM
    rw [cast_G]
    have h1 : ε' * Real.exp (-l) ≤ ε * (1 - Real.exp (-l)) := by
      have h2 : ε / 2 ≤ 1 - Real.exp (-l) := by
        have h3 : ε ≤ (1 + l) * (1 - Real.exp (-l)) := by linarith
        have h4 : (1 + l) * (1 - Real.exp (-l)) ≥ l := by linarith
        have h5 : Real.exp (-l) * (1 + ε) ≤ 1 :=
          (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)).trans hmul
        have h6 : Real.exp (-l) * (ε / 2) ≤ 1 * (ε / 2) :=
          mul_le_mul_of_nonneg_right hex (by positivity)
        have h7 : Real.exp (-l) * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hex hε.le
        have h8 : ε * ε ≤ ε * 1 := mul_le_mul_of_nonneg_left hε1 hε.le
        have h9 : 0 ≤ Real.exp (-l) := Real.exp_nonneg _
        have h10 : Real.exp (-l) ≤ 1 - ε / 2 := by
          refine le_of_mul_le_mul_right (h5.trans ?_) (by linarith : 0 < 1 + ε)
          linarith
        linarith
      have h6 := mul_le_mul_of_nonneg_left hex hε'0.le
      have h7 := mul_le_mul_of_nonneg_left h2 hε.le
      have h8 : ε' = ε * (ε / 2) := by rw [hε']; ring
      linarith
    have := mul_le_mul_of_nonneg_left h1 hn'.le
    linarith

/-- **The prescribed-dimensions theorem, second part:** `G_n(a,b) ~ n (1 - e^{-ab/n})` for all
`a, b = o(n)`. -/
theorem tendsto_G (a b : ℕ → ℕ) (ha : ∀ᶠ n in atTop, 1 ≤ a n) (hb : ∀ᶠ n in atTop, 1 ≤ b n)
    (ha0 : Tendsto (fun n => (a n : ℝ) / n) atTop (𝓝 0))
    (hb0 : Tendsto (fun n => (b n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n => (G n (a n) (b n) : ℝ) / (n * (1 - Real.exp (-lam n (a n) (b n))))) atTop
      (𝓝 1) := by
  refine tendsto_div_one ?_ fun ε hε => ?_
  · filter_upwards [eventually_gt_atTop 0, ha, hb] with n hn ha hb
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine mul_pos hn' (sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos ?_)))
    have ha' : (0 : ℝ) < a n := by exact_mod_cast ha
    have hb' : (0 : ℝ) < b n := by exact_mod_cast hb
    exact div_pos (mul_pos ha' hb') hn'
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨c, hc, hev⟩ := G_uniform (min ε 1) hε' (min_le_right _ _)
  filter_upwards [hev, ha, hb, eventually_le_of_tendsto_div ha0 hc,
    eventually_le_of_tendsto_div hb0 hc] with n h ha hb hac hbc
  obtain ⟨h1, h2⟩ := h _ _ ha hb hac hbc
  have hE : 0 ≤ (n : ℝ) * (1 - Real.exp (-lam n (a n) (b n))) :=
    mul_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (lam_nonneg _ _ _))))
  have h3 := mul_le_mul_of_nonneg_right (min_le_left ε 1) hE
  exact ⟨le_trans (by linarith) h1, h2.trans (by linarith)⟩

end LatinSquareSymbolCoverage
