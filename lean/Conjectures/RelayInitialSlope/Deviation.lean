import Conjectures.RelayInitialSlope.Clt

/-!
# Two estimates from the central limit theorem

The mean overshoot of a sum above a level of `a` standard deviations, and the probability that one sum
is above the level while a second sum, not equal to the first, is still one standard deviation below.
-/

open Finset Filter Topology
open scoped Classical

namespace RelayInitialSlope

lemma clip_le (a h s : ℝ) (hh : 0 ≤ h) (K : ℕ) :
    min (max (s - a) 0) (K * h) ≤ h * ∑ m ∈ range K, if a + m * h ≤ s then 1 else 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, mul_add]
    by_cases hs : a + K * h ≤ s
    · rw [ite_eq_left hs, mul_one]
      refine le_trans ?_ (add_le_add_left ih h)
      rw [← min_add_add_right]
      refine min_le_min (by linarith) (le_of_eq ?_)
      push_cast; ring
    · rw [ite_eq_right hs, mul_zero, add_zero]
      refine le_trans ?_ ih
      push Not at hs
      have h1 : max (s - a) 0 ≤ K * h := max_le (by linarith) (by positivity)
      rw [min_eq_left h1]
      exact min_le_left _ _

lemma max_le_clip {a h s : ℝ} (ha : 0 ≤ a) (hh : 0 < h) {K : ℕ} (hK : 0 < K) :
    max (s - a) 0 ≤ h * (∑ m ∈ range K, if a + m * h ≤ s then 1 else 0) + s ^ 2 / (K * h) := by
  have hKh : 0 < K * h := by positivity
  have h1 := clip_le a h s hh.le K
  have h2 : 0 ≤ s ^ 2 / (K * h) := by positivity
  by_cases h3 : max (s - a) 0 ≤ K * h
  · rw [min_eq_left h3] at h1; linarith
  · push Not at h3
    have h4 : K * h < s - a := by
      rcases lt_max_iff.1 h3 with h | h
      · exact h
      · linarith
    have h5 : max (s - a) 0 ≤ s := max_le (by linarith) (by linarith)
    have h6 : s ≤ s ^ 2 / (K * h) := by
      rw [le_div_iff₀ hKh]; nlinarith
    have h7 : 0 ≤ h * ∑ m ∈ range K, (if a + m * h ≤ s then 1 else 0 : ℝ) :=
      mul_nonneg hh.le (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    linarith

variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}

/-- **The mean overshoot.** -/
lemma overshoot (hp : IsLaw p) {f : Ω → ℝ} (h0 : ∑ ω, p ω * f ω = 0) {σ : ℝ} (hσ : 0 < σ)
    (hv : ∑ ω, p ω * f ω ^ 2 = σ ^ 2) {a : ℝ} (ha : 1 ≤ a) :
    ∀ᶠ n : ℕ in atTop, ∑ ω : Fin n → Ω, piLaw (fun _ => p) ω *
      max (∑ t, f (ω t) - a * (σ * √n)) 0 ≤ σ * √n * (4 * Q a / a) := by
  have a0 : 0 < a := by linarith
  have q0 := Q_pos a
  obtain ⟨K, hK⟩ := exists_nat_gt (a ^ 2 / Q a)
  have K0 : 0 < K := by
    have : (0 : ℝ) < K := lt_of_le_of_lt (by positivity) hK
    exact_mod_cast this
  have K0' : (0 : ℝ) < K := by exact_mod_cast K0
  have hsq : √(σ ^ 2) = σ := Real.sqrt_sq hσ.le
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ m ∈ range K,
      tailP p f n ((a + m * (1 / a)) * σ) ≤ Q a * (1 / 2) ^ m + Q a / K := by
    rw [eventually_all_finset]
    intro m _
    filter_upwards [(clt_tail hp h0 hv ((a + m * (1 / a)) * σ) (ε := Q a / K) (by positivity)).1]
      with n hn
    refine hn.trans (add_le_add_left ?_ _)
    refine (gaussian_le_Q (y := a + m * (1 / a)) (by positivity) (by rw [hsq]; linarith)).trans ?_
    refine (Q_add_le (by positivity)).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ q0.le
    have e : -(a * (m * (1 / a))) = m * (-1 : ℝ) := by field_simp
    rw [e, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ m
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by have := Real.add_one_le_exp (1 : ℝ); linarith)
  filter_upwards [h1, eventually_gt_atTop 0] with n hn hn0
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn0
  have r0 : 0 < σ * √n := mul_pos hσ (Real.sqrt_pos.2 n0)
  set r := σ * √n with hr
  have hl := piLaw_isLaw fun _ : Fin n => hp
  have h2 : ∀ ω : Fin n → Ω, piLaw (fun _ => p) ω * max (∑ t, f (ω t) - a * r) 0 ≤
      r * (1 / a) * ∑ m ∈ range K, (if (a + m * (1 / a)) * σ * √n ≤ ∑ t, f (ω t) then
        piLaw (fun _ => p) ω else 0) +
      piLaw (fun _ => p) ω * (∑ t, f (ω t)) ^ 2 * (a / (K * r)) := by
    intro ω
    set S := ∑ t, f (ω t)
    have h3 := max_le_clip (a := a) (h := 1 / a) (s := S / r) a0.le (by positivity) K0
    have h4 : max (S - a * r) 0 = r * max (S / r - a) 0 := by
      rw [mul_max_of_nonneg _ _ r0.le, mul_zero, mul_sub, mul_div_cancel₀ _ r0.ne', mul_comm a r]
    have h5 : ∀ m : ℕ, ((a + m * (1 / a)) * σ * √n ≤ S ↔ a + m * (1 / a) ≤ S / r) := fun m => by
      rw [le_div_iff₀ r0, hr, mul_assoc]
    simp only [h5]
    rw [h4]
    have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 r0.le) (hl.nonneg ω)
    refine h6.trans_eq ?_
    have h7 : ∑ m ∈ range K, (if a + m * (1 / a) ≤ S / r then piLaw (fun _ => p) ω else 0) =
        piLaw (fun _ => p) ω * ∑ m ∈ range K, if a + m * (1 / a) ≤ S / r then 1 else 0 := by
      rw [mul_sum]; exact sum_congr rfl fun m _ => by split_ifs <;> simp
    rw [h7]
    field_simp
  refine (sum_le_sum fun ω _ => h2 ω).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_comm, ← sum_mul, sum_sq hp h0, hv]
  have h8 : ∑ m ∈ range K, ∑ ω : Fin n → Ω, (if (a + m * (1 / a)) * σ * √n ≤ ∑ t, f (ω t) then
      piLaw (fun _ => p) ω else 0) ≤ Q a * 2 + Q a := by
    refine (sum_le_sum hn).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ K0'.ne']
    refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ q0.le) _
    have h9 := geom_sum_eq (x := (1 / 2 : ℝ)) (by norm_num) K
    rw [h9]
    have : (0 : ℝ) < (1 / 2) ^ K := by positivity
    rw [div_le_iff_of_neg (by norm_num)]
    linarith
  have h10 : n * σ ^ 2 * (a / (K * r)) ≤ r * (Q a / a) := by
    have e : (n : ℝ) * σ ^ 2 = r ^ 2 := by rw [hr, mul_pow, Real.sq_sqrt n0.le]; ring
    rw [e]
    have h11 : a / K ≤ Q a / a := by
      rw [div_lt_iff₀ q0] at hK
      rw [div_le_div_iff₀ K0' a0]; nlinarith
    have h12 : r ^ 2 * (a / (K * r)) = r * (a / K) := by field_simp
    rw [h12]
    exact mul_le_mul_of_nonneg_left h11 r0.le
  have h13 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ r * (1 / a))
  have h14 : r * (1 / a) * (Q a * 2 + Q a) + r * (Q a / a) = r * (4 * Q a / a) := by field_simp; ring
  linarith

/-- The constant in the lower tail estimate. -/
noncomputable def cQ : ℝ := Real.exp (-3) / 2

lemma cQ_pos : 0 < cQ := by unfold cQ; positivity

/-- **The joint tail.** -/
lemma joint_tail (hp : IsLaw p) {f g : Ω → ℝ} (f0 : ∑ ω, p ω * f ω = 0) (g0 : ∑ ω, p ω * g ω = 0)
    {σ : ℝ} (hσ : 0 < σ) (fv : ∑ ω, p ω * f ω ^ 2 = σ ^ 2) (gv : ∑ ω, p ω * g ω ^ 2 = σ ^ 2)
    (hfg : 0 < ∑ ω, p ω * (f ω - g ω) ^ 2) :
    ∃ A, 1 ≤ A ∧ ∀ a, A ≤ a → ∀ᶠ n : ℕ in atTop, cQ / 2 * Q a ≤ ∑ ω : Fin n → Ω,
      if ∑ t, f (ω t) ≤ (a - 1) * (σ * √n) ∧ (a + 1 / a) * (σ * √n) ≤ ∑ t, g (ω t) then
        piLaw (fun _ => p) ω else 0 := by
  set v := ∑ ω, p ω * (f ω + g ω) ^ 2 with hv
  have hv4 : v < (2 * σ) ^ 2 := by
    have : v + ∑ ω, p ω * (f ω - g ω) ^ 2 = 2 * ∑ ω, p ω * f ω ^ 2 + 2 * ∑ ω, p ω * g ω ^ 2 := by
      rw [hv, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun ω _ => by ring
    rw [fv, gv] at this; nlinarith
  have hs : √v < 2 * σ := (Real.sqrt_lt' (by linarith)).2 hv4
  have c0 := cQ_pos
  refine ⟨max 1 (max (3 * σ / (2 * σ - √v)) (-Real.log (cQ / 4))), le_max_left _ _, fun a ha => ?_⟩
  have a1 : 1 ≤ a := (le_max_left _ _).trans ha
  have a2 : 3 * σ / (2 * σ - √v) ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
  have a3 : -Real.log (cQ / 4) ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
  have a0 : 0 < a := by linarith
  have q0 := Q_pos a
  have hQ1 : Q (a + 1) ≤ cQ / 4 * Q a := by
    refine (Q_add_le zero_le_one).trans (mul_le_mul_of_nonneg_right ?_ q0.le)
    rw [mul_one, ← Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hε : 0 < cQ / 8 * Q a := by positivity
  have s0 : ∑ ω, p ω * (f ω + g ω) = 0 := by simp only [mul_add, sum_add_distrib, f0, g0, add_zero]
  have hthr : √v * (a + 1) ≤ (2 * a - 1 + 1 / a) * σ := by
    rw [div_le_iff₀ (by linarith)] at a2
    have : 0 < 1 / a * σ := by positivity
    nlinarith
  have e1 := (clt_tail hp g0 gv ((a + 1 / a) * σ) hε).2
  have e2 := (clt_tail hp s0 hv.symm ((2 * a - 1 + 1 / a) * σ) hε).1
  filter_upwards [e1, e2] with n h1 h2
  have hl := piLaw_isLaw fun _ : Fin n => hp
  have h3 : Q (a + 1 / a) ≤ (ProbabilityTheory.gaussianReal 0 (σ ^ 2).toNNReal).real
      (Set.Ioi ((a + 1 / a) * σ)) := by
    have := Q_le_gaussian (v := σ ^ 2) (y := a + 1 / a) (by positivity)
    rwa [Real.sqrt_sq hσ.le, mul_comm σ] at this
  have h4 := gaussian_le_Q (v := v) (c := (2 * a - 1 + 1 / a) * σ) (y := a + 1)
    (by have : 0 < 1 / a := by positivity
        exact mul_pos (by linarith) hσ) hthr
  have h5 : cQ * Q a ≤ Q (a + 1 / a) := Q_lower a1
  have h6 : tailP p g n ((a + 1 / a) * σ) - tailP p (fun ω => f ω + g ω) n ((2 * a - 1 + 1 / a) * σ) ≤
      ∑ ω : Fin n → Ω, if ∑ t, f (ω t) ≤ (a - 1) * (σ * √n) ∧
        (a + 1 / a) * (σ * √n) ≤ ∑ t, g (ω t) then piLaw (fun _ => p) ω else 0 := by
    unfold tailP
    rw [← sum_sub_distrib]
    refine sum_le_sum fun ω _ => ?_
    have n0 := hl.nonneg ω
    rw [sum_add_distrib, mul_assoc, mul_assoc]
    by_cases b1 : (a + 1 / a) * (σ * √n) ≤ ∑ t, g (ω t)
    · by_cases b2 : ∑ t, f (ω t) ≤ (a - 1) * (σ * √n)
      · have hB : ∑ t, f (ω t) ≤ (a - 1) * (σ * √n) ∧ (a + 1 / a) * (σ * √n) ≤ ∑ t, g (ω t) :=
          ⟨b2, b1⟩
        rw [ite_eq_left b1, ite_eq_left hB]
        split_ifs <;> linarith
      · push Not at b2
        have b3 : (2 * a - 1 + 1 / a) * (σ * √n) ≤ ∑ t, f (ω t) + ∑ t, g (ω t) := by nlinarith
        rw [ite_eq_left b1, ite_eq_left b3, sub_self]
        split_ifs <;> simp [n0]
    · have hB : ¬(∑ t, f (ω t) ≤ (a - 1) * (σ * √n) ∧
          (a + 1 / a) * (σ * √n) ≤ ∑ t, g (ω t)) := fun h => b1 h.2
      rw [ite_eq_right b1, ite_eq_right hB]
      split_ifs <;> linarith
  linarith

end RelayInitialSlope
