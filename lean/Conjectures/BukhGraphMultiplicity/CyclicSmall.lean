import Conjectures.BukhGraphMultiplicity.Cyclic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Fintype.Powerset

/-!
# Integer functions with small Fourier transform

For a prime `q ≥ 7` there is no nonzero function on `ZMod q` with values `0, 1, -1` whose Fourier
transform at every `a` is bounded by `|1 - ζ^a|²`.
-/

namespace BukhGraphMultiplicity

open Finset

variable {q : ℕ} [NeZero q]

theorem norm_one_sub (a : ZMod q) : ‖1 - ec a‖ ^ 2 = 2 - 2 * cc a := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  unfold cc
  linarith [ec_sq a]

/-- The transform of an indicator function. -/
theorem normSq_ind (S : Finset (ZMod q)) (a : ZMod q) :
    ‖ft (fun y => if y ∈ S then 1 else 0) a‖ ^ 2 = ∑ s ∈ S, ∑ t ∈ S, cc (a * (s - t)) := by
  rw [normSq_ft]
  have h : ∀ s t : ZMod q, (((if s ∈ S then 1 else 0 : ℤ) : ℝ) * ((if t ∈ S then 1 else 0 : ℤ) : ℝ)) *
      cc (a * (s - t)) = if s ∈ S then (if t ∈ S then cc (a * (s - t)) else 0) else 0 := by
    intro s t; split_ifs <;> simp
  simp only [h]
  have h2 : ∀ s : ZMod q, ∑ t, (if s ∈ S then (if t ∈ S then cc (a * (s - t)) else 0) else 0) =
      if s ∈ S then ∑ t ∈ S, cc (a * (s - t)) else 0 := fun s => by
    split_ifs
    · rw [Finset.sum_ite_mem, univ_inter]
    · simp
  simp only [h2]
  rw [Finset.sum_ite_mem, univ_inter]

theorem ft_compl (S : Finset (ZMod q)) {a : ZMod q} (ha : a ≠ 0) :
    ‖ft (fun y => if y ∈ Sᶜ then 1 else 0) a‖ = ‖ft (fun y => if y ∈ S then 1 else 0) a‖ := by
  rw [← norm_neg (ft (fun y => if y ∈ S then 1 else 0) a)]
  congr 1
  rw [eq_neg_iff_add_eq_zero, ft, ft, ← Finset.sum_add_distrib]
  have h0 := sum_ec a
  rw [ite_eq_right ha] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ S <;> simp [hy]

/-- Rational lower bounds for `10⁴ cos (2 π t / 7)`. -/
def low7 (t : ZMod 7) : ℤ :=
  if t = 0 then 10000 else if t = 1 ∨ t = 6 then 6230 else if t = 2 ∨ t = 5 then -2240 else -9030

theorem low7_le (t : ZMod 7) : (low7 t : ℝ) ≤ 10000 * cc t := by
  have hpi := Real.pi_pos
  have h2 : cc (2 : ZMod 7) = 2 * cc (1 : ZMod 7) ^ 2 - 1 := by rw [← cc_two_mul]; congr 1
  have h4 : cc (4 : ZMod 7) = 2 * cc (2 : ZMod 7) ^ 2 - 1 := by rw [← cc_two_mul]; congr 1
  have h3 : cc (3 : ZMod 7) = cc (4 : ZMod 7) := by rw [← cc_neg]; congr 1
  have h5 : cc (5 : ZMod 7) = cc (2 : ZMod 7) := by rw [← cc_neg]; congr 1
  have h6 : cc (6 : ZMod 7) = cc (1 : ZMod 7) := by rw [← cc_neg]; congr 1
  have hsum := sum_cc (1 : ZMod 7)
  simp only [one_mul] at hsum
  have huniv : (univ : Finset (ZMod 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  rw [huniv] at hsum
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, h6, h5, h3, cc_zero, ite_eq_right (by decide)] at hsum
  set c := cc (1 : ZMod 7) with hc
  have hhalf : 1 / 2 < c := by
    rw [hc, cc_eq, ← Real.cos_pi_div_three]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) ?_
    have : (1 : ZMod 7).val = 1 := by decide
    rw [this]; push_cast; linarith
  have hcub : 8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1 = 0 := by
    -- `1 + 2 (c₁ + c₂ + c₄) = 0` with `c₂ = 2 c² - 1`, `c₄ = 2 c₂² - 1`
    have h7 : (2 * c - 1) * (8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1) = 0 := by
      rw [h4, h2] at hsum
      linear_combination hsum
    exact (mul_eq_zero.1 h7).resolve_left (by linarith)
  have hl : 623 / 1000 ≤ c := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos (sub_pos.2 hhalf) (sub_pos.2 hcon), sq_nonneg c]
  have hu : c ≤ 624 / 1000 := by
    by_contra hcon
    push Not at hcon
    nlinarith [sq_nonneg (c - 624 / 1000), mul_pos (sub_pos.2 hhalf) (sub_pos.2 hcon)]
  have hl2 : -2240 ≤ 10000 * cc (2 : ZMod 7) := by rw [h2]; nlinarith
  have hu2 : 10000 * cc (2 : ZMod 7) ≤ -2212 := by rw [h2]; nlinarith
  have hl4 : -9030 ≤ 10000 * cc (4 : ZMod 7) := by linarith
  fin_cases t
  · change ((10000 : ℤ) : ℝ) ≤ 10000 * cc (0 : ZMod 7); rw [cc_zero]; norm_num
  · change ((6230 : ℤ) : ℝ) ≤ 10000 * cc (1 : ZMod 7); push_cast; linarith
  · change ((-2240 : ℤ) : ℝ) ≤ 10000 * cc (2 : ZMod 7); push_cast; linarith
  · change ((-9030 : ℤ) : ℝ) ≤ 10000 * cc (3 : ZMod 7); rw [h3]; push_cast; linarith
  · change ((-9030 : ℤ) : ℝ) ≤ 10000 * cc (4 : ZMod 7); push_cast; linarith
  · change ((-2240 : ℤ) : ℝ) ≤ 10000 * cc (5 : ZMod 7); rw [h5]; push_cast; linarith
  · change ((6230 : ℤ) : ℝ) ≤ 10000 * cc (6 : ZMod 7); rw [h6]; push_cast; linarith

theorem check7 : ∀ S : Finset (ZMod 7), S ≠ ∅ → #S ≤ 3 → ∃ a : ZMod 7, a ≠ 0 ∧
    20000 < ∑ s ∈ S, ∑ t ∈ S, low7 (a * (s - t)) + 2 * low7 a := by
  decide +kernel

/-- No small set has a transform bounded by `|1 - ζ^a|`. -/
theorem no_set [hp : Fact q.Prime] (hq : 7 ≤ q) (S : Finset (ZMod q)) (h1 : 1 ≤ #S)
    (h2 : 2 * #S ≤ q) (h3 : #S * (q - #S) ≤ 2 * q)
    (h : ∀ a : ZMod q, a ≠ 0 → ‖ft (fun y => if y ∈ S then 1 else 0) a‖ ^ 2 ≤ 2 - 2 * cc a) :
    False := by
  have hpi := Real.pi_pos
  simp only [normSq_ind] at h
  rcases hq.eq_or_lt with h7 | h7
  · subst h7
    obtain ⟨a, ha, hlt⟩ := check7 S (Finset.nonempty_iff_ne_empty.1 (Finset.card_pos.1 h1)) (by omega)
    have h4 := h a ha
    have h5 : ((∑ s ∈ S, ∑ t ∈ S, low7 (a * (s - t)) : ℤ) : ℝ) ≤
        10000 * ∑ s ∈ S, ∑ t ∈ S, cc (a * (s - t)) := by
      push_cast
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => low7_le _
    have h6 := low7_le a
    have h8 : (20000 : ℝ) < ((∑ s ∈ S, ∑ t ∈ S, low7 (a * (s - t)) : ℤ) : ℝ) + 2 * low7 a := by
      exact_mod_cast hlt
    linarith
  · have h8 : 11 ≤ q := by
      by_contra hcon
      have h9 : q = 8 ∨ q = 9 ∨ q = 10 := by omega
      have := hp.out
      rcases h9 with rfl | rfl | rfl <;> norm_num at this
    have hqR : (11 : ℝ) ≤ q := by exact_mod_cast h8
    have hv1 : (1 : ZMod q).val = 1 := by
      have := ZMod.val_natCast_of_lt (n := q) (a := 1) (by omega)
      simpa using this
    have hv2 : (2 : ZMod q).val = 2 := by
      have := ZMod.val_natCast_of_lt (n := q) (a := 2) (by omega)
      simpa using this
    have h10 : (1 : ZMod q) ≠ 0 := one_ne_zero
    have hc2 : 0 < cc (2 : ZMod q) := by
      rw [cc_eq, hv2]
      refine Real.cos_pos_of_mem_Ioo ⟨by have : 0 < 2 * Real.pi * (2 : ℕ) / q := by positivity
                                         linarith, ?_⟩
      rw [div_lt_iff₀ (by linarith)]; push_cast; nlinarith
    have hc1 : 1 / 2 < cc (1 : ZMod q) := by
      rw [cc_eq, hv1, ← Real.cos_pi_div_three]
      refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) ?_
      rw [div_lt_iff₀ (by linarith)]; push_cast; nlinarith
    have hcard : #S ≤ 2 := by
      by_contra hcon
      obtain ⟨u, hu⟩ : ∃ u, q = 2 * #S + u := ⟨q - 2 * #S, by omega⟩
      rw [show q - #S = #S + u by omega] at h3
      have h11 : 3 ≤ #S := by omega
      nlinarith
    rcases (show #S = 1 ∨ #S = 2 by omega) with h11 | h11
    · obtain ⟨s, rfl⟩ := Finset.card_eq_one.1 h11
      have := h 1 h10
      simp only [Finset.sum_singleton, sub_self, mul_zero, cc_zero] at this
      linarith
    · obtain ⟨s, t, hst, rfl⟩ := Finset.card_eq_two.1 h11
      have h12 : ∀ a : ZMod q, a ≠ 0 → cc (a * (s - t)) ≤ -cc a := fun a ha => by
        have h13 := h a ha
        rw [Finset.sum_pair hst, Finset.sum_pair hst, Finset.sum_pair hst, sub_self, sub_self,
          mul_zero, cc_zero, show a * (t - s) = -(a * (s - t)) by ring, cc_neg] at h13
        linarith
      have h14 := h12 1 h10
      have h15 := h12 2 (two_ne (by omega))
      rw [one_mul] at h14
      rw [cc_two_mul] at h15
      have h16 : cc (2 : ZMod q) = 2 * cc (1 : ZMod q) ^ 2 - 1 := by
        rw [← cc_two_mul, mul_one]
      nlinarith

/-- **Second rigidity statement.** -/
theorem no_small [hp : Fact q.Prime] (hq : 7 ≤ q) (G : ZMod q → ℤ) (hG : ∀ y, |G y| ≤ 1)
    (hne : ∃ y, G y ≠ 0) (h : ∀ a, ‖ft G a‖ ≤ 2 - 2 * cc a) : False := by
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hsum : ∑ y, G y = 0 := by
    have := h 0
    rw [cc_zero, ft_zero, Complex.norm_intCast] at this
    have h1 : |((∑ y, G y : ℤ) : ℝ)| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    exact_mod_cast abs_eq_zero.1 h1
  -- a primitive
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ZMod q → ℤ, ∀ y, G y = n₀ y - n₀ (y + 1) := by
    refine ⟨fun y => -∑ k ∈ range y.val, G (k : ZMod q), fun y => ?_⟩
    beta_reduce
    have hy : ((y.val : ℕ) : ZMod q) = y := by rw [ZMod.natCast_val, ZMod.cast_id]
    have h1 : ∑ k ∈ range (y.val + 1), G (k : ZMod q) = ∑ k ∈ range y.val, G (k : ZMod q) + G y := by
      rw [Finset.sum_range_succ, hy]
    by_cases hlt : y.val + 1 < q
    · have h2 : (y + 1).val = y.val + 1 := by
        rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_one'' (by omega : q ≠ 1)]
        exact hlt
      rw [h2, h1]; ring
    · have h3 : y.val + 1 = q := by have := ZMod.val_lt y; omega
      have h4 : y + 1 = 0 := by
        rw [← hy]
        have : ((y.val + 1 : ℕ) : ZMod q) = 0 := by rw [h3]; exact ZMod.natCast_self q
        exact_mod_cast this
      have h5 : ∑ k ∈ range q, G (k : ZMod q) = 0 := by
        rw [← hsum]
        refine Finset.sum_bij (fun k _ => (k : ZMod q)) (fun _ _ => mem_univ _) ?_ ?_ fun _ _ => rfl
        · intro a ha b hb hab
          have := congrArg ZMod.val hab
          rwa [ZMod.val_natCast_of_lt (mem_range.1 ha), ZMod.val_natCast_of_lt (mem_range.1 hb)] at this
        · intro b _
          exact ⟨b.val, mem_range.2 (ZMod.val_lt b), by rw [ZMod.natCast_val, ZMod.cast_id]⟩
      rw [h3, h5] at h1
      rw [h4, ZMod.val_zero, Finset.range_zero, Finset.sum_empty]
      linarith
  set c := (∑ y, n₀ y) / (q : ℤ) with hc
  set n : ZMod q → ℤ := fun y => n₀ y - c with hn
  have hGn : ∀ y, G y = n y - n (y + 1) := fun y => by rw [hn₀]; simp only [hn]; ring
  have hM : ∑ y, n y = (∑ y, n₀ y) % (q : ℤ) := by
    simp only [hn, Finset.sum_sub_distrib]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Int.emod_def]
  have hM0 : 0 ≤ ∑ y, n y := by rw [hM]; exact Int.emod_nonneg _ (by omega)
  have hMq : ∑ y, n y < q := by rw [hM]; exact Int.emod_lt_of_pos _ (by omega)
  have hft : ∀ a : ZMod q, a ≠ 0 → ‖ft n a‖ ^ 2 ≤ 2 - 2 * cc a := fun a ha => by
    have h1 : ft G a = ft n a * (1 - ec (-a)) := by
      have h2 : ft G a = ft n a - ft (fun y => n (y + 1)) a := by
        simp only [ft, ← Finset.sum_sub_distrib, hGn]
        refine Finset.sum_congr rfl fun y _ => ?_
        push_cast; ring
      rw [h2, ft_shift, mul_one]; ring
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (h a) 2
    rw [h1, norm_mul, mul_pow, norm_one_sub, cc_neg] at h3
    have h4 : 0 < 2 - 2 * cc a := by linarith [cc_lt_one ha]
    refine le_of_mul_le_mul_right ?_ h4
    calc _ ≤ _ := h3
      _ = _ := by ring
  set M := ∑ y, n y with hMdef
  have hE : (q : ℝ) * ∑ y, (n y : ℝ) ^ 2 ≤ M ^ 2 + 2 * q := by
    rw [← parseval, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod q)), ft_zero, Complex.norm_intCast,
      sq_abs]
    have h1 : ∑ a ∈ univ.erase (0 : ZMod q), ‖ft n a‖ ^ 2 ≤ ∑ a ∈ univ.erase (0 : ZMod q), (2 - 2 * cc a) :=
      Finset.sum_le_sum fun a ha => hft a (Finset.ne_of_mem_erase ha)
    have h2 : ∑ a ∈ univ.erase (0 : ZMod q), (2 - 2 * cc a) = 2 * q := by
      have h3 := Finset.add_sum_erase univ (fun a : ZMod q => 2 - 2 * cc a) (mem_univ 0)
      have h4 := sum_cc (1 : ZMod q)
      simp only [one_mul, ite_eq_right (one_ne_zero (α := ZMod q))] at h4
      rw [cc_zero, Finset.sum_sub_distrib (s := (univ : Finset (ZMod q))), ← Finset.mul_sum, h4] at h3
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h3
      linarith
    linarith
  have hEZ : (q : ℤ) * ∑ y, n y ^ 2 ≤ M ^ 2 + 2 * q := by exact_mod_cast hE
  have hqZ : (7 : ℤ) ≤ q := by exact_mod_cast hq
  rcases hM0.eq_or_lt with hz | hpos
  · -- total `0`
    rw [← hz] at hEZ
    have hsq : ∑ y, n y ^ 2 ≤ 2 := by nlinarith
    have hex : ∃ a, n a ≠ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨y, hy⟩ := hne
      exact hy (by rw [hGn, hcon, hcon, sub_zero])
    have ha : ∃ a, 1 ≤ n a := by
      by_contra hcon
      push Not at hcon
      have h1 := (Finset.sum_eq_zero_iff_of_nonpos fun a _ => (by have := hcon a; omega : n a ≤ 0)).1 hz.symm
      obtain ⟨a, ha⟩ := hex
      exact ha (h1 a (mem_univ a))
    have hb : ∃ b, n b ≤ -1 := by
      by_contra hcon
      push Not at hcon
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => (by have := hcon a; omega : 0 ≤ n a)).1 hz.symm
      obtain ⟨a, ha⟩ := hex
      exact ha (h1 a (mem_univ a))
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    have hab : a ≠ b := fun h' => by rw [h'] at ha; omega
    have hsplit : ∑ y, n y ^ 2 = n a ^ 2 + (n b ^ 2 + ∑ y ∈ (univ.erase a).erase b, n y ^ 2) := by
      rw [Finset.add_sum_erase _ (fun y => n y ^ 2) (mem_erase.2 ⟨hab.symm, mem_univ b⟩),
        Finset.add_sum_erase _ (fun y => n y ^ 2) (mem_univ a)]
    have hrest0 : 0 ≤ ∑ y ∈ (univ.erase a).erase b, n y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hna2 : 1 ≤ n a ^ 2 := by nlinarith
    have hnb2 : 1 ≤ n b ^ 2 := by nlinarith
    have hna : n a = 1 := by nlinarith
    have hnb : n b = -1 := by nlinarith
    have hrest : ∑ y ∈ (univ.erase a).erase b, n y ^ 2 = 0 := by omega
    have hoth : ∀ y, y ≠ a → y ≠ b → n y = 0 := fun y h1 h2 => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hrest y
        (mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, mem_univ y⟩⟩)
      simpa using this
    have hnrep : ∀ y, (n y : ℂ) = (if y = a then 1 else 0) - if y = b then 1 else 0 := fun y => by
      by_cases h1 : y = a
      · subst h1; simp [hna, hab]
      · by_cases h2 : y = b
        · subst h2; simp [hnb, h1]
        · simp [hoth y h1 h2, h1, h2]
    have hk0 : a - b ≠ 0 := sub_ne_zero.2 hab
    -- compare characters
    have hcmp : cc (1 : ZMod q) ≤ cc (a - b) := by
      have h1 := hft 1 one_ne_zero
      have h2 : ft n 1 = ec b * (ec (a - b) - 1) := by
        rw [mul_sub, ← ec_add, add_sub_cancel, mul_one, ft]
        simp only [hnrep, sub_mul, Finset.sum_sub_distrib, one_mul, ite_mul, zero_mul]
        simp
      rw [h2, norm_mul, norm_ec, one_mul, ← norm_neg, neg_sub, norm_one_sub] at h1
      linarith
    have hval : (a - b).val = 1 ∨ (a - b).val + 1 = q := by
      by_contra hcon
      have h1 : (a - b).val ≠ 0 := fun h' => hk0 ((ZMod.val_eq_zero _).1 h')
      have h2 := ZMod.val_lt (a - b)
      have h3 := cc_le_cos (a - b) 2 (by omega) (by omega)
      have h4 : (1 : ZMod q).val = 1 := ZMod.val_one'' (by omega)
      rw [cc_eq 1, h4] at hcmp
      have h5 : Real.cos (2 * Real.pi * (2 : ℕ) / q) < Real.cos (2 * Real.pi * (1 : ℕ) / q) := by
        have hpi := Real.pi_pos
        have hq7 : (7 : ℝ) ≤ q := by exact_mod_cast hq
        refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
        · rw [div_le_iff₀ hqR]; push_cast; nlinarith
        · push_cast; gcongr; nlinarith
      linarith
    rcases hval with h1 | h1
    · have h2 : a = b + 1 := by
        have : a - b = 1 := by
          have h3 : (((a - b).val : ℕ) : ZMod q) = a - b := by rw [ZMod.natCast_val, ZMod.cast_id]
          rw [← h3, h1, Nat.cast_one]
        rw [← this]; ring
      have h3 := hG b
      rw [hGn, ← h2, hna, hnb] at h3
      norm_num at h3
    · have h2 : b = a + 1 := by
        have : a - b + 1 = 0 := by
          have h3 : (((a - b).val : ℕ) : ZMod q) = a - b := by rw [ZMod.natCast_val, ZMod.cast_id]
          have h4 : (((a - b).val + 1 : ℕ) : ZMod q) = 0 := by rw [h1]; exact ZMod.natCast_self q
          rw [Nat.cast_add, h3, Nat.cast_one] at h4; exact h4
        linear_combination -this
      have h3 := hG a
      rw [hGn, ← h2, hna, hnb] at h3
      norm_num at h3
  · -- positive total: `n` is an indicator function
    have hn2 : ∀ y, 0 ≤ n y ^ 2 - n y := fun y => by
      have : n y ≤ 0 ∨ 1 ≤ n y := by omega
      rcases this with h1 | h1 <;> nlinarith
    have hsum2 : ∑ y, (n y ^ 2 - n y) = ∑ y, n y ^ 2 - M := by rw [Finset.sum_sub_distrib]
    have h01 : ∀ y, n y = 0 ∨ n y = 1 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨y, h0, h1⟩ := hcon
      have h2 : 2 ≤ n y ^ 2 - n y := by
        have : n y ≤ -1 ∨ 2 ≤ n y := by omega
        rcases this with h3 | h3 <;> nlinarith
      have h3 := Finset.single_le_sum (f := fun y => n y ^ 2 - n y) (fun y _ => hn2 y) (mem_univ y)
      simp only [hsum2] at h3
      have h4 : M + 2 ≤ ∑ y, n y ^ 2 := by omega
      nlinarith [mul_le_mul_of_nonneg_left h4 (by omega : (0 : ℤ) ≤ q), mul_pos hpos (sub_pos.2 hMq)]
    set S : Finset (ZMod q) := univ.filter fun y => n y = 1 with hS
    have hnS : n = fun y => if y ∈ S then 1 else 0 := by
      funext y
      rcases h01 y with h1 | h1 <;> simp [hS, h1]
    have hMS : M = #S := by
      rw [hMdef, hnS]; simp
    have hS2 : ∑ y, n y ^ 2 = M := by
      rw [hMdef]
      exact Finset.sum_congr rfl fun y _ => by rcases h01 y with h1 | h1 <;> simp [h1]
    rw [hS2, hMS] at hEZ
    rw [hMS] at hpos hMq
    have hSq : #S < q := by exact_mod_cast hMq
    have hS0 : 0 < #S := by exact_mod_cast hpos
    rw [hnS] at hft
    have hprod : #S * (q - #S) ≤ 2 * q := by
      zify [hSq.le]; nlinarith
    by_cases hhalf : 2 * #S ≤ q
    · exact no_set hq S hS0 hhalf hprod hft
    · have hcc : #Sᶜ = q - #S := by rw [Finset.card_compl, ZMod.card]
      refine no_set hq Sᶜ (by omega) (by omega) ?_ fun a ha => ?_
      · rw [hcc, show q - (q - #S) = #S by omega, mul_comm]; exact hprod
      · rw [ft_compl S ha]; exact hft a ha

end BukhGraphMultiplicity
