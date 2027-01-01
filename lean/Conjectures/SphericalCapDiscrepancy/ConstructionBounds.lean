import Conjectures.SphericalCapDiscrepancy.Local
import Conjectures.SphericalCapDiscrepancy.Zeros

/-!
# Estimates used by the construction

The integral of `H` for a tuple, the comparisons of the two edge terms on the bounding
circle, and the elementary arithmetic of Section 5 of the written proof.
-/

namespace SphericalCapDiscrepancy

open Real Polynomial Set MeasureTheory intervalIntegral

variable {n : ℕ}

/-- For a tuple, `∫ H` is `log P(X)` up to the universal constant. -/
lemma integral_Hp_of_tuple {p : ℂ[X]} {X : Fin n → S2}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1,
      Jt n p t = -Hf (fun i => height south (X i)) (log (Pmax X) - n * log 2) t)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ∫ t in a..b, Hp n p t
      = ∫ t in a..b, Hf (fun i => height south (X i)) (log (Pmax X) - n * log 2) t := by
  refine integral_congr_ae ?_
  filter_upwards [(countable_singleton (1 : ℝ)).ae_notMem volume] with t t1 htm
  have hm : t ∈ Ioo (0 : ℝ) 1 := by
    have h1 : min a b < t := htm.1
    have h2 : t ≤ max a b := htm.2
    exact ⟨lt_of_le_of_lt (le_min ha.1 hb.1) h1,
      lt_of_le_of_ne (h2.trans (max_le ha.2 hb.2)) t1⟩
  rw [Hp, h t hm, neg_neg]

lemma integral_Hp_total {p : ℂ[X]} {X : Fin n → S2}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1,
      Jt n p t = -Hf (fun i => height south (X i)) (log (Pmax X) - n * log 2) t) :
    ∫ t in (0 : ℝ)..1, Hp n p t = log (Pmax X) - n * (log 2 - 1 / 2) := by
  rw [integral_Hp_of_tuple h (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one),
    integral_Hf (fun i => ⟨height_nonneg _ _, height_le_one _ _⟩)]
  ring

lemma Nk_le_Nk {k k' : ℕ} (h : n ≤ 2 * k) (hk : k ≤ k') (hk' : k' ≤ n) (hn : 1 ≤ n) :
    Nk n k ≤ Nk n k' := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have kn : k ≤ n := hk.trans hk'
  set t : ℝ := (k : ℝ) / n with ht
  have tI : t ∈ Icc (0 : ℝ) 1 := frac_mem kn
  have le1 : em n k' t ≤ 1 :=
    (em_le_gauss hn hk' tI).trans (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  rw [em, div_le_one (Nk_pos hk')] at le1
  refine le_trans ?_ le1
  have half : 1 - t ≤ t := by
    have : (1 : ℝ) / 2 ≤ t := by
      rw [ht, div_le_div_iff₀ two_pos hn', one_mul]
      exact_mod_cast (show n ≤ k * 2 by omega)
    linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have e : n - k = (n - (k + d)) + d := by omega
  rw [Nk, ← ht, e, pow_add, pow_add]
  have := pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt half) d
  have := mul_le_mul_of_nonneg_left this
    (show 0 ≤ √t ^ k * √(1 - t) ^ (n - (k + d)) by positivity)
  linarith

/-- The three comparisons of the edge terms on the circle `t₁ = (c + w) / n`. -/
lemma edge_terms (hn : 1 ≤ n) {c q w : ℕ} (hc : c = n / 2) (w1 : 1 ≤ w) (hq : 2 * w ≤ q)
    (hqn : 4 * (q + 6 * w) ≤ n) {E : ℝ} (hE : exp (-((w : ℝ) ^ 2 / n)) ≤ E) :
    let t : ℝ := ((c : ℝ) + w) / n
    em n (c + q + w) t ≤ em n (c + q) t * E ∧
    em n (c - q - w) t ≤ em n (c - q) t * E ∧
    em n (c - q) t ≤ em n (c + q) t * E := by
  intro t
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have c2 : 2 * c ≤ n := by omega
  have c2' : n ≤ 2 * c + 1 := by omega
  have cq : q + w < c := by omega
  have cqn : c + q + w < n := by omega
  have tI : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (by exact_mod_cast (show 0 < c + w by omega)) hn', ?_⟩
    rw [div_lt_one hn']
    exact_mod_cast (show c + w < n by omega)
  have nt : (n : ℝ) * t = c + w := by
    simp only [t]; field_simp
  have qR : 2 * (w : ℝ) ≤ q := by exact_mod_cast hq
  have wR : (1 : ℝ) ≤ w := by exact_mod_cast w1
  have cqR : (q : ℝ) + w ≤ c := by exact_mod_cast cq.le
  have e1 : (((c - q - w : ℕ)) : ℝ) = c - q - w := by
    rw [show c - q - w = c - (q + w) by omega, Nat.cast_sub cq.le]; push_cast; ring
  have e2 : (((c - q : ℕ)) : ℝ) = c - q := by
    rw [Nat.cast_sub (by omega)]
  have decay : ∀ x : ℝ, (w : ℝ) ^ 2 ≤ x → exp (-(x / n)) ≤ E := fun x h =>
    le_trans (exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right h hn'.le))) hE
  have em0 : ∀ k, k ≤ n → 0 ≤ em n k t := fun k hk =>
    div_nonneg (by positivity) (Nk_pos hk).le
  refine ⟨?_, ?_, ?_⟩
  · refine (em_ratio_le hn tI (a := c + q) (b := c + q + w) (by omega) (by omega) (by omega)
      cqn (Or.inl ⟨?_, by omega⟩)).trans
      (mul_le_mul_of_nonneg_left (decay _ ?_) (em0 _ (by omega)))
    · rw [nt]; push_cast; linarith
    · rw [nt]; push_cast; nlinarith
  · refine (em_ratio_le hn tI (a := c - q) (b := c - q - w) (by omega) (by omega) (by omega)
      (by omega) (Or.inr ⟨?_, by omega⟩)).trans
      (mul_le_mul_of_nonneg_left (decay _ ?_) (em0 _ (by omega)))
    · rw [nt, e2]; linarith
    · rw [nt, e1, e2]; nlinarith
  have hk1 : c - q ≤ n := by omega
  have hk2 : c + q ≤ n := by omega
  have NN : Nk n (c + q) ≤ Nk n (c - q) := by
    have a := Nk_le_Nk (n := n) (k := c + q) (k' := n - (c - q)) (by omega) (by omega)
      (by omega) hn
    refine a.trans_eq ?_
    unfold Nk
    rw [Nat.cast_sub hk1]
    have e3 : ((n : ℝ) - ((c - q : ℕ) : ℝ)) / n = 1 - ((c - q : ℕ) : ℝ) / n := by
      field_simp
    rw [e3, sub_sub_cancel, show n - (n - (c - q)) = c - q by omega]
    ring
  have t1 : 0 < 1 - t := by linarith [tI.2]
  have gap : (w : ℝ) / n ≤ 2 * t - 1 := by
    have : (n : ℝ) ≤ 2 * c + 1 := by exact_mod_cast c2'
    rw [div_le_iff₀ hn', show (2 * t - 1) * n = 2 * (n * t) - n by ring, nt]
    linarith
  have ratio : 1 - t ≤ t * exp (-((w : ℝ) / n)) := by
    have a : (2 * t - 1) ≤ (2 * t - 1) / t := by
      rw [le_div_iff₀ tI.1]
      have : 0 ≤ 2 * t - 1 := le_trans (by positivity) gap
      nlinarith [tI.2]
    have b := add_one_le_exp (-((2 * t - 1) / t))
    have d : exp (-((2 * t - 1) / t)) ≤ exp (-((w : ℝ) / n)) :=
      exp_le_exp.2 (neg_le_neg (gap.trans a))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left d tI.1.le)
    have e : t * (-((2 * t - 1) / t) + 1) = 1 - t := by
      have := tI.1.ne'
      field_simp
      ring
    have := mul_le_mul_of_nonneg_left b tI.1.le
    linarith
  have sq : √(1 - t) ^ 2 ≤ √t ^ 2 * exp (-((w : ℝ) / n)) := by
    rw [sq_sqrt t1.le, sq_sqrt tI.1.le]; exact ratio
  have pw : √(1 - t) ^ (2 * q) ≤ √t ^ (2 * q) * E := by
    have a := pow_le_pow_left₀ (sq_nonneg _) sq q
    rw [mul_pow, ← pow_mul, ← pow_mul] at a
    refine a.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← exp_nat_mul]
    have e : (q : ℝ) * -((w : ℝ) / n) = -(q * w / n) := by ring
    rw [e]
    refine decay _ ?_
    nlinarith
  have s1 : n - (c - q) = (n - (c + q)) + 2 * q := by omega
  have s2 : c + q = (c - q) + 2 * q := by omega
  have E0 : 0 ≤ E := (exp_pos _).le.trans hE
  have key : √t ^ (c - q) * √(1 - t) ^ (n - (c - q))
      ≤ √t ^ (c + q) * √(1 - t) ^ (n - (c + q)) * E := by
    rw [s1, pow_add, show √t ^ (c + q) = √t ^ (c - q) * √t ^ (2 * q) by rw [← pow_add, ← s2]]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pw
      (by positivity)) (by positivity)) (le_of_eq (by ring))
  unfold em
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (Nk_pos hk1) (Nk_pos hk2)]
  exact mul_le_mul key NN (Nk_pos hk2).le (mul_nonneg (by positivity) E0)

lemma integral_sq_abs {L q : ℝ} (hL : 0 ≤ L) :
    ∫ y in -L..L, (q - |y|) ^ 2 = 2 * ((q ^ 3 + (L - q) ^ 3) / 3) := by
  have half : ∫ y in (0 : ℝ)..L, (q - |y|) ^ 2 = (q ^ 3 + (L - q) ^ 3) / 3 := by
    have e : ∫ y in (0 : ℝ)..L, (q - |y|) ^ 2 = ∫ y in (0 : ℝ)..L, (q - y) ^ 2 := by
      refine integral_congr fun y hy => ?_
      rw [uIcc_of_le hL] at hy
      simp only [abs_of_nonneg hy.1]
    rw [e, intervalIntegral.integral_comp_sub_left (fun y => y ^ 2) q, integral_pow]
    norm_num
    ring
  have c : Continuous fun y : ℝ => (q - |y|) ^ 2 := by fun_prop
  have neg : ∫ y in -L..0, (q - |y|) ^ 2 = ∫ y in (0 : ℝ)..L, (q - |y|) ^ 2 := by
    have h := intervalIntegral.integral_comp_neg (fun y : ℝ => (q - |y|) ^ 2) (a := 0) (b := L)
    simp only [abs_neg, neg_zero] at h
    exact h.symm
  rw [← integral_add_adjacent_intervals (c.intervalIntegrable _ 0) (c.intervalIntegrable 0 _),
    neg, half]
  ring

lemma small_of_mul_le {lam E K : ℝ} (l0 : 0 < lam) (K100 : 100 ≤ K) (Klam : 5 / lam + 100 ≤ K)
    (a : E * (K ^ 2 + 1) ≤ 1) : E * 5 < lam := by
  have d : 5 < lam * (K ^ 2 + 1) := by
    have e : 5 / lam < K := by linarith
    rw [div_lt_iff₀ l0] at e
    have : K ≤ K ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left this l0.le
    linarith
  by_contra hc'
  rw [not_lt] at hc'
  have := mul_le_mul_of_nonneg_right hc' (show 0 ≤ K ^ 2 + 1 by positivity)
  linarith

/-- The elementary bound that turns the estimate of the construction into its final form. -/
lemma arith_bound {n w q K Cm Cl g δ L' Sv C : ℝ} (hn' : 0 < n) (wR0 : 0 < w) (w1 : 1 ≤ w)
    (nw : n ≤ w ^ 2) (w2K : w ^ 2 ≤ 4 * K ^ 2 * n) (qR0 : 0 ≤ q) (qR : 2 * w ≤ q)
    (K100 : 100 ≤ K) (g0 : 0 ≤ g) (Cm0 : 0 ≤ Cm) (Cl0 : 0 ≤ Cl) (δ0 : 0 ≤ δ)
    (hδ : δ = (q + 6 * w + 1) / n) (den : 0 < 1 - 4 * δ ^ 2) (δ1 : δ ≤ 27 / 100)
    (hL' : L' = q + 6 * w) (hSv : Sv = 2 * Cl * w / n)
    (hC : C = 14 * g + 144 * K ^ 2 + 2 * Cm * Cl + (Cm + 2 * Cm * Cl) + 100000 * (1 + K ^ 5)) :
    g * (2 * L' / n) + 2 * (q ^ 3 + (6 * w) ^ 3) / (3 * (n ^ 2 * (1 - 4 * δ ^ 2)))
        + Cm * (n / w ^ 2) * Sv + Cm * w / n
      ≤ 2 * q ^ 3 / (3 * n ^ 2) + C * (q / n + q ^ 5 / n ^ 4) := by
    set u : ℝ := q / n with hu
    have u0 : 0 ≤ u := div_nonneg qR0 hn'.le
    -- sizes in units of `q / n`
    have wq : w / n ≤ u := div_le_div_of_nonneg_right (by linarith) hn'.le
    have A : g * (2 * L' / n) ≤ 14 * g * u := by
      have : 2 * L' / n ≤ 14 * u := by
        have e : 14 * u = 14 * q / n := by rw [hu]; ring
        rw [e, hL']
        exact div_le_div_of_nonneg_right (by linarith) hn'.le
      have := mul_le_mul_of_nonneg_left this g0
      linarith
    have B : Cm * (n / w ^ 2) * Sv ≤ 2 * Cm * Cl * u := by
      have e : Cm * (n / w ^ 2) * Sv = 2 * Cm * Cl * (1 / w) := by
        rw [hSv]; field_simp
      have : 1 / w ≤ w / n := by
        rw [div_le_div_iff₀ wR0 hn', one_mul, ← sq]; exact nw
      rw [e]
      exact mul_le_mul_of_nonneg_left (this.trans wq)
        (mul_nonneg (mul_nonneg two_pos.le Cm0) Cl0)
    have D' : Cm * w / n ≤ (Cm + 2 * Cm * Cl) * u - 2 * Cm * Cl * u + 0 := by
      have := mul_le_mul_of_nonneg_left wq Cm0
      have e : Cm * w / n = Cm * (w / n) := by ring
      linarith
    have nwn : n / w ^ 2 ≤ 1 := by rw [div_le_one (pow_pos wR0 2)]; exact nw
    have δq : δ ≤ 5 * u := by
      have : q + 6 * w + 1 ≤ 5 * q := by linarith
      have := div_le_div_of_nonneg_right this hn'.le
      have e : 5 * u = 5 * q / n := by rw [hu]; ring
      rw [hδ, e]; exact this
    have inv : 1 / (1 - 4 * δ ^ 2) ≤ 1 + 8 * δ ^ 2 := by
      rw [div_le_iff₀ den]
      have : 32 * δ ^ 2 ≤ 4 := by nlinarith
      nlinarith [sq_nonneg δ]
    have W : (6 * w) ^ 3 / n ^ 2 ≤ 216 * 4 * K ^ 2 * u := by
      have a := w2K
      have b : (6 * w) ^ 3 ≤ 216 * (4 * K ^ 2 * n) * q := by
        have c' := mul_le_mul a (show w ≤ q by linarith) wR0.le (by positivity)
        have e : (6 * w) ^ 3 = 216 * (w ^ 2 * w) := by ring
        linarith
      have e : 216 * 4 * K ^ 2 * u = 216 * (4 * K ^ 2 * n) * q / n ^ 2 := by
        rw [hu]; field_simp
      rw [e]
      exact div_le_div_of_nonneg_right b (by positivity)
    have T : 2 * (q ^ 3 + (6 * w) ^ 3) / (3 * (n ^ 2 * (1 - 4 * δ ^ 2)))
        ≤ 2 * q ^ 3 / (3 * n ^ 2) + 144 * K ^ 2 * u * 8
          + 100000 * (1 + K ^ 5) * (q ^ 5 / n ^ 4) := by
      set a := q ^ 3 / n ^ 2 with ha
      set b := (6 * w) ^ 3 / n ^ 2 with hb
      set i := 1 / (1 - 4 * δ ^ 2) with hi
      have a0 : 0 ≤ a := by rw [ha]; positivity
      have b0 : 0 ≤ b := by rw [hb]; positivity
      have e : 2 * (q ^ 3 + (6 * w) ^ 3) / (3 * (n ^ 2 * (1 - 4 * δ ^ 2)))
          = 2 / 3 * ((a + b) * i) := by
        rw [ha, hb, hi]
        have := den.ne'
        field_simp
      have e2 : 2 * q ^ 3 / (3 * n ^ 2) = 2 / 3 * a := by rw [ha]; ring
      have i2 : i ≤ 2 := inv.trans (by nlinarith)
      have i0 : 0 ≤ i := by rw [hi]; exact (div_pos one_pos den).le
      have ai : a * i ≤ a + a * (8 * δ ^ 2) := by
        have := mul_le_mul_of_nonneg_left inv a0
        linarith
      have bi : b * i ≤ b * 2 := mul_le_mul_of_nonneg_left i2 b0
      have ad : a * (8 * δ ^ 2) ≤ 200 * (q ^ 5 / n ^ 4) := by
        have := pow_le_pow_left₀ δ0 δq 2
        have := mul_le_mul_of_nonneg_left this (show 0 ≤ 8 * a by positivity)
        have e3 : 8 * a * (5 * u) ^ 2 = 200 * (q ^ 5 / n ^ 4) := by
          rw [ha, hu]; field_simp; ring
        linarith
      have K5 : 0 ≤ K ^ 5 := pow_nonneg (by linarith) 5
      have r0 : 0 ≤ q ^ 5 / n ^ 4 := by positivity
      have r1 := mul_nonneg K5 r0
      have Kb : K ^ 2 * u * 0 = 0 := mul_zero _
      rw [e, e2]
      have : (a + b) * i = a * i + b * i := by ring
      linarith
    have r0 : 0 ≤ q ^ 5 / n ^ 4 := by positivity
    have K2 := mul_nonneg (sq_nonneg K) u0
    have K5 : 0 ≤ 1 + K ^ 5 := by
      have : 0 ≤ K ^ 5 := pow_nonneg (by linarith) 5
      linarith
    have CC := mul_nonneg Cm0 Cl0
    have e : C * (u + q ^ 5 / n ^ 4)
        = (14 * g * u + 144 * K ^ 2 * u * 8 + 2 * Cm * Cl * u + (Cm + 2 * Cm * Cl) * u
            + 100000 * (1 + K ^ 5) * (q ^ 5 / n ^ 4))
          + ((144 * K ^ 2 - 144 * K ^ 2 * 8) * u + 100000 * (1 + K ^ 5) * u
            + (14 * g + 144 * K ^ 2 + 2 * Cm * Cl + (Cm + 2 * Cm * Cl))
              * (q ^ 5 / n ^ 4)) := by rw [hC]; ring
    have extra : 0 ≤ (144 * K ^ 2 - 144 * K ^ 2 * 8) * u + 100000 * (1 + K ^ 5) * u := by
      have : 144 * K ^ 2 * 8 ≤ 100000 * (1 + K ^ 5) := by
        have a := pow_le_pow_right₀ (show (1 : ℝ) ≤ K by linarith) (show 2 ≤ 5 by norm_num)
        nlinarith [sq_nonneg K]
      have := mul_le_mul_of_nonneg_right this u0
      have := mul_nonneg (show 0 ≤ 144 * K ^ 2 by positivity) u0
      linarith
    have extra2 := mul_nonneg (show 0 ≤ 14 * g + 144 * K ^ 2 + 2 * Cm * Cl + (Cm + 2 * Cm * Cl) by
      have := sq_nonneg K; linarith only [this, g0, Cm0, CC]) r0
    have total := add_le_add (add_le_add (add_le_add A T) B) D'
    refine total.trans ?_
    rw [e]
    linarith only [extra, extra2, mul_nonneg CC u0]

end SphericalCapDiscrepancy
