import Conjectures.YanPengSecondSlack

/-! The heavy and light decomposition from the sparse extraction lemma,
with a larger constant for the shifted link threshold. We reuse the
sampling and small-host bounds of the original proof. -/

namespace YanPengSparsePerfection

open Finset

theorem extraction_shifted {r : ℕ} (hr : 3 ≤ r) : ∃ A : ℝ, 0 < A ∧ ∀ t : ℕ, r + 3 ≤ t →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Finset (Finset V)) (x : V → ℝ),
      IsUniform r G → x ∈ simplex V → t ≤ (univ.filter (fun i => 0 < x i)).card →
      (∀ i, 0 < x i → dval r (t - 2) ≤ link r G i x) →
      ∃ T : Finset V, t ≤ T.card ∧
        ((missIn r G T).card : ℝ) ≤ A * ((T.card : ℝ) - t + 1) * (t : ℝ) ^ (r - 2) := by
  set b : ℝ := (r : ℝ) * (r - 1) / 2 with hb
  set C₂ : ℝ := 2 * b + 4 * (2 * b + 4 * (r : ℝ) ^ 4 * b ^ 2) with hC₂
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hbpos : 0 < b := by rw [hb]; nlinarith
  have hC₂pos : 0 < C₂ := by rw [hC₂]; positivity
  set α : ℝ := (r.factorial : ℝ) / (4 ^ r * (2 * b + 2 * C₂)) with hα
  have hαpos : 0 < α := by rw [hα]; positivity
  set P₀ : ℝ := 3 * C₂ / b with hP₀
  set A₂ : ℝ := 4 ^ r * 3 * C₂ + P₀ * (2 * b * 4 ^ (r - 1)) + P₀ ^ 2 with hA₂
  have hA₂pos : 0 < A₂ := by rw [hA₂, hP₀]; positivity
  refine ⟨max (1 / α) A₂, lt_max_of_lt_right hA₂pos, ?_⟩
  intro t ht V _ _ G x hG hx hsupp hlink
  obtain ⟨htμ, hstar⟩ := slack_bounds hr ht hG hx hlink
  rw [← hb, ← hC₂] at hstar
  rw [← hb] at htμ
  have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  set θ : ℝ := 1 / (4 * t) with hθ
  have hθpos : 0 < θ := by rw [hθ]; positivity
  set H := univ.filter (fun i => θ ≤ x i) with hH
  set Lt := univ.filter (fun i => 0 < x i ∧ x i < θ) with hLt
  set a : ℝ := (H.card : ℝ) with ha
  set z : ℝ := ∑ i ∈ Lt, x i with hz
  set S2 : ℝ := ∑ i, x i ^ 2 with hS2
  set R : ℝ := (r.factorial : ℝ) * missW r G x with hRdef
  have hdisj : Disjoint H Lt := by
    rw [disjoint_left]; intro i hi hi'
    rw [hH, mem_filter] at hi; rw [hLt, mem_filter] at hi'
    linarith [hi.2, hi'.2.2]
  have hsuppeq : univ.filter (fun i => 0 < x i) = H ∪ Lt := by
    ext i
    simp only [hH, hLt, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro h; by_cases h2 : θ ≤ x i
      · exact Or.inl h2
      · exact Or.inr ⟨h, lt_of_not_ge h2⟩
    · rintro (h | h)
      · linarith
      · exact h.1
  have hHz : ∑ i ∈ H, x i + z = 1 := by
    rw [hz, ← sum_union hdisj, ← hsuppeq, ← hx.2]
    apply sum_subset (subset_univ _)
    intro i _ hi
    simp only [mem_filter, mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (hx.1 i)
  have hz0 : 0 ≤ z := sum_nonneg fun i _ => hx.1 i
  have hR0 : 0 ≤ R := mul_nonneg (by positivity) (missW_nonneg r G hx.1)
  have hS2H : ∑ i ∈ H, x i ^ 2 ≤ S2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)
  have hlow : 2 * t * (1 - z) - a ≤ (t : ℝ) ^ 2 * S2 := by
    have gain (i : V) (_ : i ∈ H) :
        2 * t * x i - 1 ≤ (t:ℝ)^2 * (x i)^2 := by
      nlinarith only [sq_nonneg ((t:ℝ)*x i - 1)]
    have lower := sum_le_sum gain
    rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,← mul_sum,
      ← ha,show ∑ i ∈ H, x i = 1 - z by linarith] at lower
    exact lower.trans (mul_le_mul_of_nonneg_left hS2H (sq_nonneg _))
  have h2star : (t : ℝ) ^ 2 * R ≤ b * (a - t) + 2 * b * (t * z) + C₂ := by
    nlinarith only [hstar,mul_le_mul_of_nonneg_left hlow hbpos.le]
  have h3star : (t : ℝ) - a ≤ 2 * (t * z) + C₂ / b := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hbpos]
    nlinarith only [h2star,mul_nonneg (sq_nonneg (t:ℝ)) hR0]
  have hw0 : 0 ≤ (t : ℝ) * z := mul_nonneg htpos.le hz0
  have hpow : ∀ k : ℕ, 2 ≤ k → (t : ℝ) ^ k = (t : ℝ) ^ (k - 2) * t ^ 2 := by
    intro k hk; rw [← pow_add]; congr 1; omega
  have htr2 : (0 : ℝ) < (t : ℝ) ^ (r - 2) := by positivity
  set D : ℝ := 2 * b + 2 * C₂ with hD
  have hDpos : 0 < D := by rw [hD]; positivity
  have hfac1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have hmW0 : 0 ≤ missW r G x := missW_nonneg r G hx.1
  by_cases hcase : (t : ℝ) ≤ a ∨ C₂ / b < t * z
  · have hE : 0 < (H.card : ℝ) + 4 * t * (∑ i ∈ Lt, x i) - t + 1 - α * 4 ^ r * t ^ 2 * missW r G x := by
      have eα : α * 4 ^ r * (t : ℝ) ^ 2 * missW r G x = (t : ℝ) ^ 2 * R / D := by
        rw [hα, hRdef, hD]; field_simp
      rw [eα, ← ha, ← hz, hD]
      have e4 : (a : ℝ) + 4 * t * z - t + 1 = a + 4 * (t * z) - t + 1 := by ring
      rw [e4]
      rcases hcase with hc | hc
      · exact arith_caseA hbpos hC₂pos h2star hc hw0
      · exact arith_caseB hbpos hC₂pos h2star h3star hc hw0
    obtain ⟨T, hT1, hT2⟩ := sample_host (by omega) G hx.1 hdisj (by omega)
      (fun i hi => (mem_filter.1 hi).2) (fun i hi => (mem_filter.1 hi).2.2) hαpos hE
    refine ⟨T, hT1, hT2.trans ?_⟩
    have hT0 : (0 : ℝ) ≤ (T.card : ℝ) - t + 1 := by
      have : (t : ℝ) ≤ T.card := by exact_mod_cast hT1
      linarith
    gcongr
    exact le_max_left _ _
  · push Not at hcase
    obtain ⟨hat, hwz⟩ := hcase
    have hHt : H.card < t := by
      have : (H.card : ℝ) < t := hat
      exact_mod_cast this
    have hLcard : t - H.card ≤ Lt.card := by
      have := hsupp
      rw [hsuppeq, card_union_of_disjoint hdisj] at this
      omega
    obtain ⟨P, hPL, hPc⟩ := exists_subset_card_eq hLcard
    have hdisjP : Disjoint H P := disjoint_of_subset_right hPL hdisj
    have hTc : (H ∪ P).card = t := by rw [card_union_of_disjoint hdisjP, hPc]; omega
    have hbnd := small_host_bound hr hG hx (by omega) hdisjP hTc
      (fun i hi => (mem_filter.1 hi).2) (μ := 1 - dval r (t - 2)) (fun i hi => by
        have hpos : 0 < x i := (mem_filter.1 (hPL hi)).2.1
        linarith [hlink i hpos])
    refine ⟨H ∪ P, hTc.ge, ?_⟩
    rw [hTc]
    have hP0 : (P.card : ℝ) ≤ P₀ := by
      have : (P.card : ℝ) = t - a := by rw [hPc, ha, Nat.cast_sub hHt.le]
      rw [this, hP₀]
      have : C₂ / b + 2 * (C₂ / b) = 3 * C₂ / b := by ring
      linarith
    have hPc0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    have hμ0 : 0 ≤ 1 - dval r (t - 2) := sub_nonneg.mpr (dval_le_one (by omega))
    have hm1 : (4 * (t : ℝ)) ^ r * missW r G x ≤ (t : ℝ) ^ (r - 2) * (4 ^ r * (3 * C₂)) := by
      have h1 : (t : ℝ) ^ 2 * missW r G x ≤ 3 * C₂ := by
        have h2 : (t : ℝ) ^ 2 * missW r G x ≤ (t : ℝ) ^ 2 * R := by
          rw [hRdef]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := mul_le_mul_of_nonneg_right hfac1 hmW0
          linarith
        have h3 : b * (a - t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hbpos.le (by linarith)
        have h4 : 2 * b * (t * z) ≤ 2 * C₂ := by
          have := (le_div_iff₀ hbpos).1 hwz
          linarith [mul_comm (t * z) b]
        linarith
      rw [mul_pow, hpow r (by omega)]
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 4 ^ r * (t : ℝ) ^ (r - 2))
      have e1 : 4 ^ r * ((t : ℝ) ^ (r - 2) * t ^ 2) * missW r G x =
          4 ^ r * (t : ℝ) ^ (r - 2) * ((t : ℝ) ^ 2 * missW r G x) := by ring
      have e2 : (t : ℝ) ^ (r - 2) * (4 ^ r * (3 * C₂)) = 4 ^ r * (t : ℝ) ^ (r - 2) * (3 * C₂) := by ring
      rw [e1, e2]; exact this
    have hm2 : (P.card : ℝ) * ((4 * (t : ℝ)) ^ (r - 1) * (1 - dval r (t - 2))) ≤
        (t : ℝ) ^ (r - 2) * (P₀ * (2 * b * 4 ^ (r - 1))) := by
      have e : (4 * (t : ℝ)) ^ (r - 1) * (1 - dval r (t - 2)) =
          4 ^ (r - 1) * (t : ℝ) ^ (r - 2) * ((t : ℝ) * (1 - dval r (t - 2))) := by
        rw [mul_pow, show r - 1 = (r - 2) + 1 by omega, pow_succ, pow_succ]; ring
      rw [e]
      have h1 : 4 ^ (r - 1) * (t : ℝ) ^ (r - 2) * ((t : ℝ) * (1 - dval r (t - 2))) ≤
          4 ^ (r - 1) * (t : ℝ) ^ (r - 2) * (2 * b) :=
        mul_le_mul_of_nonneg_left htμ (by positivity)
      have h2 : 0 ≤ 4 ^ (r - 1) * (t : ℝ) ^ (r - 2) * ((t : ℝ) * (1 - dval r (t - 2))) := by
        positivity
      calc (P.card : ℝ) * (4 ^ (r - 1) * (t : ℝ) ^ (r - 2) * ((t : ℝ) * (1 - dval r (t - 2))))
          ≤ P₀ * (4 ^ (r - 1) * (t : ℝ) ^ (r - 2) * (2 * b)) := by
            apply mul_le_mul hP0 h1 h2 (by rw [hP₀]; positivity)
        _ = _ := by ring
    have hm3 : (P.card : ℝ) ^ 2 * (t : ℝ) ^ (r - 2) ≤ (t : ℝ) ^ (r - 2) * P₀ ^ 2 := by
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ htr2.le
      exact pow_le_pow_left₀ hPc0 hP0 2
    have hfinal : ((missIn r G (H ∪ P)).card : ℝ) ≤ A₂ * (t : ℝ) ^ (r - 2) := by
      have e : A₂ * (t : ℝ) ^ (r - 2) = (t : ℝ) ^ (r - 2) * (4 ^ r * (3 * C₂)) +
          (t : ℝ) ^ (r - 2) * (P₀ * (2 * b * 4 ^ (r - 1))) + (t : ℝ) ^ (r - 2) * P₀ ^ 2 := by
        rw [hA₂]; ring
      rw [e]; linarith
    calc ((missIn r G (H ∪ P)).card : ℝ) ≤ A₂ * (t : ℝ) ^ (r - 2) := hfinal
      _ ≤ max (1 / α) A₂ * ((t : ℝ) - t + 1) * (t : ℝ) ^ (r - 2) := by
          rw [sub_self, zero_add, mul_one]
          gcongr
          exact le_max_right _ _

end YanPengSparsePerfection
