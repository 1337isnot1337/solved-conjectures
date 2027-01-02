import Conjectures.ErdosRuzsaPrimeCovers.WindowMain

/-!
# How an omitted prime improves the Selberg denominator

Estimate (7) of the written proof: for `N^{1/3} ≤ p ≤ √N`, `Y = √(N/p)` and `Q` the selected
primes below `p`,
`H_Q = V_Q G ≥ V_p log Y + c₁ M₀' / L`,
where `M₀'` is the sum of `log q / q` over the omitted primes `q < p` with `log q ≥ 14`.
The probabilities of these primes are first halved one at a time (each step gains
`(1/2q) · c₂ log q / L` by `window_prob`), and then all omitted probabilities are lowered to
zero, which can only increase the probability (`Prob_anti`).
-/

namespace ErdosRuzsaPrimeCovers

open Finset Real

/-- The halving probabilities: `1/(2ℓ)` on `T`, `1/ℓ` elsewhere. -/
noncomputable def halfOn (T : Finset ℕ) (ℓ : ℕ) : ℝ :=
  if ℓ ∈ T then 1 / (2 * (ℓ : ℝ)) else 1 / (ℓ : ℝ)

theorem halfOn_bounds (T : Finset ℕ) (ℓ : ℕ) :
    1 / (2 * (ℓ : ℝ)) ≤ halfOn T ℓ ∧ halfOn T ℓ ≤ 1 / (ℓ : ℝ) := by
  have h : 1 / (2 * (ℓ : ℝ)) ≤ 1 / (ℓ : ℝ) := by
    rcases Nat.eq_zero_or_pos ℓ with h | h
    · subst h; simp
    · have : (0 : ℝ) < ℓ := by exact_mod_cast h
      exact one_div_le_one_div_of_le this (by linarith)
  unfold halfOn
  split_ifs
  · exact ⟨le_refl _, h⟩
  · exact ⟨h, le_refl _⟩

theorem halfOn_insert {T : Finset ℕ} {q : ℕ} :
    halfOn (insert q T) = Function.update (halfOn T) q (1 / (2 * (q : ℝ))) := by
  funext ℓ
  by_cases h : ℓ = q
  · subst h; simp [halfOn]
  · rw [Function.update_of_ne h]
    unfold halfOn
    simp [h]

/-- **Estimate (7).** -/
theorem crossing {c0 C0 : ℝ} (hc0 : 0 < c0) (hC0 : 0 < C0)
    (hprod : ∀ y : ℝ, 2 ≤ y → c0 / Real.log y ≤ ∏ p ∈ primesLe y, (1 - 1 / (p : ℝ)) ∧
      ∏ p ∈ primesLe y, (1 - 1 / (p : ℝ)) ≤ C0 / Real.log y)
    {N Y : ℝ} (hY : 0 < Y) (hL : 280 ≤ Real.log N)
    (hL2 : 20 * Real.log N ≤ exp (3 / 20 * Real.log N))
    {p : ℕ} (hp : p.Prime) (hYp : Y ^ 2 * p = N)
    (hp1 : Real.log N / 3 ≤ Real.log p) (hp2 : Real.log p ≤ Real.log N / 2) (P : Finset ℕ) :
    (∏ q ∈ Nat.primesBelow p, (1 - 1 / (q : ℝ))) * Real.log Y +
        c0 / (8000 * C0) * (∑ q ∈ (Nat.primesBelow p).filter (fun q => q ∉ P ∧ 14 ≤ Real.log q),
          Real.log q / q) / Real.log N ≤
      (∏ q ∈ (Nat.primesBelow p).filter (· ∈ P), (1 - 1 / (q : ℝ))) *
        Gsum ((Nat.primesBelow p).filter (· ∈ P)) Y := by
  classical
  set L := Real.log N
  set A := Nat.primesBelow p
  have hA : ∀ x ∈ A, x.Prime := fun x hx => Nat.prime_of_mem_primesBelow hx
  have hA1 : ∀ x ∈ A, 1 ≤ x := fun x hx => (hA x hx).one_lt.le
  set O := A.filter (fun q => q ∉ P ∧ 14 ≤ Real.log q)
  have hLpos : 0 < L := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlogY : 2 * Real.log Y + Real.log p = L := by
    have : L = Real.log (Y ^ 2 * p) := by rw [hYp]
    rw [this, Real.log_mul (by positivity) hp0.ne', Real.log_pow]; push_cast; ring
  have hYlep : Y ≤ p := by
    rw [← Real.log_le_log_iff hY hp0]; linarith
  have hY1 : 1 ≤ Y := by
    have : 0 ≤ Real.log Y := by linarith
    rwa [Real.log_nonneg_iff hY] at this
  -- step 1: all primes
  have h1 : (∏ q ∈ A, (1 - 1 / (q : ℝ))) * Real.log Y ≤ Prob A (fun q : ℕ => 1 / (q : ℝ)) Y := by
    rw [Prob_inv_eq A hA]
    apply mul_le_mul_of_nonneg_left (log_le_Gsum_all hY1 hYlep)
    exact (prod_one_sub_pos A hA).le
  -- step 2: halving on the omitted primes with `log q ≥ 14`
  have h2 : ∀ T ⊆ O, Prob A (halfOn ∅) Y +
      ∑ q ∈ T, 1 / (2 * (q : ℝ)) * (c0 / (4000 * C0) * Real.log q / L) ≤
      Prob A (halfOn T) Y := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert q T hqT ih =>
      intro hsub
      have hqO := hsub (mem_insert_self q T)
      obtain ⟨hqA, _, hq14⟩ := mem_filter.1 hqO
      have hqp : q < p := (Nat.mem_primesBelow.1 hqA).1
      have hq := hA q hqA
      rw [sum_insert hqT, halfOn_insert, Prob_update hqA hq.one_lt.le]
      have hw := window_prob hc0 hC0 hprod hY hL hL2 hp hq hqp hYp hp1 hp2 hq14
        (pr := halfOn T) (fun ℓ _ => halfOn_bounds T ℓ)
      have hval : halfOn T q - 1 / (2 * (q : ℝ)) = 1 / (2 * (q : ℝ)) := by
        unfold halfOn
        simp only [hqT, ↓reduceIte]
        have : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
        field_simp; ring
      rw [hval]
      have hih := ih ((subset_insert q T).trans hsub)
      have hpos : 0 ≤ 1 / (2 * (q : ℝ)) := by positivity
      have := mul_le_mul_of_nonneg_left hw hpos
      linarith
  have h2O := h2 O (subset_refl O)
  have hhalf0 : halfOn ∅ = fun q : ℕ => 1 / (q : ℝ) := by funext q; simp [halfOn]
  rw [hhalf0] at h2O
  -- step 3: lowering all omitted probabilities to zero
  set pr0 : ℕ → ℝ := fun ℓ => if ℓ ∈ P then 1 / (ℓ : ℝ) else 0
  have h3 : Prob A (halfOn O) Y ≤ Prob A pr0 Y := by
    apply Prob_anti hA1
    intro ℓ hℓ
    have hb := halfOn_bounds O ℓ
    have hl0 : (0 : ℝ) ≤ 1 / (ℓ : ℝ) := by positivity
    have hl1 : 1 / (ℓ : ℝ) ≤ 1 := by
      have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hA1 ℓ hℓ
      rw [div_le_one (by linarith)]; exact this
    by_cases hP : ℓ ∈ P
    · have hO : ℓ ∉ O := fun h => (mem_filter.1 h).2.1 hP
      simp only [pr0, halfOn, hP, hO, ↓reduceIte]
      exact ⟨hl0, le_refl _, hl1⟩
    · simp only [pr0, hP, ↓reduceIte]
      refine ⟨le_refl _, le_trans (by positivity) hb.1, le_trans hb.2 hl1⟩
  -- step 4: the probability with the omitted primes removed is `H_Q`
  have h4 : Prob A pr0 Y = (∏ q ∈ A.filter (· ∈ P), (1 - 1 / (q : ℝ))) *
      Gsum (A.filter (· ∈ P)) Y := by
    have hsplit : A = A.filter (· ∈ P) ∪ A.filter (fun ℓ => ¬ ℓ ∈ P) :=
      (filter_union_filter_not_eq _ A).symm
    rw [hsplit, Prob_zero_ext (disjoint_filter_filter_not A A _)]
    · rw [← hsplit]
      have hc : ∀ ℓ ∈ A.filter (· ∈ P), pr0 ℓ = 1 / (ℓ : ℝ) := by
        intro ℓ hℓ; simp only [pr0, (mem_filter.1 hℓ).2, ↓reduceIte]
      unfold Prob
      rw [Ex_congr_pi hc]
      convert Prob_inv_eq (A.filter (· ∈ P)) (fun q hq => hA q (mem_filter.1 hq).1) Y using 1
      rfl
    · intro ℓ hℓ; simp only [pr0, (mem_filter.1 hℓ).2, ↓reduceIte]
  have hsum : ∑ q ∈ O, 1 / (2 * (q : ℝ)) * (c0 / (4000 * C0) * Real.log q / L) =
      c0 / (8000 * C0) * (∑ q ∈ O, Real.log q / q) / L := by
    rw [mul_sum, sum_div]
    apply sum_congr rfl; intro q hq
    have : (q : ℝ) ≠ 0 := by exact_mod_cast (hA q (mem_filter.1 hq).1).ne_zero
    field_simp; ring
  rw [← h4]
  linarith

/-- `H_Q ≤ 1`. -/
theorem HQ_le_one (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (Y : ℝ) :
    (∏ q ∈ Q, (1 - 1 / (q : ℝ))) * Gsum Q Y ≤ 1 := by
  rw [← Prob_inv_eq Q hQ]
  apply Prob_le_one
  intro q hq
  have : (1 : ℝ) ≤ q := by exact_mod_cast (hQ q hq).one_lt.le
  exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact this⟩

end ErdosRuzsaPrimeCovers
