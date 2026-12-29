import Conjectures.PisotRajchmanNormality.Code
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.IntervalCases

/-!
# Paying for a visit

A nonnegative function on the integers is bounded by a weighted average over later levels. If it
drops by a definite factor at certain levels, then every expansion that starts early enough reaches
such a level with a definite weight.
-/

open Finset
open PisotRajchmanNormality

namespace EffectiveSelfSimilarNormality

variable {r M : ℕ} {ℓ : Fin r → ℕ} {w : Fin r → ℝ}

/-- An integer in `[r M², r M² + M]` is a sum of at most `2 r M + 1` of the steps. -/
lemma exists_rep (hg : univ.gcd ℓ = 1) (hM : ∃ i, ℓ i = M) (hM0 : 0 < M) (hle : ∀ i, ℓ i ≤ M)
    {d : ℕ} (hd1 : r * M ^ 2 ≤ d) (hd2 : d ≤ r * M ^ 2 + M) :
    ∃ c : Fin r → ℕ, ∑ i, c i * ℓ i = d ∧ ∑ i, c i ≤ 2 * r * M + 1 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hM
  obtain ⟨y, hy⟩ := Finset.gcd_eq_sum_mul (univ : Finset (Fin r)) fun i => (ℓ i : ℤ)
  set g : ℤ := univ.gcd fun i => (ℓ i : ℤ) with hgdef
  have hg1 : g * g = 1 := by
    have h1 : g.natAbs ∣ univ.gcd ℓ := Finset.dvd_gcd fun i _ => by
      have : g ∣ (ℓ i : ℤ) := Finset.gcd_dvd (mem_univ i)
      exact Int.natCast_dvd_natCast.1 ((Int.natAbs_dvd).2 this)
    rw [hg, Nat.dvd_one] at h1
    rcases Int.natAbs_eq g with h | h <;> rw [h, h1] <;> norm_num
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM0
  let c : Fin r → ℕ := fun i => ((y i * g * d) % M).toNat
  have hc : ∀ i, (c i : ℤ) = (y i * g * d) % M := fun i =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hMz.ne')
  have hcM : ∀ i, c i ≤ M := fun i => by
    have := Int.emod_lt_of_pos (y i * g * d) hMz
    rw [← hc] at this; exact_mod_cast this.le
  have hsum : ∑ i, c i * ℓ i ≤ d := by
    refine le_trans ?_ hd1
    calc _ ≤ ∑ _i : Fin r, M * M := sum_le_sum fun i _ => Nat.mul_le_mul (hcM i) (hle i)
      _ = _ := by simp [sq]
  have hmod : (M : ℤ) ∣ (d : ℤ) - ∑ i, (c i : ℤ) * ℓ i := by
    have e : (d : ℤ) = ∑ i, (y i * g * d) * ℓ i := by
      calc (d : ℤ) = (g * g) * d := by rw [hg1, one_mul]
        _ = (∑ i, (ℓ i : ℤ) * y i) * g * d := by rw [← hy]
        _ = _ := by rw [sum_mul, sum_mul]; exact sum_congr rfl fun i _ => by ring
    conv_rhs => rw [e]
    rw [← sum_sub_distrib]
    refine dvd_sum fun i _ => ?_
    rw [← sub_mul, hc]
    exact Dvd.dvd.mul_right (Int.dvd_self_sub_emod) _
  have hmod' : M ∣ d - ∑ i, c i * ℓ i := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_sub hsum]; push_cast; exact hmod
  obtain ⟨k, hk⟩ := hmod'
  have hkb : k ≤ r * M + 1 := by
    have : M * k ≤ M * (r * M + 1) := by rw [← hk]; calc
      _ ≤ d := Nat.sub_le _ _
      _ ≤ _ := hd2
      _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left this hM0
  refine ⟨fun i => c i + if i = i₀ then k else 0, ?_, ?_⟩
  · simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, hi₀]
    rw [mul_comm k, ← hk]; omega
  · simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    have : ∑ i, c i ≤ r * M := (sum_le_sum fun i _ => hcM i).trans (by simp)
    rw [show 2 * r * M = r * M + r * M by ring]; omega

/-- One visit: a loss at the level `j` is felt at every level at least `r M²` earlier. -/
lemma visit_step (hw : Weights w) {w₀ : ℝ} (hw0 : 0 < w₀) (hw1 : w₀ ≤ 1) (hww : ∀ i, w₀ ≤ w i)
    (hg : univ.gcd ℓ = 1) (hM : ∃ i, ℓ i = M) (hpos : ∀ i, 0 < ℓ i) (hle : ∀ i, ℓ i ≤ M)
    {u : ℕ → ℝ} (hu : ∀ k, u k ≤ ∑ i, w i * u (k + ℓ i)) {j : ℕ} {ε U : ℝ} (hε0 : 0 ≤ ε)
    (hU : 0 ≤ U) (hj : ∀ k, j < k → k ≤ j + 2 * M → u k ≤ U) (hjj : u j ≤ (1 - ε) * U) {k : ℕ}
    (hk : k + r * M ^ 2 ≤ j) : u k ≤ (1 - w₀ ^ (2 * r * M + 1) * ε) * U := by
  classical
  have hM0 : 0 < M := by obtain ⟨i, hi⟩ := hM; rw [← hi]; exact hpos i
  -- no level up to `j + 2 M` exceeds `U`
  have hall : ∀ n k, k + n = j → u k ≤ U := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hk
      calc u k ≤ ∑ i, w i * u (k + ℓ i) := hu k
        _ ≤ ∑ i, w i * U := sum_le_sum fun i _ => by
            refine mul_le_mul_of_nonneg_left ?_ (hw.pos i).le
            have := hpos i; have := hle i
            rcases le_or_gt (k + ℓ i) j with h | h
            · exact ih (j - (k + ℓ i)) (by omega) _ (by omega)
            · exact hj _ h (by omega)
        _ = U := by rw [← sum_mul, hw.sum, one_mul]
  have hall' : ∀ k, k ≤ j + 2 * M → u k ≤ U := fun k hk => by
    rcases le_or_gt k j with h | h
    · exact hall (j - k) k (by omega)
    · exact hj k h hk
  -- a route that hits `j`
  have hroute : ∀ n (c : Fin r → ℕ), ∑ i, c i = n → ∀ k, k + ∑ i, c i * ℓ i = j →
      u k ≤ (1 - w₀ ^ n * ε) * U := by
    intro n
    induction n with
    | zero =>
      intro c hc k hk
      have h0 : ∀ i, c i = 0 := fun i => (sum_eq_zero_iff.1 hc) i (mem_univ i)
      simp only [h0, zero_mul, sum_const_zero, add_zero] at hk
      rw [hk, pow_zero, one_mul]; exact hjj
    | succ n ih =>
      intro c hc k hk
      obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, c i ≠ 0 := by
        by_contra h; push Not at h
        rw [sum_eq_zero h] at hc; omega
      let c' : Fin r → ℕ := fun x => c x - if x = i then 1 else 0
      have hcc : ∀ x, c x = c' x + if x = i then 1 else 0 := fun x => by
        by_cases hx : x = i
        · subst hx; simp only [c', ite_true]; omega
        · simp [c', hx]
      have h1 : ∑ x, c' x = n := by
        have : ∑ x, c x = ∑ x, c' x + 1 := by
          rw [sum_congr rfl fun x _ => hcc x, sum_add_distrib]; simp
        omega
      have h2 : ∑ x, c x * ℓ x = ∑ x, c' x * ℓ x + ℓ i := by
        rw [sum_congr rfl fun x _ => by rw [hcc x, add_mul], sum_add_distrib]; simp
      have h3 := ih c' h1 (k + ℓ i) (by omega)
      have hkj : k ≤ j := by omega
      have h4 : ∑ x, w x * u (k + ℓ x) ≤ ∑ x, (w x * U - if x = i then w x * (w₀ ^ n * ε * U) else 0) := by
        refine sum_le_sum fun x _ => ?_
        by_cases hx : x = i
        · subst hx
          simp only [ite_true]
          have := mul_le_mul_of_nonneg_left h3 (hw.pos x).le
          linarith
        · simp only [hx, ite_false, sub_zero]
          exact mul_le_mul_of_nonneg_left (hall' _ (by have := hle x; omega)) (hw.pos x).le
      refine (hu k).trans (h4.trans ?_)
      rw [sum_sub_distrib, ← sum_mul, hw.sum]
      simp only [sum_ite_eq', mem_univ, ite_true]
      have h5 : w₀ * (w₀ ^ n * ε * U) ≤ w i * (w₀ ^ n * ε * U) :=
        mul_le_mul_of_nonneg_right (hww i) (by positivity)
      rw [pow_succ]; linarith
  have hfin : ∀ n k, k + n = j → r * M ^ 2 ≤ n → u k ≤ (1 - w₀ ^ (2 * r * M + 1) * ε) * U := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hk hn
      rcases le_or_gt n (r * M ^ 2 + M) with h | h
      · obtain ⟨c, hc1, hc2⟩ := exists_rep hg hM hM0 hle hn h
        refine (hroute _ c rfl k (by omega)).trans ?_
        have : w₀ ^ (2 * r * M + 1) ≤ w₀ ^ (∑ i, c i) := pow_le_pow_of_le_one hw0.le hw1 hc2
        gcongr
      · calc u k ≤ ∑ i, w i * u (k + ℓ i) := hu k
          _ ≤ ∑ i, w i * ((1 - w₀ ^ (2 * r * M + 1) * ε) * U) := sum_le_sum fun i _ => by
              refine mul_le_mul_of_nonneg_left ?_ (hw.pos i).le
              have := hpos i; have := hle i
              exact ih (n - ℓ i) (by omega) _ (by omega) (by omega)
          _ = _ := by rw [← sum_mul, hw.sum, one_mul]
  exact hfin (j - k) k (by omega) (by omega)

/-- **Repeated visits.** Separated levels multiply their losses. -/
lemma visits (hw : Weights w) {w₀ : ℝ} (hw0 : 0 < w₀) (hw1 : w₀ ≤ 1) (hww : ∀ i, w₀ ≤ w i)
    (hg : univ.gcd ℓ = 1) (hM : ∃ i, ℓ i = M) (hpos : ∀ i, 0 < ℓ i) (hle : ∀ i, ℓ i ≤ M)
    {u : ℕ → ℝ} (hu : ∀ k, u k ≤ ∑ i, w i * u (k + ℓ i)) (hu1 : ∀ k, u k ≤ 1) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (n : ℕ) :
    ∀ J : ℕ → ℕ, (∀ s < n, ∀ U : ℝ, 0 ≤ U → (∀ k, J s < k → k ≤ J s + 2 * M → u k ≤ U) →
        u (J s) ≤ (1 - ε) * U) →
      (∀ s, s + 1 < n → J s + 2 * M + r * M ^ 2 ≤ J (s + 1)) →
      ∀ k, (0 < n → k + r * M ^ 2 ≤ J 0) → u k ≤ (1 - w₀ ^ (2 * r * M + 1) * ε) ^ n := by
  have h01 : 0 ≤ 1 - w₀ ^ (2 * r * M + 1) * ε :=
    sub_nonneg.2 ((mul_le_of_le_one_left hε0 (pow_le_one₀ hw0.le hw1)).trans hε1)
  induction n with
  | zero => intro J _ _ k _; simpa using hu1 k
  | succ n ih =>
    intro J hJ hgap k hk
    have h1 := ih (fun s => J (s + 1)) (fun s hs => hJ (s + 1) (by omega))
      (fun s hs => hgap (s + 1) (by omega))
    have h2 : ∀ k, k ≤ J 0 + 2 * M → u k ≤ (1 - w₀ ^ (2 * r * M + 1) * ε) ^ n := fun k hk =>
      h1 k fun hn => by have := hgap 0 (by omega); simp only [zero_add] at this ⊢; omega
    rw [pow_succ, mul_comm]
    exact visit_step hw hw0 hw1 hww hg hM hpos hle hu hε0 (pow_nonneg h01 n) (fun k _ hk => h2 k hk)
      (hJ 0 (by omega) _ (pow_nonneg h01 n) fun k _ hk => h2 k hk) (hk (by omega))

end EffectiveSelfSimilarNormality
