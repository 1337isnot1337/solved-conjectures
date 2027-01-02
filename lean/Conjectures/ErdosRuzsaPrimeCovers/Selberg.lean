import Conjectures.ErdosRuzsaPrimeCovers.Average
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The Selberg upper bound in a progression (counting part)

For a class modulo a prime `p` and arbitrary classes modulo the primes of a set `Q` not
containing `p`, any real weights `λ_S` on a divisor-closed family of subsets of `Q` with
`λ_∅ = 1` give

`#{n ≡ c (p), n avoids all classes of Q} ≤ (N/p) ∑_{S,T} λ_S λ_T / d(S ∪ T) + (∑ |λ_S|)^2`,

where `d(S) = ∏_{q ∈ S} q` (the subset `S ∪ T` corresponds to the least common multiple).
-/

namespace ErdosRuzsaPrimeCovers

open Finset Real

/-- `d(S) = ∏_{q ∈ S} q`. -/
noncomputable def dS (S : Finset ℕ) : ℝ := ∏ q ∈ S, (q : ℝ)

/-- `φ(d(S)) = ∏_{q ∈ S} (q - 1)`. -/
noncomputable def phiS (S : Finset ℕ) : ℝ := ∏ q ∈ S, ((q : ℝ) - 1)

theorem dS_pos {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) : 0 < dS S :=
  prod_pos fun q hq => by exact_mod_cast (hS q hq).pos

theorem phiS_pos {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) : 0 < phiS S :=
  prod_pos fun q hq => by
    have : (1 : ℝ) < q := by exact_mod_cast (hS q hq).one_lt
    linarith

/-- Integers of an interval in a residue class. -/
theorem count_modEq_bounds (a : ℤ) (N m : ℕ) (hm : 0 < m) (v : ℤ) :
    |(((Ioc a (a + N)).filter (fun n => n ≡ v [ZMOD m])).card : ℝ) - N / m| ≤ 1 := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  set X : ℚ := ((a + N : ℤ) - v) / (m : ℚ)
  set Y : ℚ := (a - v) / (m : ℚ)
  have hc : ((((Ioc a (a + N)).filter (fun n => n ≡ v [ZMOD m])).card : ℕ) : ℤ) =
      max (⌊X⌋ - ⌊Y⌋) 0 := by
    convert Int.Ioc_filter_modEq_card a (a + N) hm' v using 1
  have hc' : (((Ioc a (a + N)).filter (fun n => n ≡ v [ZMOD m])).card : ℝ) =
      ((max (⌊X⌋ - ⌊Y⌋) 0 : ℤ) : ℝ) := by
    rw [← hc]; norm_cast
  rw [hc']
  have hXY : X - Y = (N : ℚ) / m := by
    simp only [X, Y]; push_cast; field_simp; ring
  have h1 := Int.floor_le X
  have h2 := Int.lt_floor_add_one X
  have h3 := Int.floor_le Y
  have h4 := Int.lt_floor_add_one Y
  have hd1 : ((⌊X⌋ - ⌊Y⌋ : ℤ) : ℚ) ≤ N / m + 1 := by push_cast; linarith
  have hd2 : (N : ℚ) / m - 1 ≤ ((⌊X⌋ - ⌊Y⌋ : ℤ) : ℚ) := by push_cast; linarith
  have hd1' : ((⌊X⌋ - ⌊Y⌋ : ℤ) : ℝ) ≤ N / m + 1 := by
    have := (Rat.cast_le (K := ℝ)).2 hd1; push_cast at this ⊢; exact this
  have hd2' : (N : ℝ) / m - 1 ≤ ((⌊X⌋ - ⌊Y⌋ : ℤ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hd2; push_cast at this ⊢; exact this
  have hNm : 0 ≤ (N : ℝ) / m := by positivity
  rw [abs_le]
  rcases le_total (⌊X⌋ - ⌊Y⌋) 0 with h | h
  · rw [max_eq_right h]
    have : ((⌊X⌋ - ⌊Y⌋ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
    push_cast; constructor <;> linarith
  · rw [max_eq_left h]; constructor <;> linarith

/-- Simultaneous congruences modulo `p` and the primes of `U`. -/
theorem count_system_bounds (U : Finset ℕ) (hU : ∀ q ∈ U, q.Prime) {p : ℕ} (hp : p.Prime)
    (hpU : p ∉ U) (a : ℤ) (N : ℕ) (c : ℤ) (r : ℕ → ℤ) :
    |(((Ioc a (a + N)).filter
        (fun n => n ≡ c [ZMOD p] ∧ ∀ q ∈ U, n ≡ r q [ZMOD q])).card : ℝ) -
      N / (p * dS U)| ≤ 1 := by
  classical
  set T := insert p U
  have hT : ∀ q ∈ T, q.Prime := by
    intro q hq; rcases mem_insert.1 hq with rfl | h
    · exact hp
    · exact hU q h
  set ρ : ℕ → ℤ := fun q => if q = p then c else r q
  obtain ⟨b, -, hb⟩ := crt_shift T hT ρ 0
  set m : ℕ := ∏ q ∈ T, q
  have hm : 0 < m := prod_pos fun q hq => (hT q hq).pos
  have hmU : (m : ℝ) = p * dS U := by
    simp only [m, T, dS]; rw [prod_insert hpU]; push_cast; ring
  have hfilter : (Ioc a (a + N)).filter
        (fun n => n ≡ c [ZMOD p] ∧ ∀ q ∈ U, n ≡ r q [ZMOD q]) =
      (Ioc a (a + N)).filter (fun n => n ≡ b [ZMOD m]) := by
    apply filter_congr
    intro n _
    have hall : (n ≡ c [ZMOD p] ∧ ∀ q ∈ U, n ≡ r q [ZMOD q]) ↔ ∀ q ∈ T, n ≡ b [ZMOD q] := by
      constructor
      · rintro ⟨h1, h2⟩ q hq
        have hbq := hb q hq
        rcases mem_insert.1 hq with rfl | h
        · rw [show ρ q = c by simp [ρ]] at hbq; exact h1.trans hbq.symm
        · have : q ≠ p := fun e => hpU (e ▸ h)
          rw [show ρ q = r q by simp [ρ, this]] at hbq; exact (h2 q h).trans hbq.symm
      · intro h
        constructor
        · have := hb p (mem_insert_self _ _)
          rw [show ρ p = c by simp [ρ]] at this; exact (h p (mem_insert_self _ _)).trans this
        · intro q hq
          have hqp : q ≠ p := fun e => hpU (e ▸ hq)
          have := hb q (mem_insert_of_mem hq)
          rw [show ρ q = r q by simp [ρ, hqp]] at this
          exact (h q (mem_insert_of_mem hq)).trans this
    rw [hall]
    constructor
    · intro h
      apply Int.ModEq.symm
      rw [Int.modEq_iff_dvd]
      have : ((m : ℕ) : ℤ) = ∏ q ∈ T, ((q : ℕ) : ℤ) := by simp [m]
      rw [this]
      apply Finset.prod_dvd_of_coprime
      · intro i hi j hj hij
        exact Nat.Coprime.isCoprime ((Nat.coprime_primes (hT i hi) (hT j hj)).2 hij)
      · intro q hq
        exact Int.ModEq.dvd (h q hq).symm
    · intro h q hq
      have hdvd : ((q : ℕ) : ℤ) ∣ (m : ℤ) := by exact_mod_cast dvd_prod_of_mem _ hq
      exact Int.ModEq.of_dvd hdvd h
  rw [hfilter, ← hmU]
  exact count_modEq_bounds a N m hm b

/-- **Selberg's majorant.** -/
theorem selberg_majorant (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) {p : ℕ} (hp : p.Prime)
    (hpQ : p ∉ Q) (D : Finset (Finset ℕ)) (hD : ∀ S ∈ D, S ⊆ Q) (h0 : ∅ ∈ D)
    (lam : Finset ℕ → ℝ) (hl : lam ∅ = 1) (a : ℤ) (N : ℕ) (c : ℤ) (r : ℕ → ℤ) :
    (((Ioc a (a + N)).filter
        (fun n => n ≡ c [ZMOD p] ∧ ∀ q ∈ Q, ¬ n ≡ r q [ZMOD q])).card : ℝ) ≤
      (N / p) * ∑ S ∈ D, ∑ T ∈ D, lam S * lam T / dS (S ∪ T) +
        (∑ S ∈ D, |lam S|) ^ 2 := by
  classical
  set J := (Ioc a (a + N)).filter (fun n => n ≡ c [ZMOD p])
  let ind : Finset ℕ → ℤ → ℝ := fun S n => if ∀ q ∈ S, n ≡ r q [ZMOD q] then 1 else 0
  let W : ℤ → ℝ := fun n => ∑ S ∈ D, lam S * ind S n
  have hcount : (((Ioc a (a + N)).filter
      (fun n => n ≡ c [ZMOD p] ∧ ∀ q ∈ Q, ¬ n ≡ r q [ZMOD q])).card : ℝ) ≤
      ∑ n ∈ J, W n ^ 2 := by
    rw [← filter_filter, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    calc ∑ n ∈ J.filter (fun n => ∀ q ∈ Q, ¬ n ≡ r q [ZMOD q]), (1 : ℝ)
        = ∑ n ∈ J.filter (fun n => ∀ q ∈ Q, ¬ n ≡ r q [ZMOD q]), W n ^ 2 := by
          apply sum_congr rfl
          intro n hn
          have hnQ := (mem_filter.1 hn).2
          have hW : W n = 1 := by
            simp only [W]
            rw [sum_eq_single_of_mem ∅ h0]
            · simp [ind, hl]
            · intro S hS hne
              obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.2 hne
              have : ¬ ∀ q ∈ S, n ≡ r q [ZMOD q] := fun h => hnQ q (hD S hS hq) (h q hq)
              simp [ind, this]
          rw [hW]; norm_num
      _ ≤ ∑ n ∈ J, W n ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ => sq_nonneg _
  have hexpand : ∑ n ∈ J, W n ^ 2 = ∑ S ∈ D, ∑ T ∈ D, lam S * lam T *
      (((Ioc a (a + N)).filter
        (fun n => n ≡ c [ZMOD p] ∧ ∀ q ∈ S ∪ T, n ≡ r q [ZMOD q])).card : ℝ) := by
    have hind : ∀ S T n, ind S n * ind T n = ind (S ∪ T) n := by
      intro S T n
      simp only [ind]
      by_cases hS : ∀ q ∈ S, n ≡ r q [ZMOD q] <;> by_cases hT : ∀ q ∈ T, n ≡ r q [ZMOD q]
      · have : ∀ q ∈ S ∪ T, n ≡ r q [ZMOD q] := by
          intro q hq; rcases mem_union.1 hq with h | h
          · exact hS q h
          · exact hT q h
        simp only [eq_true hS, eq_true hT, eq_true this, ↓reduceIte, mul_one]
      · have : ¬ ∀ q ∈ S ∪ T, n ≡ r q [ZMOD q] := fun h =>
          hT fun q hq => h q (mem_union_right _ hq)
        simp only [eq_true hS, eq_false hT, eq_false this, ↓reduceIte, mul_zero]
      · have : ¬ ∀ q ∈ S ∪ T, n ≡ r q [ZMOD q] := fun h =>
          hS fun q hq => h q (mem_union_left _ hq)
        simp only [eq_false hS, eq_true hT, eq_false this, ↓reduceIte, zero_mul]
      · have : ¬ ∀ q ∈ S ∪ T, n ≡ r q [ZMOD q] := fun h =>
          hS fun q hq => h q (mem_union_left _ hq)
        simp only [eq_false hS, eq_false hT, eq_false this, ↓reduceIte, zero_mul]
    have hcard : ∀ U : Finset ℕ, (((Ioc a (a + N)).filter
        (fun n => n ≡ c [ZMOD p] ∧ ∀ q ∈ U, n ≡ r q [ZMOD q])).card : ℝ) =
          ∑ n ∈ J, ind U n := by
      intro U
      rw [← filter_filter, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter]
    calc ∑ n ∈ J, W n ^ 2 = ∑ n ∈ J, ∑ S ∈ D, ∑ T ∈ D, lam S * lam T * ind (S ∪ T) n := by
          apply sum_congr rfl; intro n _
          simp only [W, sq, sum_mul_sum]
          apply sum_congr rfl; intro S _; apply sum_congr rfl; intro T _
          rw [← hind]; ring
      _ = ∑ S ∈ D, ∑ T ∈ D, ∑ n ∈ J, lam S * lam T * ind (S ∪ T) n := by
          rw [sum_comm]; apply sum_congr rfl; intro S _; rw [sum_comm]
      _ = _ := by
          apply sum_congr rfl; intro S _; apply sum_congr rfl; intro T _
          rw [hcard, mul_sum]
  rw [hexpand] at hcount
  refine le_trans hcount ?_
  rw [sq, sum_mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum; intro S hS
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum; intro T hT
  have hU : ∀ q ∈ S ∪ T, q.Prime := fun q hq => by
    rcases mem_union.1 hq with h | h
    · exact hQ q (hD S hS h)
    · exact hQ q (hD T hT h)
  have hpU : p ∉ S ∪ T := fun h => by
    rcases mem_union.1 h with h | h
    · exact hpQ (hD S hS h)
    · exact hpQ (hD T hT h)
  have hb := abs_le.1 (count_system_bounds (S ∪ T) hU hp hpU a N c r)
  have hpos := dS_pos hU
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have e : (N : ℝ) / p * (lam S * lam T / dS (S ∪ T)) = lam S * lam T * (N / (p * dS (S ∪ T))) := by
    field_simp
  rw [e]
  set X := (((Ioc a (a + N)).filter
        (fun n => n ≡ c [ZMOD p] ∧ ∀ q ∈ S ∪ T, n ≡ r q [ZMOD q])).card : ℝ)
  set Z := (N : ℝ) / (p * dS (S ∪ T))
  have : lam S * lam T * (X - Z) ≤ |lam S| * |lam T| := by
    have h1 : |lam S * lam T * (X - Z)| ≤ |lam S| * |lam T| := by
      rw [abs_mul, abs_mul]
      have : |X - Z| ≤ 1 := abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩
      have h0 : 0 ≤ |lam S| * |lam T| := by positivity
      nlinarith [abs_nonneg (X - Z)]
    exact le_trans (le_abs_self _) h1
  nlinarith

end ErdosRuzsaPrimeCovers
