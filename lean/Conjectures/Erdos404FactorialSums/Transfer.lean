import Conjectures.Erdos404FactorialSums.Asymptotic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Erdős #404, fixed start: transfer of subset-sum covering to factorials

§2 of `fixed-start.md`. The factorials `(n+i)! = n! · (n+1)(n+2)⋯(n+i)` with indices in one
row share the factor `n!`; covering residues by subset sums of the normalized products
cancels the next digits of the running sum. Rows `m = 1, …, p^(2H) - 2` each gain the full
valuation jump `1 + v_p(m+1) ≤ 2H`.
-/

namespace Erdos404FactorialSums

open Finset

/-- The covering property of `subset_sums_cover` for a given constant `C`. -/
def CoverProp (C : ℝ) : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ (a : ℤ) (N : ℕ) (u : ℕ → ZMod q), (∀ j < N, IsUnit (u j)) →
    (∀ j, j + 1 < N → u (j + 1) = (a + j) * u j) →
    Real.exp (C * Real.sqrt (Real.log q * Real.log (Real.log q))) ≤ N →
    ∀ b : ZMod q, ∃ S ⊆ range N, ∑ j ∈ S, u j = b

theorem coverProp_exists : ∃ C : ℝ, 0 < C ∧ CoverProp C := subset_sums_cover

theorem asc_coprime {p : ℕ} (hp : p.Prime) (s : ℕ) :
    ∀ k, (∀ j < k, ¬ p ∣ s + j) → Nat.Coprime (s.ascFactorial k) p := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro h
    rw [Nat.ascFactorial_succ]
    refine Nat.Coprime.mul_left ?_ (ih fun j hj => h j (by omega))
    exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr (h k (by omega))).symm

/-- Covering by subset sums of normalized row products `s (s+1) ⋯ (s+i+δ-1)`. -/
theorem asc_cover {C : ℝ} (hcov : CoverProp C) {p : ℕ} (hp : p.Prime) (e : ℕ)
    (hq : 3 ≤ p ^ e) (s δ N : ℕ) (hnd : ∀ j, j + 1 < N + δ → ¬ p ∣ s + j)
    (hN : Real.exp (C * Real.sqrt (Real.log ((p ^ e : ℕ) : ℝ) *
      Real.log (Real.log ((p ^ e : ℕ) : ℝ)))) ≤ N) :
    ∀ b : ZMod (p ^ e), ∃ S ⊆ range N,
      ∑ i ∈ S, ((s.ascFactorial (i + δ) : ℕ) : ZMod (p ^ e)) = b := by
  refine hcov (p ^ e) hq ((s : ℤ) + δ) N (fun i => ((s.ascFactorial (i + δ) : ℕ) : ZMod (p ^ e)))
    ?_ ?_ hN
  · intro i hi
    rw [ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.pow_right e (asc_coprime hp s _ fun j hj => hnd j (by omega))
  · intro j hj
    rw [show j + 1 + δ = (j + δ).succ by omega, Nat.ascFactorial_succ]
    push_cast; ring

/-- One row step: if `p^V ∣ T` with `V = v_p(n!)`, then some terms `n! · A_i` raise the
divisibility to `p^(V + e)`. -/
theorem row_step (p : ℕ) [hp : Fact p.Prime] (e n N : ℕ) (A : ℕ → ℕ)
    (hcov : ∀ b : ZMod (p ^ e), ∃ S ⊆ range N, ∑ i ∈ S, (A i : ZMod (p ^ e)) = b)
    (T : ℕ) (hT : p ^ padicValNat p n.factorial ∣ T) :
    ∃ S ⊆ range N, p ^ (padicValNat p n.factorial + e) ∣ T + ∑ i ∈ S, n.factorial * A i := by
  set V := padicValNat p n.factorial with hV
  obtain ⟨σ, rfl⟩ := hT
  obtain ⟨w, hw⟩ : p ^ V ∣ n.factorial := pow_padicValNat_dvd
  have hwcop : Nat.Coprime w p := by
    refine ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr ?_).symm
    intro hpw
    apply pow_succ_padicValNat_not_dvd (p := p) (Nat.factorial_ne_zero n)
    rw [← hV, hw, pow_succ]
    exact mul_dvd_mul_left _ hpw
  have hunit : IsUnit (w : ZMod (p ^ e)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (Nat.Coprime.pow_right e hwcop)
  obtain ⟨S, hS, hsum⟩ := hcov (-(σ : ZMod (p ^ e)) * ↑hunit.unit⁻¹)
  refine ⟨S, hS, ?_⟩
  have hdiv : p ^ e ∣ σ + w * ∑ i ∈ S, A i := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hsum]
    have : (w : ZMod (p ^ e)) * ↑hunit.unit⁻¹ = 1 := hunit.mul_val_inv
    linear_combination (-(σ : ZMod (p ^ e))) * this
  have e2 : p ^ V * σ + ∑ i ∈ S, n.factorial * A i = p ^ V * (σ + w * ∑ i ∈ S, A i) := by
    simp only [hw, mul_add, Finset.mul_sum, mul_assoc]
  rw [e2, pow_add]
  exact mul_dvd_mul_left _ hdiv

/-- The valuation jump between consecutive multiples of `p` is at most `2H`. -/
theorem jump_le (p : ℕ) [hp : Fact p.Prime] (H m : ℕ) (hm : m + 1 < p ^ (2 * H)) :
    padicValNat p (p * (m + 1)).factorial ≤ padicValNat p (p * m).factorial + 2 * H := by
  rw [padicValNat_factorial_mul, padicValNat_factorial_mul, Nat.factorial_succ,
    padicValNat.mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m)]
  have hv : padicValNat p (m + 1) < 2 * H := by
    have h1 : p ^ padicValNat p (m + 1) ≤ m + 1 :=
      Nat.le_of_dvd (Nat.succ_pos m) pow_padicValNat_dvd
    exact (pow_lt_pow_iff_right₀ hp.out.one_lt).mp (lt_of_le_of_lt h1 hm)
  have : padicValNat p m.succ = padicValNat p (m + 1) := rfl
  omega

/-- The combinatorial core of the fixed-start theorem. -/
theorem fixed_start_core (p : ℕ) [hp : Fact p.Prime] (H a : ℕ) (hH : 1 ≤ H) (ha : 1 ≤ a)
    (hap : 2 * a ≤ p)
    (hrow : ∀ m : ℕ, ∀ b : ZMod (p ^ (2 * H)), ∃ S ⊆ range p,
      ∑ i ∈ S, (((p * m + 1).ascFactorial (i + 0) : ℕ) : ZMod (p ^ (2 * H))) = b)
    (hbase : ∀ b : ZMod (p ^ 1), ∃ S ⊆ range (p - 1 - a),
      ∑ j ∈ S, (((a + 1).ascFactorial (j + 1) : ℕ) : ZMod (p ^ 1)) = b) :
    ∃ S : Finset ℕ, a ∈ S ∧ (∀ k ∈ S, a ≤ k) ∧
      p ^ (2 * H) - 1 ≤ padicValNat p (∑ k ∈ S, k.factorial) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hap' : a < p := by omega
  set M := p ^ (2 * H) with hM
  have hM4 : 4 ≤ M := by
    have : p ^ 2 ≤ p ^ (2 * H) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have claim : ∀ m, 1 ≤ m → m ≤ M - 1 → ∃ S : Finset ℕ, (∀ k ∈ S, a < k ∧ k < p * m) ∧
      p ^ padicValNat p (p * m).factorial ∣ a.factorial + ∑ k ∈ S, k.factorial := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨S', hS', hdiv⟩ := row_step p 1 a (p - 1 - a)
        (fun j => (a + 1).ascFactorial (j + 1)) hbase a.factorial pow_padicValNat_dvd
      refine ⟨S'.image (fun j => a + 1 + j), ?_, ?_⟩
      · intro k hk
        rw [mem_image] at hk
        obtain ⟨j, hj, rfl⟩ := hk
        have := mem_range.mp (hS' hj)
        omega
      · have hV1 : padicValNat p (p * 1).factorial = 1 := by
          rw [padicValNat_factorial_mul]; simp
        rw [hV1]
        rw [sum_image (fun x _ y _ h => by omega)]
        have e : ∑ j ∈ S', a.factorial * (a + 1).ascFactorial (j + 1) =
            ∑ j ∈ S', (a + 1 + j).factorial := by
          refine sum_congr rfl fun j _ => ?_
          rw [Nat.factorial_mul_ascFactorial]; congr 1; ring
        rw [← e]
        exact (pow_dvd_pow p (by omega)).trans hdiv
    | succ m hm1 ih =>
      intro hmM
      obtain ⟨S, hS, hdiv⟩ := ih (by omega)
      obtain ⟨Sr, hSr, hdiv'⟩ := row_step p (2 * H) (p * m) p
        (fun i => (p * m + 1).ascFactorial (i + 0)) (hrow m) _ hdiv
      have hdisj : Disjoint S (Sr.image (fun i => p * m + i)) := by
        rw [Finset.disjoint_left]
        intro k hk hk2
        rw [mem_image] at hk2
        obtain ⟨i, _, rfl⟩ := hk2
        have := (hS _ hk).2
        omega
      refine ⟨S ∪ Sr.image (fun i => p * m + i), ?_, ?_⟩
      · intro k hk
        rw [mem_union] at hk
        rcases hk with hk | hk
        · have := hS k hk
          constructor
          · exact this.1
          · have : p * m ≤ p * (m + 1) := Nat.mul_le_mul_left _ (by omega)
            omega
        · rw [mem_image] at hk
          obtain ⟨i, hi, rfl⟩ := hk
          have hi' := mem_range.mp (hSr hi)
          have : p ≤ p * m := Nat.le_mul_of_pos_right _ hm1
          constructor
          · omega
          · rw [Nat.mul_succ]; omega
      · rw [sum_union hdisj, sum_image (fun x _ y _ h => by omega), ← add_assoc]
        have e : ∑ i ∈ Sr, (p * m).factorial * (p * m + 1).ascFactorial (i + 0) =
            ∑ i ∈ Sr, (p * m + i).factorial := by
          refine sum_congr rfl fun i _ => ?_
          rw [add_zero, Nat.factorial_mul_ascFactorial]
        rw [← e]
        exact (pow_dvd_pow p (jump_le p H m (by omega))).trans hdiv'
  obtain ⟨S, hS, hdiv⟩ := claim (M - 1) (by omega) le_rfl
  have haS : a ∉ S := fun h => absurd (hS a h).1 (lt_irrefl a)
  refine ⟨insert a S, mem_insert_self a S, ?_, ?_⟩
  · intro k hk
    rw [mem_insert] at hk
    rcases hk with rfl | hk
    · exact le_rfl
    · exact (hS k hk).1.le
  · rw [sum_insert haS]
    have hT : a.factorial + ∑ k ∈ S, k.factorial ≠ 0 := by
      have := Nat.factorial_pos a; omega
    have hle := (padicValNat_dvd_iff_le hT).mp hdiv
    rw [padicValNat_factorial_mul] at hle
    omega

end Erdos404FactorialSums
