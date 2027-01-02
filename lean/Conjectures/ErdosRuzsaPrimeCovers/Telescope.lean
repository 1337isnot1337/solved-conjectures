import Conjectures.ErdosRuzsaPrimeCovers.Crossing

/-!
# The expected counts of section 1

Adding an independent uniform class at each omitted prime multiplies the expected number of
survivors by `1 - 1/q`.  We use this expectation directly:
`B(m) = #{n ∈ (a, a+N] avoiding the selected classes below m} · ∏_{q < m, q ∉ P} (1 - 1/q)`.
The loss `D_m = B(m) - B(m+1)` vanishes unless `m` is prime, equals `B(m)/m` at an omitted prime
(estimate (4)), and equals the omitted product times the survivors in the class of `m` at a
selected prime (the quantity bounded in (5)).
-/

namespace ErdosRuzsaPrimeCovers

open Finset Real

variable (N : ℕ) (a : ℤ) (P : Finset ℕ) (r : ℕ → ℤ)

/-- Survivors of the selected classes at primes below `m`. -/
noncomputable def Acnt (m : ℕ) : ℕ := by
  classical exact ((Ioc a (a + N)).filter
    (fun n => ∀ q ∈ Nat.primesBelow m, q ∈ P → ¬ n ≡ r q [ZMOD q])).card

/-- `∏_{q < m, q ∉ P} (1 - 1/q)`. -/
noncomputable def Pim (m : ℕ) : ℝ := by
  classical exact ∏ q ∈ (Nat.primesBelow m).filter (· ∉ P), (1 - 1 / (q : ℝ))

/-- The expected count `B(m)`. -/
noncomputable def Bm (m : ℕ) : ℝ := (Acnt N a P r m : ℝ) * Pim P m

theorem Pim_pos (m : ℕ) : 0 < Pim P m := by
  classical
  unfold Pim
  exact prod_one_sub_pos _ fun q hq => Nat.prime_of_mem_primesBelow (mem_filter.1 hq).1

theorem Pim_le_one (m : ℕ) : Pim P m ≤ 1 := by
  classical
  unfold Pim
  exact prod_one_sub_le_one _ fun q hq => Nat.prime_of_mem_primesBelow (mem_filter.1 hq).1

theorem Bm_nonneg (m : ℕ) : 0 ≤ Bm N a P r m :=
  mul_nonneg (Nat.cast_nonneg _) (Pim_pos P m).le

theorem Bm_nonprime {m : ℕ} (hm : ¬ m.Prime) : Bm N a P r (m + 1) = Bm N a P r m := by
  classical
  unfold Bm Acnt Pim
  rw [Nat.primesBelow_succ]
  simp only [hm, ↓reduceIte]

theorem Bm_missing {m : ℕ} (hm : m.Prime) (hmP : m ∉ P) :
    Bm N a P r (m + 1) = Bm N a P r m * (1 - 1 / (m : ℝ)) := by
  classical
  have hmB : m ∉ Nat.primesBelow m := fun h => lt_irrefl m (Nat.mem_primesBelow.1 h).1
  unfold Bm Acnt Pim
  rw [Nat.primesBelow_succ]
  simp only [hm, ↓reduceIte]
  have hA : ((Ioc a (a + N)).filter
      (fun n => ∀ q ∈ insert m (Nat.primesBelow m), q ∈ P → ¬ n ≡ r q [ZMOD q])) =
      ((Ioc a (a + N)).filter
      (fun n => ∀ q ∈ Nat.primesBelow m, q ∈ P → ¬ n ≡ r q [ZMOD q])) := by
    apply filter_congr; intro n _
    simp only [mem_insert, forall_eq_or_imp, hmP, false_imp_iff, true_and]
  rw [hA, filter_insert]
  simp only [hmP, not_false_eq_true, ↓reduceIte]
  rw [prod_insert (fun h => hmB (mem_filter.1 h).1)]
  ring

/-- The class of a selected prime `m` among the survivors below `m`. -/
noncomputable def classCnt (m : ℕ) : ℕ := by
  classical exact ((Ioc a (a + N)).filter (fun n => n ≡ r m [ZMOD m] ∧
    ∀ q ∈ (Nat.primesBelow m).filter (· ∈ P), ¬ n ≡ r q [ZMOD q])).card

theorem Bm_selected {m : ℕ} (hm : m.Prime) (hmP : m ∈ P) :
    Bm N a P r m - Bm N a P r (m + 1) = Pim P m * classCnt N a P r m := by
  classical
  unfold Bm Acnt Pim classCnt
  rw [Nat.primesBelow_succ]
  simp only [hm, ↓reduceIte]
  have hmB : m ∉ Nat.primesBelow m := fun h => lt_irrefl m (Nat.mem_primesBelow.1 h).1
  rw [filter_insert]
  simp only [hmP, not_true_eq_false, ↓reduceIte]
  set F := (Ioc a (a + N)).filter
      (fun n => ∀ q ∈ Nat.primesBelow m, q ∈ P → ¬ n ≡ r q [ZMOD q])
  have hsplit := card_filter_add_card_filter_not (s := F) (fun n => ¬ n ≡ r m [ZMOD m])
  have h1 : F.filter (fun n => ¬ n ≡ r m [ZMOD m]) = (Ioc a (a + N)).filter
      (fun n => ∀ q ∈ insert m (Nat.primesBelow m), q ∈ P → ¬ n ≡ r q [ZMOD q]) := by
    rw [filter_filter]
    apply filter_congr; intro n _
    simp only [mem_insert, forall_eq_or_imp, hmP, true_imp_iff]
    tauto
  have h2 : F.filter (fun n => ¬ ¬ n ≡ r m [ZMOD m]) = (Ioc a (a + N)).filter
      (fun n => n ≡ r m [ZMOD m] ∧
        ∀ q ∈ (Nat.primesBelow m).filter (· ∈ P), ¬ n ≡ r q [ZMOD q]) := by
    rw [filter_filter]
    apply filter_congr; intro n _
    simp only [not_not, mem_filter]
    constructor
    · rintro ⟨h, h'⟩; exact ⟨h', fun q hq => h q hq.1 hq.2⟩
    · rintro ⟨h', h⟩; exact ⟨fun q hq hqP => h q ⟨hq, hqP⟩, h'⟩
  rw [h1, h2] at hsplit
  rw [← hsplit]
  push_cast
  ring

theorem Bm_succ_le (m : ℕ) : Bm N a P r (m + 1) ≤ Bm N a P r m := by
  by_cases hm : m.Prime
  · by_cases hmP : m ∈ P
    · have := Bm_selected N a P r hm hmP
      have : 0 ≤ Pim P m * classCnt N a P r m := mul_nonneg (Pim_pos P m).le (Nat.cast_nonneg _)
      linarith
    · rw [Bm_missing N a P r hm hmP]
      have h0 := Bm_nonneg N a P r m
      have h1 : 0 ≤ 1 / (m : ℝ) := by positivity
      nlinarith
  · rw [Bm_nonprime N a P r hm]

theorem Bm_anti {m m' : ℕ} (h : m ≤ m') : Bm N a P r m' ≤ Bm N a P r m := by
  induction m', h using Nat.le_induction with
  | base => exact le_refl _
  | succ k _ ih => exact le_trans (Bm_succ_le N a P r k) ih

/-- Telescoping over the primes in `(a', b']`. -/
theorem Bm_telescope {a' b' : ℕ} (hab : a' ≤ b') :
    Bm N a P r (a' + 1) - Bm N a P r (b' + 1) =
      ∑ m ∈ (Ioc a' b').filter Nat.Prime, (Bm N a P r m - Bm N a P r (m + 1)) := by
  have h := tel (fun n => -Bm N a P r (n + 1)) hab
  rw [sum_filter]
  have e : ∀ n ∈ Ioc a' b', (-Bm N a P r (n + 1) - -Bm N a P r (n - 1 + 1)) =
      if n.Prime then Bm N a P r n - Bm N a P r (n + 1) else 0 := by
    intro n hn
    have : n - 1 + 1 = n := by rw [mem_Ioc] at hn; omega
    rw [this]
    split_ifs with hp
    · ring
    · rw [Bm_nonprime N a P r hp]; ring
  rw [← sum_congr rfl e, h]
  ring

end ErdosRuzsaPrimeCovers
