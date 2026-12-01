import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Tactic

/-! Counting derangements by the number of cycles for the rook expansion. -/

open Finset

namespace NemethSeberryShu

noncomputable section

/-- The permutations of `m` labels with full support and exactly `a` cycles. -/
def rookDerangementsByCycles (m a : ℕ) : Finset (Equiv.Perm (Fin m)) :=
  univ.filter fun σ => σ.support = univ ∧ σ.cycleType.card = a

@[simp]
theorem mem_rookDerangementsByCycles {m a : ℕ} {σ : Equiv.Perm (Fin m)} :
    σ ∈ rookDerangementsByCycles m a ↔ (∀ i, σ i ≠ i) ∧ σ.cycleType.card = a := by
  simp [rookDerangementsByCycles, Finset.eq_univ_iff_forall, Equiv.Perm.mem_support]

theorem rookDerangementsByCycles_cycles_le {m a : ℕ} {σ : Equiv.Perm (Fin m)}
    (hσ : σ ∈ rookDerangementsByCycles m a) : a ≤ m / 2 := by
  obtain ⟨hs, hc⟩ := (mem_filter.mp hσ).2
  have hsum : σ.cycleType.sum = m := by
    rw [Equiv.Perm.sum_cycleType, hs, card_univ, Fintype.card_fin]
  have htwo : σ.cycleType.card • (2 : ℕ) ≤ σ.cycleType.sum :=
    Multiset.card_nsmul_le_sum fun _ h => Equiv.Perm.two_le_of_mem_cycleType h
  simp only [nsmul_eq_mul, Nat.cast_id, hc, hsum] at htwo
  omega

private theorem countPerms_mul_factorials (M : Multiset ℕ) :
    (∏ n ∈ M.toFinset, (M.count n).factorial) * M.countPerms = M.card.factorial := by
  have h := Nat.multinomial_spec (s := M.toFinsupp.support) (f := M.toFinsupp)
  have hsum : (∑ n ∈ M.toFinsupp.support, M.toFinsupp n) = M.card := by
    simp
  rw [hsum] at h
  simpa [Multiset.countPerms, Finsupp.multinomial_eq, Multiset.toFinsupp_support] using h

private theorem card_cycleType_fiber_mul_le {m a : ℕ} (M : Multiset ℕ)
    (hsum : M.sum = m) (hcard : M.card = a) (hparts : ∀ n ∈ M, 2 ≤ n) :
    ((rookDerangementsByCycles m a).filter (fun σ => σ.cycleType = M)).card *
        a.factorial * 2 ^ a ≤ m.factorial * M.countPerms := by
  have hfiber := Equiv.Perm.card_of_cycleType_mul_eq (Fin m) M
  simp only [Fintype.card_fin, hsum, le_refl, true_and, Nat.sub_self, Nat.factorial_zero,
    one_mul, ite_eq_left hparts] at hfiber
  have hsub : (rookDerangementsByCycles m a).filter (fun σ => σ.cycleType = M) ⊆
      (univ.filter fun σ : Equiv.Perm (Fin m) => σ.cycleType = M) := by
    intro σ hσ
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hσ).2⟩
  have hprod : 2 ^ a ≤ M.prod := hcard ▸ Multiset.pow_card_le_prod hparts
  calc
    _ ≤ (univ.filter fun σ : Equiv.Perm (Fin m) => σ.cycleType = M).card *
          a.factorial * M.prod := Nat.mul_le_mul (Nat.mul_le_mul_right _ (card_le_card hsub)) hprod
    _ = m.factorial * M.countPerms := by
      rw [← hfiber, ← hcard, ← countPerms_mul_factorials]
      ring

private theorem prod_map_half_pow (M : Multiset ℕ) :
    (M.map fun n => (1 / 2 : ℝ) ^ n).prod = (1 / 2 : ℝ) ^ M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons n M ih => rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, pow_add]

private theorem sum_countPerms_le (m a : ℕ) :
    ∑ M ∈ ((Ico 2 (m + 1)).sym a).filter (fun M => M.val.sum = m), M.val.countPerms ≤ 2 ^ m := by
  let S := (Ico 2 (m + 1)).sym a
  let T := S.filter (fun M => M.val.sum = m)
  let w (M : Sym ℕ a) : ℝ := M.val.countPerms * (M.val.map fun n => (1 / 2 : ℝ) ^ n).prod
  have hgeom : (∑ n ∈ Ico 2 (m + 1), (1 / 2 : ℝ) ^ n) ≤ 1 :=
    (geom_sum_Ico_le_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).trans
      (by norm_num)
  have hnonneg : ∀ M, 0 ≤ w M := by
    intro M
    dsimp only [w]
    rw [prod_map_half_pow]
    positivity
  have hbound : (∑ M ∈ T, (M.val.countPerms : ℝ)) * (1 / 2 : ℝ) ^ m ≤ 1 := by
    calc
      _ = ∑ M ∈ T, w M := by
        rw [sum_mul]
        apply sum_congr rfl
        intro M hM
        dsimp only [w]
        rw [prod_map_half_pow, (mem_filter.mp hM).2]
      _ ≤ ∑ M ∈ S, w M := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun M _ _ => hnonneg M
      _ = (∑ n ∈ Ico 2 (m + 1), (1 / 2 : ℝ) ^ n) ^ a := (Finset.sum_pow _ _).symm
      _ ≤ 1 := pow_le_one₀ (sum_nonneg fun _ _ => by positivity) hgeom
  have hinv : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by
    rw [← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow]
  have hreal : (∑ M ∈ T, (M.val.countPerms : ℝ)) ≤ (2 : ℝ) ^ m := by
    calc
      _ = ((∑ M ∈ T, (M.val.countPerms : ℝ)) * (1 / 2 : ℝ) ^ m) * 2 ^ m := by
        rw [mul_assoc, hinv, mul_one]
      _ ≤ 1 * 2 ^ m := mul_le_mul_of_nonneg_right hbound (by positivity)
      _ = _ := one_mul _
  exact_mod_cast hreal

/-- Multiplying the cardinality by `a!` and by `2^a` gives a bound uniform in `a`. -/
theorem rookDerangementsByCycles_card_mul_le (m a : ℕ) :
    (rookDerangementsByCycles m a).card * a.factorial * 2 ^ a ≤ m.factorial * 2 ^ m := by
  let T := ((Ico 2 (m + 1)).sym a).filter (fun M => M.val.sum = m)
  let emb : Sym ℕ a ↪ Multiset ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have hmaps : ∀ σ ∈ rookDerangementsByCycles m a, σ.cycleType ∈ T.map emb := by
    intro σ hσ
    obtain ⟨hsupport, hcard⟩ := (mem_filter.mp hσ).2
    have hsum : σ.cycleType.sum = m := by
      rw [Equiv.Perm.sum_cycleType, hsupport, card_univ, Fintype.card_fin]
    refine mem_map.mpr ⟨⟨σ.cycleType, hcard⟩, mem_filter.mpr ⟨?_, hsum⟩, rfl⟩
    apply mem_sym_iff.mpr
    intro n hn
    change n ∈ σ.cycleType at hn
    exact mem_Ico.mpr ⟨Equiv.Perm.two_le_of_mem_cycleType hn,
      Nat.lt_succ_of_le (hsum ▸ Multiset.le_sum_of_mem hn)⟩
  rw [card_eq_sum_card_fiberwise hmaps, sum_map, sum_mul, sum_mul]
  calc
    _ ≤ ∑ M ∈ T, m.factorial * M.val.countPerms := by
      apply sum_le_sum
      intro M hM
      exact card_cycleType_fiber_mul_le M.val (mem_filter.mp hM).2 M.property
        (fun n hn => (mem_Ico.mp (mem_sym_iff.mp (mem_filter.mp hM).1 n hn)).1)
    _ = m.factorial * ∑ M ∈ T, M.val.countPerms := (mul_sum _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_countPerms_le m a)

/-- The number of derangements of `m` labels having `a` cycles. -/
theorem rookDerangementsByCycles_card_le (m a : ℕ) :
    ((rookDerangementsByCycles m a).card : ℝ) ≤
      (m.factorial : ℝ) / a.factorial * (1 / 2 : ℝ) ^ a * 2 ^ m := by
  have h : ((rookDerangementsByCycles m a).card : ℝ) * a.factorial * (2 : ℝ) ^ a ≤
      (m.factorial : ℝ) * 2 ^ m := by exact_mod_cast rookDerangementsByCycles_card_mul_le m a
  rw [mul_assoc, ← le_div_iff₀ (by positivity)] at h
  convert h using 1
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul, inv_pow]
  ring

private theorem factorial_le_cycle_pair_scale {m a b : ℕ} (hab : a + b ≤ m) :
    m.factorial ≤ (a.factorial * 2 ^ a) * (b.factorial * 2 ^ b) * m ^ (m - a - b) := by
  have hsub : m - (m - (a + b)) = a + b := by omega
  have hchoose : (a + b).choose a * a.factorial * b.factorial = (a + b).factorial := by
    simpa only [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  calc
    _ = (a + b).factorial * m.descFactorial (m - (a + b)) := by
      rw [← Nat.factorial_mul_descFactorial (Nat.sub_le m (a + b)), hsub]
    _ ≤ (2 ^ (a + b) * a.factorial * b.factorial) * m ^ (m - (a + b)) := by
      rw [← hchoose]
      exact Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow (a + b) a)))
        (Nat.descFactorial_le_pow _ _)
    _ = _ := by rw [pow_add, Nat.sub_sub]; ring

/-- The pair count with prescribed cycle numbers, multiplied out over `m!`. -/
theorem rookDerangementsByCycles_pair_card_le (m a b : ℕ) :
    (rookDerangementsByCycles m a).card * (rookDerangementsByCycles m b).card ≤
      m.factorial * (4 ^ m * m ^ (m - a - b)) := by
  by_cases ha : (rookDerangementsByCycles m a).Nonempty
  · by_cases hb : (rookDerangementsByCycles m b).Nonempty
    · obtain ⟨σ, hσ⟩ := ha
      obtain ⟨τ, hτ⟩ := hb
      have ha' := rookDerangementsByCycles_cycles_le hσ
      have hb' := rookDerangementsByCycles_cycles_le hτ
      have hab : a + b ≤ m := by omega
      let Q := (a.factorial * 2 ^ a) * (b.factorial * 2 ^ b)
      have hQ : 0 < Q := by dsimp [Q]; positivity
      apply Nat.le_of_mul_le_mul_right _ hQ
      calc
        _ = ((rookDerangementsByCycles m a).card * a.factorial * 2 ^ a) *
            ((rookDerangementsByCycles m b).card * b.factorial * 2 ^ b) := by dsimp [Q]; ring
        _ ≤ (m.factorial * 2 ^ m) * (m.factorial * 2 ^ m) :=
          Nat.mul_le_mul (rookDerangementsByCycles_card_mul_le m a)
            (rookDerangementsByCycles_card_mul_le m b)
        _ = (m.factorial * 4 ^ m) * m.factorial := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, mul_pow]
          ring
        _ ≤ (m.factorial * 4 ^ m) * (Q * m ^ (m - a - b)) :=
          Nat.mul_le_mul_left _ (factorial_le_cycle_pair_scale hab)
        _ = _ := by ring
    · simp [Finset.not_nonempty_iff_eq_empty.mp hb]
  · simp [Finset.not_nonempty_iff_eq_empty.mp ha]

/-- The pair count after the factorial normalization in a rook coefficient. -/
theorem rookDerangementsByCycles_pair_card_div_le (m a b : ℕ) :
    ((rookDerangementsByCycles m a).card : ℝ) * (rookDerangementsByCycles m b).card /
      (m.factorial : ℝ) ≤ 4 ^ m * (m : ℝ) ^ (m - a - b) := by
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_comm _ (m.factorial : ℝ)]
  exact_mod_cast rookDerangementsByCycles_pair_card_le m a b

end

end NemethSeberryShu
