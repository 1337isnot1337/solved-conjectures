import Conjectures.FerayWordCycleProfile

/-! Size biasing a cycle bin and the two moments needed for the leading
character in the sharp total-variation estimate for Féray's word. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

theorem profileMean_const (n : ℕ) (c : ℝ) : profileMean n (fun _ => c) = c := by
  simp only [profileMean, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (Nat.factorial_pos n).ne')

/-- Weight by the number of letters in cycles of length `k+1`. The result
is the law of a forced cycle of that length plus a uniform remainder. -/
theorem profileMean_weighted (n : ℕ) (k : Fin (n+1)) (f : (ℕ → ℕ) → ℝ) :
    profileMean (n+1) (fun w => (w (k.val+1) : ℝ) * f w) =
      profileMean (n-k.val) (fun w => f (oneCycle (k.val+1) + w)) := by
  let G := fun (a : ℕ) (w : ℕ → ℕ) => if a = k.val+1 then f (oneCycle a + w) else 0
  have h (i : Fin (n+1)) :
      (∑ π : S (n+1), G (cycleLength π i) (otherCycles π i)) =
        (Nat.factorial n : ℝ) * profileMean (n-k.val) (fun w => f (oneCycle (k.val+1) + w)) := by
    rw [sum_marked_with_remainder, Finset.sum_eq_single k]
    · simp only [G, ↓reduceIte]
    · intro j _ hj
      have hne : j.val ≠ k.val := fun e => hj (Fin.ext e)
      simp [G, hne, profileMean]
    · simp
  have hπ (π : S (n+1)) : (cycleProfile π (k.val+1) : ℝ) * f (cycleProfile π) =
      ∑ i, G (cycleLength π i) (otherCycles π i) := by
    conv_lhs => lhs; arg 1; unfold cycleProfile
    rw [Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [G, ← cycleProfile_split, Nat.cast_ite, Nat.cast_zero, Nat.cast_one,
      ite_mul, one_mul, zero_mul]
  rw [profileMean]
  simp_rw [hπ]
  rw [Finset.sum_comm]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.factorial_succ, Nat.cast_mul]
  rw [← mul_assoc, mul_div_cancel_left₀]
  positivity

theorem profileMean_bin {t : ℕ} (ht : 0 < t) (h : t ≤ n) :
    profileMean n (fun w => (w t : ℝ)) = 1 := by
  cases n with
  | zero => omega
  | succ n =>
    cases t with
    | zero => omega
    | succ t =>
      simpa only [mul_one, profileMean_const] using
        profileMean_weighted n ⟨t, by omega⟩ (fun _ => 1)

theorem cycleLength_one_iff (π : S n) (i : Fin n) : cycleLength π i = 1 ↔ π i = i := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h
    have key (x : Fin n) (hx : π.SameCycle i x) : x = j := by
      have hmem : x ∈ Finset.univ.filter (π.SameCycle i) := by simp [hx]
      rwa [hj, Finset.mem_singleton] at hmem
    exact (key _ (by simp [SameCycle.refl])).trans (key i .rfl).symm
  · intro h
    apply Finset.card_eq_one.mpr
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h' => (h'.eq_of_left h).symm, fun e => e ▸ SameCycle.rfl⟩

/-- A nonfixed point is fixed by the square exactly on a two-cycle. -/
theorem cycleLength_two_iff (π : S n) (i : Fin n) :
    cycleLength π i = 2 ↔ π i ≠ i ∧ (π ^ 2) i = i := by
  let s := Finset.univ.filter (π.SameCycle i)
  have hi : i ∈ s := by simp [s, SameCycle.refl]
  have hp : π i ∈ s := by simp [s, SameCycle.refl]
  constructor
  · intro h
    have hn : π i ≠ i := fun he => by rw [(cycleLength_one_iff π i).mpr he] at h; contradiction
    have hsub : ({π i, i} : Finset (Fin n)) ⊆ s := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption
    have he := Finset.eq_of_subset_of_card_le hsub (show s.card ≤ _ from
      by rw [show s.card = 2 from h]; simp [hn])
    have hm : π (π i) ∈ s := by simp [s, SameCycle.refl]
    rw [← he, Finset.mem_insert, Finset.mem_singleton] at hm
    exact ⟨hn, by rw [sq, Perm.mul_apply]; exact hm.resolve_left (fun e => hn (π.injective e))⟩
  · rintro ⟨hn, hsq⟩
    rw [sq, Perm.mul_apply] at hsq
    have hs : s = {π i, i} := by
      apply Finset.Subset.antisymm _ (by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption)
      intro j hj
      obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hj).2.exists_nat_pow_eq
      clear hj
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply]
        rw [Finset.mem_insert, Finset.mem_singleton] at ih
        rcases ih with h | h <;> simp [h, hsq]
    change s.card = 2
    simp [hs, hn]

/-- The standard character in real coordinates. -/
def fixedExcess (π : S n) : ℝ := (cycleProfile π 1 : ℝ) - 1

theorem fixedExcess_conj (g π : S n) : fixedExcess (g * π * g⁻¹) = fixedExcess π := by
  unfold fixedExcess cycleProfile
  congr 2
  apply Fintype.sum_equiv g.symm
  intro i
  simpa only [Equiv.apply_symm_apply] using
    congrArg (fun a : ℕ => if a = 1 then 1 else 0 : ℕ → ℕ)
      (cycleLength_conjugate π g (g.symm i))

theorem fixedExcess_inv (π : S n) : fixedExcess π⁻¹ = fixedExcess π := by
  unfold fixedExcess cycleProfile
  have he (i : Fin n) : π⁻¹ i = i ↔ π i = i := by rw [Perm.inv_eq_iff_eq, eq_comm]
  simp only [cycleLength_one_iff, he]

theorem fixedExcess_one (n : ℕ) : fixedExcess (1 : S n) = (n : ℝ) - 1 := by
  simp [fixedExcess, cycleProfile, cycleLength_one_iff]

theorem fixedExcess_square (π : S n) :
    fixedExcess (π ^ 2) = fixedExcess π + cycleProfile π 2 := by
  have h : cycleProfile (π ^ 2) 1 = cycleProfile π 1 + cycleProfile π 2 := by
    unfold cycleProfile
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : π i = i
    · simp [cycleLength_one_iff, cycleLength_two_iff, sq, Perm.mul_apply, he]
    · simp [cycleLength_one_iff, cycleLength_two_iff, he]
  rw [fixedExcess, fixedExcess, h, Nat.cast_add]
  ring

theorem sum_fixedExcess (hn : 1 ≤ n) : (∑ π : S n, fixedExcess π) = 0 := by
  have h := profileMean_bin (t := 1) (by decide) hn
  rw [profileMean, div_eq_iff (by positivity), one_mul] at h
  simp [fixedExcess, Finset.sum_sub_distrib, h, Fintype.card_perm]

private theorem fixed_mixed (hn : 2 ≤ n) :
    (∑ π : S n, (cycleProfile π 1 : ℝ) * fixedExcess π) = (n.factorial : ℝ) := by
  cases n with
  | zero => omega
  | succ n =>
    have e : profileMean (n+1) (fun w => (w 1 : ℝ) * (w 1 - (1 : ℝ))) = 1 := by
      have h := profileMean_weighted n 0 (fun w => w 1 - (1 : ℝ))
      simpa [oneCycle, add_comm, profileMean_bin (n := n) (t := 1) (by decide) (by omega)] using h
    rw [profileMean, div_eq_iff (by positivity), one_mul] at e
    exact e

private theorem twoCycle_mixed (hn : 3 ≤ n) :
    (∑ π : S n, (cycleProfile π 2 : ℝ) * fixedExcess π) = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    have e := profileMean_weighted n ⟨1,by omega⟩ (fun w => w 1 - (1 : ℝ))
    have hz : profileMean (n-1) (fun w => w 1 - (1 : ℝ)) = 0 := by
      rw [profileMean, show (∑ π : S (n-1), ((cycleProfile π 1 : ℝ) - 1)) = 0 from
        sum_fixedExcess (by omega), zero_div]
    have h : profileMean (n+1) (fun w => (w 2 : ℝ) * (w 1 - (1 : ℝ))) = 0 := by
      simpa [oneCycle, hz] using e
    rwa [profileMean, div_eq_iff (by positivity), zero_mul] at h

theorem sum_fixedExcess_sq (hn : 2 ≤ n) :
    (∑ π : S n, fixedExcess π ^ 2) = (n.factorial : ℝ) := by
  have h (π : S n) : fixedExcess π ^ 2 = (cycleProfile π 1 : ℝ) * fixedExcess π -
      fixedExcess π := by unfold fixedExcess; ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, fixed_mixed hn, sum_fixedExcess (by omega), sub_zero]

/-- The numerator of the standard-character coefficient of the actual word. -/
theorem sum_fixedExcess_power (hn : 3 ≤ n) :
    (∑ π : S n, fixedExcess (π ^ 2) * fixedExcess π) = (n.factorial : ℝ) := by
  simp_rw [fixedExcess_square, add_mul, ← sq]
  rw [Finset.sum_add_distrib, sum_fixedExcess_sq (by omega), twoCycle_mixed hn, add_zero]

end
end FerayConjugatePowerWord.Mixture
