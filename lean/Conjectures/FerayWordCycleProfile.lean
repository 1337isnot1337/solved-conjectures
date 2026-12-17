import Conjectures.FerayWordMarkedCycle

/-! The joint law of a marked cycle and the lengths of all other cycles.
A histogram counts letters, so a cycle of length `a` contributes `a` in bin
`a`. This avoids any choice of labels when deleting the marked cycle. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

def cycleProfile (π : S n) (t : ℕ) : ℕ :=
  ∑ i, if cycleLength π i = t then 1 else 0

def oneCycle (a t : ℕ) : ℕ := if a = t then a else 0

def otherCycles (π : S n) (i : Fin n) (t : ℕ) : ℕ :=
  ∑ j, if π.SameCycle i j then 0 else if cycleLength π j = t then 1 else 0

theorem cycleProfile_split (π : S n) (i : Fin n) :
    cycleProfile π = oneCycle (cycleLength π i) + otherCycles π i := by
  funext t
  have he (j : Fin n) (h : π.SameCycle i j) : cycleLength π i = cycleLength π j := by
    unfold cycleLength
    congr 1
    apply Finset.filter_congr
    exact fun k _ => ⟨h.symm.trans, h.trans⟩
  have hsum : oneCycle (cycleLength π i) t =
      ∑ j, if π.SameCycle i j then (if cycleLength π i = t then 1 else 0) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    change oneCycle (cycleLength π i) t = cycleLength π i * _
    by_cases h : cycleLength π i = t <;> simp [oneCycle, h]
  rw [Pi.add_apply, hsum, otherCycles, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : π.SameCycle i j
  · simp [h, he j h]
  · simp [h]

private theorem conj_other (π g : S n) (i : Fin n) :
    otherCycles (g * π * g⁻¹) (g i) = otherCycles π i := by
  funext t
  symm
  apply Fintype.sum_equiv g
  intro j
  simp [sameCycle_conj, cycleLength_conjugate]

private theorem succ_length {π : S n} {p : Fin (n+1)} {j : Fin n}
    (h : ¬(decomposeFin.symm (p, π)).SameCycle 0 j.succ) :
    cycleLength (decomposeFin.symm (p, π)) j.succ = cycleLength π j := by
  have hn := mt SameCycle.symm h
  simp only [cycleLength, Finset.card_filter]
  rw [Fin.sum_univ_succ]
  simp [hn, inserted_succ_sameCycle]

private theorem fixed_other (π : S n) :
    otherCycles (decomposeFin.symm (0, π)) 0 = cycleProfile π := by
  funext t
  rw [otherCycles, Fin.sum_univ_succ]
  simp only [SameCycle.refl, ite_true, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  have hn : ¬(decomposeFin.symm (0, π)).SameCycle 0 j.succ := fun h =>
    j.succ_ne_zero (h.eq_of_left (decomposeFin_symm_apply_zero _ _)).symm
  simp [hn, succ_length hn]

private theorem inserted_other (π : S n) (j : Fin n) :
    otherCycles (decomposeFin.symm (j.succ, π)) 0 = otherCycles π j := by
  funext t
  rw [otherCycles, Fin.sum_univ_succ]
  simp only [SameCycle.refl, ite_true, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : π.SameCycle j i
  · simp [inserted_sameCycle, h]
  · have hn := mt (inserted_sameCycle π j i).mp h
    simp [inserted_sameCycle, h, succ_length hn]

/-- Mean of any statistic of the size histogram of a uniform permutation. -/
def profileMean (n : ℕ) (f : (ℕ → ℕ) → ℝ) :=
  (∑ π : S n, f (cycleProfile π)) / (Nat.factorial n : ℝ)

private theorem mark_zero (i : Fin (n+1)) (G : ℕ → (ℕ → ℕ) → ℝ) :
    (∑ π : S (n+1), G (cycleLength π i) (otherCycles π i)) =
      ∑ π : S (n+1), G (cycleLength π 0) (otherCycles π 0) := by
  let g := swap i 0
  apply Fintype.sum_equiv (MulAut.conj g).toEquiv
  intro π
  have h : g i = 0 := swap_apply_left _ _
  change _ = G (cycleLength (g * π * g⁻¹) 0) (otherCycles (g * π * g⁻¹) 0)
  rw [← h, cycleLength_conjugate, conj_other]

/-- Conditional on the length of the marked cycle, the other cycles have
the size histogram of a uniform permutation of the remaining letters.
The sum form is valid all the way down to the empty remainder. -/
theorem sum_marked_with_remainder (n : ℕ) (i : Fin (n+1)) (G : ℕ → (ℕ → ℕ) → ℝ) :
    (∑ π : S (n+1), G (cycleLength π i) (otherCycles π i)) =
      (Nat.factorial n : ℝ) * ∑ k : Fin (n+1), profileMean (n-k.val) (G (k.val+1)) := by
  induction n generalizing G with
  | zero =>
    rw [mark_zero, ← decomposeFin.symm.sum_comp
      (fun π : S 1 => G (cycleLength π 0) (otherCycles π 0)), Fintype.sum_prod_type,
      Fin.sum_univ_succ]
    simp [fixed_length, fixed_other, profileMean]
  | succ n ih =>
    rw [mark_zero, ← decomposeFin.symm.sum_comp
      (fun π : S (n+2) => G (cycleLength π 0) (otherCycles π 0)), Fintype.sum_prod_type,
      Fin.sum_univ_succ, Fin.sum_univ_succ
        (fun k : Fin (n+2) => profileMean (n+1-k.val) (G (k.val+1)))]
    have hs (j : Fin (n+1)) :
        (∑ π : S (n+1), G (cycleLength (decomposeFin.symm (j.succ, π)) 0)
          (otherCycles (decomposeFin.symm (j.succ, π)) 0)) =
        (Nat.factorial n : ℝ) * ∑ k : Fin (n+1), profileMean (n-k.val) (G (k.val+1+1)) := by
      simp only [inserted_length, inserted_other]
      exact ih j (fun a => G (a+1))
    have hz : (∑ π : S (n+1), G 1 (cycleProfile π)) =
        ((n+1).factorial : ℝ) * profileMean (n+1) (G 1) := by
      unfold profileMean
      exact (mul_div_cancel₀ _ (by exact_mod_cast (Nat.factorial_pos (n+1)).ne' :
        ((n+1).factorial : ℝ) ≠ 0)).symm
    simp only [fixed_length, fixed_other, hz, hs, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Fin.val_zero, Nat.zero_add, Fin.val_succ,
      Nat.sub_zero, Nat.succ_sub_succ_eq_sub, Nat.factorial_succ, Nat.cast_mul]
    ring

/-- The finite recursion obtained by deleting the cycle containing zero. -/
theorem profileMean_succ (n : ℕ) (f : (ℕ → ℕ) → ℝ) :
    profileMean (n+1) f =
      (∑ k : Fin (n+1), profileMean (n-k.val) (fun w => f (oneCycle (k.val+1) + w))) /
        ((n : ℝ)+1) := by
  have h := sum_marked_with_remainder n 0 (fun a w => f (oneCycle a + w))
  simp only [← cycleProfile_split] at h
  unfold profileMean
  rw [h, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hf : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp
  rfl

end
end FerayConjugatePowerWord.Mixture
