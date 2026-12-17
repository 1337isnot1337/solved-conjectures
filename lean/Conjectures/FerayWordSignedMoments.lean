import Conjectures.FerayWordStandardCharacter

/-! Cancellation of sign and of the sign twist of the leading term.
The test of each summand inspects at most three specified letters. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

def signReal (π : S n) : ℝ := ((π.sign : ℤ) : ℝ)

/-- A test inspecting the images of a fixed set of letters has zero signed
sum if two letters are available for a transposition outside that set. -/
theorem sum_signReal_local (s : Finset (Fin n)) (hs : s.card + 2 ≤ n)
    (f : S n → ℝ) (hf : ∀ π σ : S n, (∀ i ∈ s, π i = σ i) → f π = f σ) :
    (∑ π : S n, signReal π * f π) = 0 := by
  have h : 1 < (Finset.univ \ s).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp h
  have he (π : S n) : f (π * swap a b) = f π := by
    apply hf
    intro i hi
    have hia : i ≠ a := fun h => (Finset.mem_sdiff.mp ha).2 (h ▸ hi)
    have hib : i ≠ b := fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ hi)
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hia hib]
  have hz : (∑ π : S n, signReal π * f π) = -(∑ π : S n, signReal π * f π) := by
    rw [← Finset.sum_neg_distrib]
    symm
    apply Fintype.sum_equiv (Equiv.mulRight (swap a b))
    intro π
    change _ = signReal (π * swap a b) * f (π * swap a b)
    simp [he, signReal, sign_swap hab]
  linarith

theorem sum_signReal (hn : 2 ≤ n) : (∑ π : S n, signReal π) = 0 := by
  simpa using sum_signReal_local (n := n) ∅ (by simpa) (fun _ => 1) (by intros; rfl)

private def fixTest (i : Fin n) (π : S n) : ℝ := if π i = i then 1 else 0
private def squareTest (i j : Fin n) (π : S n) : ℝ :=
  if π i = j ∧ π j = i then 1 else 0

private theorem fixed_test_sum (π : S n) :
    fixedExcess π = (∑ i, fixTest i π) - 1 := by
  simp [fixedExcess, cycleProfile, cycleLength_one_iff, fixTest]

private theorem square_test_sum (π : S n) :
    fixedExcess (π ^ 2) = (∑ i, ∑ j, squareTest i j π) - 1 := by
  rw [fixed_test_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem (π i) (Finset.mem_univ _) (by
    intro j _ hj
    simp [squareTest, Ne.symm hj])]
  simp [squareTest, fixTest, sq, Perm.mul_apply]

theorem sum_signReal_fixedExcess (hn : 3 ≤ n) :
    (∑ π : S n, signReal π * fixedExcess π) = 0 := by
  simp only [fixed_test_sum, mul_sub, mul_one, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [sum_signReal (by omega), sub_zero, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  exact sum_signReal_local {i} (by simpa) (fixTest i) (fun π σ h => by
    simp only [fixTest, h i (by simp)])

private theorem signed_pair (hn : 5 ≤ n) (i j : Fin n) :
    (∑ π : S n, signReal π * (squareTest i j π * fixedExcess π)) = 0 := by
  simp only [fixed_test_sum, mul_sub, mul_one, Finset.mul_sum, Finset.sum_sub_distrib]
  have h : (∑ π : S n, signReal π * squareTest i j π) = 0 := by
    apply sum_signReal_local {i,j}
    · have := Finset.card_insert_le i ({j} : Finset (Fin n))
      simp only [Finset.card_singleton] at this
      omega
    · intro π σ e
      simp only [squareTest, e i (by simp), e j (by simp)]
  rw [h, sub_zero, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  apply sum_signReal_local {i,j,k}
  · have ha := Finset.card_insert_le i ({j,k} : Finset (Fin n))
    have hb := Finset.card_insert_le j ({k} : Finset (Fin n))
    simp only [Finset.card_singleton] at hb
    omega
  · intro π σ e
    simp only [squareTest, fixTest, e i (by simp), e j (by simp), e k (by simp)]

theorem sum_signReal_fixedExcess_sq (hn : 5 ≤ n) :
    (∑ π : S n, signReal π * (fixedExcess π * fixedExcess π)) = 0 := by
  have h (π : S n) : fixedExcess π * fixedExcess π =
      ((∑ i, squareTest i i π) - 1) * fixedExcess π := by
    simp [fixed_test_sum, squareTest, fixTest]
  simp_rw [h]
  simp only [sub_mul, one_mul, mul_sub, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_sub_distrib]
  rw [sum_signReal_fixedExcess (by omega), sub_zero, Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => signed_pair hn i i

theorem sum_signReal_power (hn : 5 ≤ n) :
    (∑ π : S n, signReal π * (fixedExcess (π ^ 2) * fixedExcess π)) = 0 := by
  simp only [square_test_sum, sub_mul, one_mul, mul_sub, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_sub_distrib]
  rw [sum_signReal_fixedExcess (by omega), sub_zero, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => signed_pair hn i j

local notation "P" c:arg z:arg => classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c) z

private theorem sign_class {x y : S n} (h : ConjClasses.mk x = ConjClasses.mk y) :
    x.sign = y.sign := by
  obtain ⟨t, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  rw [map_mul, map_mul, map_inv, mul_comm (sign t), mul_inv_cancel_right]

private theorem sign_support (c z : S n) (h : P c z ≠ 0) : signReal z = signReal c := by
  have hne : Nonempty (ClassProducts (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c) z) := by
    by_contra! he
    simp [classProductAtom] at h
  obtain ⟨⟨⟨x,y⟩, hx, hy, hxy⟩⟩ := hne
  change x * y = z at hxy
  unfold signReal
  rw [← hxy, map_mul, sign_class hx, sign_class hy, map_pow, Int.units_sq, one_mul]

/-- The conditional sign is constant across each product class. -/
theorem signed_word_test (f : S n → ℝ) :
    (∑ z : S n, wordMass n z * (signReal z * f z)) =
      (∑ c, signReal c * ∑ z, P c z * f z) / (Fintype.card (S n) : ℝ) := by
  have hm (z : S n) : wordMass n z = (∑ c : S n, P c z) / (Fintype.card (S n) : ℝ) := by
    simpa only [wordMass, WordInputs, Nat.card_eq_fintype_card, Fintype.card_subtype]
      using word_representative_mixture z
  simp only [hm, div_mul_eq_mul_div, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro z _
  by_cases he : P c z = 0
  · rw [he, zero_mul, zero_mul, mul_zero]
  · rw [sign_support c z he, mul_left_comm]

theorem wordMass_signReal (hn : 2 ≤ n) :
    (∑ z : S n, wordMass n z * signReal z) = 0 := by
  simpa only [mul_one, sum_classProductAtom, sum_signReal hn, zero_div] using
    signed_word_test (n := n) (fun _ => 1)

theorem classProduct_fixedExcess (hn : 2 ≤ n) (c : S n) :
    (∑ z : S n, P c z * fixedExcess z) =
      fixedExcess (c ^ 2) * fixedExcess c / ((n : ℝ) - 1) := by
  obtain ⟨i, hi⟩ := repr_fixedExcess hn
  have hc (g : S n) : Representation.character i.rep.ρ g = (fixedExcess g : ℂ) :=
    (congrFun i.character g).trans (hi g).symm
  have hd := hc 1
  rw [Representation.char_one, fixedExcess_one] at hd
  have h := classProductAtom_character i.rep.ρ (c ^ 2) c
  simp_rw [hc, hd] at h
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div] using h

/-- No contribution of the sign twist to the leading character. -/
theorem wordMass_signed_fixedExcess (hn : 5 ≤ n) :
    (∑ z : S n, wordMass n z * (signReal z * fixedExcess z)) = 0 := by
  rw [signed_word_test]
  simp_rw [classProduct_fixedExcess (by omega : 2 ≤ n), ← mul_div_assoc]
  rw [← Finset.sum_div, sum_signReal_power hn, zero_div, zero_div]

end
end FerayConjugatePowerWord.Mixture
