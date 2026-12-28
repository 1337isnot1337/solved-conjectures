import Conjectures.SubmaximalMinorsGin.Diagonal

/-!
# A diagonal order

The lexicographic order for which the variables decrease along the rows, and the rows from the top
to the bottom, is diagonal. So the assumption of the main theorems is satisfied by some order.
-/

namespace SubmaximalMinorsGin

open MvPolynomial Finset
open scoped MonomialOrder

variable {K : Type*} [Field K]

/-- The exponent vector of a product in the expansion of a minor. -/
noncomputable def permExp {m n t : ℕ} (r : Fin t ↪o Fin m) (c : Fin t ↪o Fin n)
    (π : Equiv.Perm (Fin t)) : Fin m × Fin n →₀ ℕ :=
  ∑ i, Finsupp.single (r i, c (π i)) 1

theorem permExp_apply {m n t : ℕ} (r : Fin t ↪o Fin m) (c : Fin t ↪o Fin n)
    (π : Equiv.Perm (Fin t)) (z : Fin m × Fin n) :
    permExp r c π z = #(univ.filter fun i => (r i, c (π i)) = z) := by
  classical
  rw [permExp, Finsupp.finsetSum_apply, card_filter]
  exact sum_congr rfl fun i _ => Finsupp.single_apply

theorem minor_eq_sum {m n t : ℕ} (r : Fin t ↪o Fin m) (c : Fin t ↪o Fin n) :
    minor K r c = ∑ π : Equiv.Perm (Fin t), monomial (permExp r c π) ((π.sign : ℤ) : K) := by
  rw [minor, ← Matrix.det_transpose, Matrix.det_apply']
  refine sum_congr rfl fun π _ => ?_
  have h1 : monomial (permExp r c π) (1 : K) = ∏ i, X (r i, c (π i)) := by
    rw [permExp, monomial_sum_one]
    rfl
  have h2 : monomial (permExp r c π) ((π.sign : ℤ) : K) =
      C ((π.sign : ℤ) : K) * monomial (permExp r c π) 1 := by
    rw [C_mul_monomial, mul_one]
  rw [h2, h1, map_intCast]
  rfl

universe u in
/-- The lexicographic order for a given enumeration of the variables. -/
theorem exists_lex {σ : Type u} [Finite σ] (key : σ → ℕ) (hkey : Function.Injective key) :
    ∃ ord : MonomialOrder.{u, u} σ, ∀ a b : σ →₀ ℕ,
      (∃ z, (∀ z', key z' < key z → a z' = b z') ∧ a z < b z) → a ≺[ord] b := by
  let : LinearOrder σ := LinearOrder.lift' key hkey
  refine ⟨MonomialOrder.lex, fun a b h => ?_⟩
  obtain ⟨z, h1, h2⟩ := h
  exact MonomialOrder.lex_lt_iff.mpr (Finsupp.Lex.lt_iff.mpr ⟨z, fun z' hz' => h1 z' hz', h2⟩)

/-- There is a diagonal order for each size of the matrix. -/
theorem exists_isDiagonal (K : Type*) [Field K] (m n : ℕ) :
    ∃ ord : MonomialOrder.{0, 0} (Fin m × Fin n), IsDiagonal K ord := by
  classical
  obtain ⟨ord, hord⟩ := exists_lex (fun z : Fin m × Fin n => z.1.1 * n + z.2.1) (by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only at h
    have h1 := j.2
    have h2 := j'.2
    have h3 : i.1 = i'.1 := by
      rcases lt_trichotomy i.1 i'.1 with h4 | h4 | h4
      · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h4)
        rw [Nat.succ_mul] at this
        omega
      · exact h4
      · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h4)
        rw [Nat.succ_mul] at this
        omega
    rw [h3] at h
    exact Prod.ext (Fin.ext h3) (Fin.ext (by simpa using h)))
  refine ⟨ord, fun t r c => ?_⟩
  have hmain : mainDiagonal r c = permExp r c 1 := rfl
  have hlt : ∀ π : Equiv.Perm (Fin t), π ≠ 1 → permExp r c π ≺[ord] mainDiagonal r c := by
    intro π hπ
    have hne : (univ.filter fun k => π k ≠ k).Nonempty := by
      by_contra hc
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hc
      exact hπ (Equiv.ext fun k => not_not.mp (hc (mem_univ k)))
    obtain ⟨k, hk, hmin⟩ : ∃ k, π k ≠ k ∧ ∀ j < k, π j = j := by
      refine ⟨min' _ hne, (mem_filter.mp (min'_mem _ hne)).2, fun j hj => ?_⟩
      by_contra hc
      exact absurd (min'_le _ j (mem_filter.mpr ⟨mem_univ j, hc⟩)) (not_le.mpr hj)
    have hgt : k < π k := by
      refine lt_of_le_of_ne (not_lt.mp fun hc => hk ?_) hk.symm
      exact π.injective (hmin _ hc)
    refine hord _ _ ⟨(r k, c k), fun z' hz' => ?_, ?_⟩
    · rw [hmain, permExp_apply, permExp_apply]
      congr 1
      refine filter_congr fun i _ => ?_
      have h1 : ∀ x, (r i, x) = z' → i < k ∨ i = k ∧ x < c k := by
        rintro x rfl
        change (r i).1 * n + x.1 < (r k).1 * n + (c k).1 at hz'
        rcases lt_trichotomy i k with h | h | h
        · exact .inl h
        · subst h
          exact .inr ⟨rfl, Fin.lt_def.mpr (by omega)⟩
        · have h2 : (r k).1 < (r i).1 := r.strictMono h
          have h3 := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h2)
          rw [Nat.succ_mul] at h3
          have := (c k).2
          omega
      constructor
      · intro h
        rcases h1 _ h with h2 | ⟨rfl, h2⟩
        · rwa [hmin i h2] at h
        · exact absurd (c.lt_iff_lt.mp h2) (not_lt.mpr hgt.le)
      · intro h
        rcases h1 _ h with h2 | ⟨rfl, h2⟩
        · rwa [hmin i h2]
        · exact absurd h2 (lt_irrefl _)
    · rw [hmain, permExp_apply, permExp_apply, card_eq_zero.mpr, card_pos]
      · exact ⟨k, mem_filter.mpr ⟨mem_univ k, rfl⟩⟩
      · rw [filter_eq_empty_iff]
        intro i _ hc
        have h1 : i = k := r.injective (congrArg Prod.fst hc)
        have h2 : π i = k := c.injective (congrArg Prod.snd hc)
        exact hk (h1 ▸ h2)
  have hcoeff : (minor K r c).coeff (mainDiagonal r c) = 1 := by
    rw [minor_eq_sum, coeff_sum, sum_eq_single 1]
    · rw [coeff_monomial, ite_eq_left hmain.symm]
      simp
    · intro π _ hπ
      rw [coeff_monomial, ite_eq_right fun h => ?_]
      have := hlt π hπ
      rw [h] at this
      exact lt_irrefl _ this
    · exact fun hc => absurd (mem_univ _) hc
  apply ord.toSyn.injective
  apply le_antisymm
  · rw [MonomialOrder.degree_le_iff]
    intro κ hκ
    rw [minor_eq_sum] at hκ
    obtain ⟨π, -, h⟩ := mem_biUnion.mp (support_sum hκ)
    have h1 := mem_singleton.mp (support_monomial_subset h)
    by_cases hπ : π = 1
    · rw [h1, hπ, hmain]
    · rw [h1]
      exact (hlt π hπ).le
  · exact ord.le_degree (mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero))

end SubmaximalMinorsGin
