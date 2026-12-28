import Conjectures.GorensteinHilbertMinima.PurePowers
import Conjectures.GorensteinHilbertMinima.Recursion

/-!
# Realizing the values above the prescribed entry

A commutative algebra with a nondegenerate functional gives a functional on the monomials of degree
`e`. Its ranks are the dimensions of the powers of the generating subspace.
-/

namespace GorensteinHilbertMinima

open Module Submodule

universe u

section Monomials

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {n : ℕ} (x : Fin n → A)

/-- The monomial with exponent `α` in the members of `x`. -/
def powers (α : Fin n → ℕ) : A := ∏ i, x i ^ α i

lemma powers_add (α β : Fin n → ℕ) : powers x (α + β) = powers x α * powers x β := by
  simp only [powers, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

lemma powers_single (i : Fin n) : powers x (Pi.single i 1) = x i := by
  rw [powers, Finset.prod_eq_single i]
  · rw [Pi.single_eq_same, pow_one]
  · intro j _ h
    rw [Pi.single_eq_of_ne h, pow_zero]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

lemma mdeg_unit (i : Fin n) : mdeg (Pi.single i 1 : Fin n → ℕ) = 1 := by
  rw [mdeg, Finset.sum_pi_single', ite_eq_left (Finset.mem_univ i)]

lemma mdeg_add (α β : Fin n → ℕ) : mdeg (α + β) = mdeg α + mdeg β := Finset.sum_add_distrib

/-- The powers of the span of `x` are spanned by the monomials. -/
lemma span_range_pow (d : ℕ) :
    span k (Set.range x) ^ d = span k (powers x '' {α | mdeg α = d}) := by
  apply le_antisymm
  · induction d with
    | zero =>
      rw [pow_zero, Submodule.one_eq_span, span_singleton_le_iff_mem]
      exact subset_span ⟨0, Finset.sum_const_zero, by simp [powers]⟩
    | succ d ih =>
      rw [pow_succ']
      refine (mul_le_mul' le_rfl ih).trans ?_
      rw [span_mul_span, span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨α, hα, rfl⟩, rfl⟩
      refine subset_span ⟨Pi.single i 1 + α, ?_, ?_⟩
      · change mdeg _ = _
        rw [mdeg_add, mdeg_unit, show mdeg α = d from hα, add_comm]
      · rw [powers_add, powers_single]
  · rw [span_le]
    rintro _ ⟨α, rfl, rfl⟩
    have h : ∀ s : Finset (Fin n), ∏ i ∈ s, x i ^ α i ∈
        (span k (Set.range x) : Submodule k A) ^ ∑ i ∈ s, α i := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Finset.sum_empty, pow_zero]
        exact Submodule.one_le.1 le_rfl
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
        have h1 : x i ∈ span k (Set.range x) := subset_span ⟨i, rfl⟩
        exact mul_mem_mul (pow_mem_pow _ h1 _) ih
    exact h Finset.univ

end Monomials

variable {k : Type u} [Field k]

/-- The ranks of the functional of a model are the dimensions of the powers. -/
lemma HasModel.isRank {r j s e : ℕ} (h : HasModel k r j s) (he : 2 * j ≤ e) :
    ∃ H, IsRank k e H ∧ H j = s ∧ ∀ d ≤ j, H d = divs d (j - d) s := by
  obtain ⟨A, _, _, _, τ, x, hτ, hx, htop, hdim, hbound⟩ := h
  set U := span k (Set.range x)
  have hU1 : (1 : Submodule k A) ≤ U := by
    rw [Submodule.one_le, ← hx]
    exact subset_span ⟨_, rfl⟩
  have hUtop : ∀ d, j ≤ d → U ^ d = ⊤ := fun d hd ↦ by
    rw [eq_top_iff, ← htop]
    exact pow_le_pow_right' hU1 hd
  let ψ : (Fin (r + 1) → ℕ) → k := fun α ↦ if mdeg α = e then τ (powers x α) else 0
  have hψ : ∀ d ≤ j, hilb ψ d = finrank k ↥(U ^ d) := by
    intro d hd
    let Φ : A →ₗ[k] (Fin (r + 1) → ℕ) → k := LinearMap.pi fun β ↦
      if mdeg β = e - d then τ.comp (LinearMap.mulRight k (powers x β)) else 0
    have hΦ : ∀ b β, Φ b β = if mdeg β = e - d then τ (b * powers x β) else 0 := fun b β ↦ by
      change (if mdeg β = e - d then τ.comp (LinearMap.mulRight k (powers x β)) else 0) b = _
      split_ifs <;> rfl
    have h1 : span k (row ψ '' {α | mdeg α = d}) = (U ^ d).map Φ := by
      rw [span_range_pow, Submodule.map_span, Set.image_image]
      congr 1
      refine Set.image_congr fun α hα ↦ funext fun β ↦ ?_
      rw [hΦ, row, ← powers_add]
      change (if mdeg (α + β) = e then _ else _) = _
      rw [mdeg_add, show mdeg α = d from hα]
      congr 1
      exact propext (by omega)
    have h2 : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro b hb
      refine hτ b fun c ↦ ?_
      have h3 : c ∈ span k (powers x '' {α | mdeg α = e - d}) := by
        rw [← span_range_pow, hUtop _ (by omega)]
        exact mem_top
      induction h3 using span_induction with
      | mem _ h =>
        obtain ⟨β, hβ, rfl⟩ := h
        have := congrFun hb β
        rwa [hΦ, ite_eq_left (show mdeg β = e - d from hβ)] at this
      | zero => rw [mul_zero, map_zero]
      | add c c' _ _ hc hc' => rw [mul_add, map_add, hc, hc', add_zero]
      | smul t c _ hc => rw [mul_smul_comm, map_smul, hc, smul_zero]
    rw [hilb, h1]
    exact (Submodule.equivMapOfInjective Φ h2 (U ^ d)).finrank_eq.symm
  have hj : finrank k ↥(U ^ j) = s := by
    refine le_antisymm ?_ (by rwa [htop, finrank_top])
    have := hbound j le_rfl
    rwa [Nat.sub_self, divs] at this
  refine ⟨hilb ψ, ⟨Fin (r + 1), inferInstance, ψ, fun α hα ↦ ?_, fun _ _ _ ↦ rfl⟩, ?_, fun d hd ↦ ?_⟩
  · by_contra h
    exact hα (ite_eq_right h)
  · rw [hψ j le_rfl, hj]
  · rw [hψ d hd]
    refine le_antisymm (hbound d hd) ?_
    have := divs_le_of_shad (x := fun l ↦ finrank k ↥(U ^ l)) (shad_finrank_pow_le U) d (j - d)
    rwa [Nat.add_sub_cancel' hd, hj] at this

/-- **All values from the prescribed entry to Macaulay's bound occur.** -/
theorem exists_isRank_of_ge {e i j n b : ℕ} (hi : 1 ≤ i) (hij : i < j) (hje : 2 * j ≤ e)
    (hnb : n ≤ b) (hb : b ≤ growthFrom i j n) :
    ∃ h, IsRank k e h ∧ h i = n ∧ h j = b := by
  rcases hnb.eq_or_lt with rfl | hlt
  · exact ⟨_, (IsRank.zero e).add n, Nat.zero_add _, Nat.zero_add _⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
  rw [Nat.add_assoc, le_growthFrom_iff hi] at hb
  have hex : ∃ s, divs i (m + 1) s + (b - n) ≤ s := ⟨b, by omega⟩
  classical
  obtain ⟨s, hs, hmin⟩ : ∃ s, divs i (m + 1) s + (b - n) ≤ s ∧
      ∀ t < s, ¬ divs i (m + 1) t + (b - n) ≤ t :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ ht ↦ Nat.find_min hex ht⟩
  have hsb : s ≤ b := by
    by_contra! h
    exact hmin b h (by omega)
  have hs1 : 1 ≤ s := by omega
  have hmin' := hmin (s - 1) (by omega)
  have hmono := divs_mono i (m + 1) (Nat.sub_le s 1)
  have hle := divs_mono i (m + 1) hsb
  obtain ⟨H, h1, h2, h3⟩ := (hasModel k s (i + m + 1) s hs1
    ((Nat.le_succ s).trans (le_mc (s + 1) (i + m)))).isRank hje
  have h4 := h3 i hij.le
  rw [show i + m + 1 - i = m + 1 by omega] at h4
  refine ⟨_, h1.add (n - divs i (m + 1) s), ?_, ?_⟩
  · rw [h4]
    omega
  · rw [h2]
    omega

end GorensteinHilbertMinima
