import Conjectures.FerayWordOverlapBound

/-! Pass from the marked coefficient to two finite bounds on each
actual irreducible in the Féray sums. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


/-- Conditions on the coefficient preserved by linear combinations
at a fixed marked set. -/
structure MarkedRelations (A : Finset (Fin n)) (φ : S n → ℂ) : Prop where
  free_sum : ∀ x ∈ A, ∀ g : S n, (∑ u ∈ (A.erase x)ᶜ, φ (g * swap x u)) = 0
  outside : ∀ (g : S n) (x u : Fin n), g x ∉ A → g u ∉ A → φ (g * swap x u) = φ g
  agree : ∀ g h : S n, (∀ x ∈ A, g x = h x) → φ g = φ h

theorem marked_test (i : IrredChar (S n)) (b : Bool) (A : Finset (Fin n))
    (hA : A.card = supportSize i) (hv : hasMarkedVector (twistRep b i.rep) A) :
    ∃ φ : S n → ℂ, MarkedRelations A φ ∧ (∀ g, ‖φ g‖ ≤ 1) ∧
      (∑ g, φ g * φ g⁻¹) = (Fintype.card (S n) : ℂ) / Module.finrank ℂ i.rep ∧
      (∀ g, (∑ t : S n, φ (t*g*t⁻¹)) =
        (Fintype.card (S n) : ℂ) * ((signFactor b g : ℂ) * i.val g) / Module.finrank ℂ i.rep) := by
  obtain ⟨v,f,h₁,hb,hs,hf⟩ := marked_normalization hv
  let V := twistRep b i.rep
  let φ := fun g => f (V.ρ g v)
  refine ⟨φ, ?_, hb, marked_coefficient_pairing i.rep b v f h₁, ?_⟩
  · constructor
    · intro x hx
      have he : ¬ hasMarkedVector V (A.erase x) := by
        intro h
        have ht := supportSize_min i b _ h
        rw [Finset.card_erase_of_mem hx] at ht
        have hp := Finset.card_pos.mpr ⟨x,hx⟩
        omega
      exact marked_coefficient_exchange V v f hs he
    · exact fun _ _ _ h₀ h₂ => exchange_unchanged V v f hf h₀ h₂
    · intro g h hgh
      have he : h⁻¹ * g ∈ markStab A := by
        rw [mem_markStab]
        intro x hx
        rw [Perm.mul_apply, hgh x hx]
        exact Perm.inv_eq_iff_eq.mpr rfl
      have hk := congrArg (V.ρ h) (hs _ he)
      change V.ρ h (V.ρ (h⁻¹*g) v) = V.ρ h v at hk
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at hk
      exact congrArg f hk
  · intro g
    have h := marked_coefficient_trace i.rep b v f h₁ g
    rw [twist_char, i.character] at h
    exact h

/-- A least support gives a bounded test with both trace identities.
These identities hold for the same function, with either orientation. -/
theorem support_coefficient (i : IrredChar (S n)) :
    ∃ (b : Bool) (A : Finset (Fin n)) (φ : S n → ℂ), A.card = supportSize i ∧
      (∀ g, ((n - A.card).choose (leavingMarks A g).card : ℝ) * ‖φ g‖ ≤ 1) ∧
      (∑ g, φ g * φ g⁻¹) = (Fintype.card (S n) : ℂ) / Module.finrank ℂ i.rep ∧
      (∀ g, (∑ t : S n, φ (t*g*t⁻¹)) =
        (Fintype.card (S n) : ℂ) * ((signFactor b g : ℂ) * i.val g) / Module.finrank ℂ i.rep) := by
  obtain ⟨b, A, hA, hv⟩ := supportSize_spec i
  obtain ⟨φ,hr,hb,hp,ht⟩ := marked_test i b A hA hv
  exact ⟨b,A,φ,hA,marked_overlap_bound hb hr.free_sum hr.outside,hp,ht⟩

def overlapWeight (A : Finset (Fin n)) (g : S n) : ℝ :=
  ((n - A.card).choose (leavingMarks A g).card : ℝ)⁻¹

theorem support_bounds (i : IrredChar (S n)) :
    ∃ A : Finset (Fin n), A.card = supportSize i ∧
      (Fintype.card (S n) : ℝ) / Module.finrank ℂ i.rep ≤ ∑ g, (overlapWeight A g)^2 ∧
      ∀ g : S n, (Fintype.card (S n) : ℝ) * ‖i.val g‖ / Module.finrank ℂ i.rep ≤
        ∑ t : S n, overlapWeight A (t*g*t⁻¹) := by
  obtain ⟨b,A,φ,hA,hb,hp,ht⟩ := support_coefficient i
  have he (g : S n) : ‖φ g‖ ≤ overlapWeight A g := by
    have hc := Nat.choose_pos (leaving_bound A g)
    rw [overlapWeight, ← one_div, le_div_iff₀ (by positivity), mul_comm]
    exact hb g
  refine ⟨A, hA, ?_, ?_⟩
  · have h := congrArg norm hp
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast] at h
    rw [← h]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro g _
    rw [norm_mul, sq]
    have hinv := he g⁻¹
    simp only [overlapWeight, leaving_inverse] at hinv ⊢
    exact mul_le_mul (he g) hinv (norm_nonneg _) (by positivity)
  · intro g
    have hn : ‖(signFactor b g : ℂ)‖ = 1 := by
      cases b <;> simp [signFactor, abs_signReal]
    have h := congrArg norm (ht g)
    rw [norm_div, norm_mul, norm_mul, hn, one_mul, Complex.norm_natCast,
      Complex.norm_natCast] at h
    rw [← h]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => he _)


end
end FerayConjugatePowerWord.Mixture
