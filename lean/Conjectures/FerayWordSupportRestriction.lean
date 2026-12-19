import Conjectures.FerayWordSwapSplitting

/-! Compress each marked test to maps on the marked letters. The
zero-sum exchange relation recovers its values on all permutations. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


variable {A : Finset (Fin n)} {φ : S n → ℂ}

theorem marked_relations_sum {ι : Type} [Fintype ι] (f : ι → S n → ℂ)
    (h : ∀ i, MarkedRelations A (f i)) (c : ι → ℂ) :
    MarkedRelations A (fun g => ∑ i, c i * f i g) := by
  constructor
  · intro x hx g
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, (h i).free_sum x hx, mul_zero]
  · intro g x u hx hu
    exact Finset.sum_congr rfl fun i _ => by rw [(h i).outside g x u hx hu]
  · intro g t ht
    exact Finset.sum_congr rfl fun i _ => by rw [(h i).agree g t ht]

private theorem test_zero (h : MarkedRelations A φ)
    (h₀ : ∀ g : S n, (leavingMarks A g).card = 0 → φ g = 0) :
    ∀ g, φ g = 0 := by
  suffices ∀ m, ∀ g, (leavingMarks A g).card = m → φ g = 0 from fun g => this _ g rfl
  intro m
  induction m with
  | zero => exact h₀
  | succ m ih =>
    intro g hg
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (leavingMarks A g).card by omega)
    have he := marked_overlap_recurrence h.free_sum h.outside hx
    have hs : (∑ u ∈ enteringMarks A g, ‖φ (g * swap x u)‖) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      rw [ih _ (by rw [exchange_leaving hu, Finset.card_erase_of_mem hx, hg,
        Nat.add_sub_cancel]), norm_zero]
    have hp : (0 : ℝ) < (↑(n - A.card + 1 - (leavingMarks A g).card : ℕ) : ℝ) := by
      have := leaving_bound A g
      exact_mod_cast (show 0 < n - A.card + 1 - (leavingMarks A g).card by omega)
    rw [hs] at he
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right he hp) (norm_nonneg _))

def markRestriction (A : Finset (Fin n)) (φ : S n → ℂ) (p : A → A) : ℂ :=
  if h : ∃ g : S n, ∀ x : A, g x.val = (p x).val then φ h.choose else 0

theorem markRestriction_injective (h : MarkedRelations A φ)
    (h₀ : ∀ p, markRestriction A φ p = 0) : ∀ g, φ g = 0 := by
  apply test_zero h
  intro g hg
  have ht (x : A) : g x.val ∈ A := by
    by_contra hx
    exact (Finset.card_pos.mpr (show (leavingMarks A g).Nonempty from
      ⟨x.val, Finset.mem_filter.mpr ⟨x.property,hx⟩⟩)).ne' hg
  let p : A → A := fun x => ⟨g x.val, ht x⟩
  have he : ∃ t : S n, ∀ x : A, t x.val = (p x).val := ⟨g,fun _ => rfl⟩
  have hz := h₀ p
  rw [markRestriction, dite_eq_left he] at hz
  exact (h.agree g he.choose (fun x hx => (he.choose_spec ⟨x,hx⟩).symm)).trans hz


theorem restriction_sum_zero {ι : Type} [Fintype ι] (f : ι → S n → ℂ)
    (h : ∀ i, MarkedRelations A (f i)) (c : ι → ℂ)
    (hz : ∑ i, c i • markRestriction A (f i) = 0) :
    ∀ g : S n, ∑ i, c i * f i g = 0 := by
  apply markRestriction_injective (marked_relations_sum f h c)
  intro p
  have he := congrFun hz p
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, markRestriction] at he
  unfold markRestriction
  split
  next hh =>
    simp only [dite_eq_left hh] at he
    exact he
  · rfl

theorem move_marked_vector (V : FDRep ℂ (S n)) {B : Finset (Fin n)}
    (h : hasMarkedVector V B) (he : B.card = A.card) : hasMarkedVector V A := by
  obtain ⟨v,hv,hfix⟩ := h
  obtain ⟨t,ht⟩ := marks_transitive B A he
  refine ⟨V.ρ t v, ?_, ?_⟩
  · intro hz
    have h₀ := congrArg (V.ρ t⁻¹) hz
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
      map_zero] at h₀
    exact hv h₀
  · intro g hg
    have hmem : t⁻¹ * (g*t) ∈ markStab B := by
      rw [mem_markStab]
      intro z hz
      have hw := (mem_markStab _ _).mp hg (t z)
        (by rw [← ht]; exact Finset.mem_image_of_mem _ hz)
      rw [Perm.mul_apply, Perm.mul_apply, hw]
      exact Perm.inv_eq_iff_eq.mpr rfl
    have h₁ := congrArg (V.ρ t) (hfix _ hmem)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left, map_mul,
      Module.End.mul_apply] at h₁
    exact h₁


end
end FerayConjugatePowerWord.Mixture
