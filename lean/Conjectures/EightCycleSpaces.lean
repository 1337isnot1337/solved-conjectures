import Conjectures.EightCycleAnnihilate
import Mathlib.Algebra.Module.Torsion.Field

namespace EightCycle.Shifts
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}

/-- Outside a small exceptional set of colors, a fixed nonzero vector
belongs neither to one space nor to the sum of two spaces. -/
structure System (C F M : Type*) [Field F] [AddCommGroup M] [Module F M] [Fintype M]
    (D R : ℕ) where
  code : C → F
  injective : Injective code
  U : C → Submodule F M
  size : ∀ i, #(event fun x => x ∈ U i) = D
  different : ∀ i j, i ≠ j → ¬U i ≤ U j
  escape : ∀ a : M, a ≠ 0 → ∃ H : Finset C, H.card ≤ R ∧
    (∀ i ∉ H, a ∉ U i) ∧
    ∀ i ∉ H, ∀ j ∉ H, i ≠ j → ∀ x ∈ U i, ∀ y ∈ U j, a ≠ x+y

variable [Fintype K] [Fintype C] [DecidableEq K] [DecidableEq C] [Field F] [Fintype F]

omit [DecidableEq K] [Fintype F] in
theorem escape_matrix {v : C → K → F} {A : Mat K F}
    (h : ¬failure m (misses A) v) (hc : 2*m+1 < Fintype.card C) :
    ∃ H : Finset C, H.card ≤ 2*m ∧
    (∀ i ∉ H, A ∉ space (v i)) ∧
    ∀ i ∉ H, ∀ j ∉ H, i ≠ j → ∀ x ∈ space (v i), ∀ y ∈ space (v j), A ≠ x+y := by
  obtain ⟨H,hH,he⟩ := small_cover h
  refine ⟨H,hH,?_,?_⟩
  · intro i hi ha
    have ht : (insert i H).card < (univ : Finset C).card := by
      rw [card_univ,card_insert_of_notMem hi]
      omega
    obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card ht
    simp only [mem_insert,not_or] at hj
    exact he _ hi _ hj.2 (Ne.symm hj.1) (zero_left ha _)
  · intro i hi j hj hij x hx y hy ha
    apply he _ hi _ hj hij
    change pairing A (v i) (v j) = 0
    rw [ha,pair_add,zero_left hx,zero_right hy,add_zero]

omit [Field F] in
theorem population :
    Fintype.card (Mat K F) = Fintype.card F ^ ((Fintype.card K + 1)^2) := by
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_option,sq]

theorem spaces (code : C → F) (hc : Injective code)
    (h₀ : 2*m+1 < Fintype.card C)
    (h₁ : 2 * (Fintype.card C)^2 ≤ Fintype.card F ^ Fintype.card K)
    (h₂ : 2 * Fintype.card F ^ ((Fintype.card K + 1)^2) * ((Fintype.card C)^2)^m *
      2^m < Fintype.card F ^ m) :
    Nonempty (System C F (Mat K F) (Fintype.card F ^ (Fintype.card K)^2) (2*m)) := by
  rw [← Fintype.card_fun] at h₁
  rw [← population] at h₂
  obtain ⟨v,hv,he⟩ := assign misses pair_bound h₁ h₂
  refine ⟨⟨code,hc,fun i => space (v i),?_,fun _ _ h => different (hv.ne h),
    fun A hA => escape_matrix (he A hA) h₀⟩⟩
  intro i
  change #(event fun x => x ∈ space (v i)) = _
  have ht := counts (v i)
  rw [Fintype.card_subtype] at ht
  exact ht

end
end EightCycle.Shifts
