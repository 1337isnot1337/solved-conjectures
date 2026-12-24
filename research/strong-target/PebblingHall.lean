import PebblingBase
import Mathlib.Combinatorics.Hall.Finite

/-! A finite integer transportation lemma from Mathlib's Hall theorem.
The hypothesis is symmetric in the two sides and uses no flow library. -/

open Finset
open scoped Classical
namespace StrongTarget
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

def part (l : I → ℕ) (A : I → Prop) := ∑ i, if A i then l i else 0

abbrev Copies {I : Type*} (l : I → ℕ) := Σ i, Fin (l i)

theorem copies_card (l : I → ℕ) : Fintype.card (Copies l) = mass l := by
  simp [Copies, Fintype.card_sigma, mass]

theorem projection {l : I → ℕ} (s : Finset (Copies l)) :
    #s ≤ part l (fun x => ∃ a ∈ s, a.1 = x) := by
  let P := fun x => ∃ a ∈ s, a.1 = x
  calc
    #s = ∑ a : Copies l, if a ∈ s then 1 else 0 := by simp
    _ ≤ ∑ a : Copies l, if P a.1 then 1 else 0 := by
      apply sum_le_sum
      intro a _
      by_cases h : a ∈ s
      · simp [h, show P a.1 from ⟨a, h, rfl⟩]
      simp [h]
    _ = part l P := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro i _
      by_cases h : P i <;> simp [h]

/-- Match equal total integer capacities, provided no anticomplete pair
of subsets carries more than one side's total capacity. -/
theorem transport (l : I → ℕ) (r : J → ℕ) (E : I → J → Prop)
    (total : mass l = mass r)
    (cut : ∀ A B, (∀ i j, A i → B j → ¬ E i j) → part l A + part r B ≤ mass l) :
    ∃ T : I → J → ℕ, (∀ i, ∑ j, T i j = l i) ∧ (∀ j, ∑ i, T i j = r j) ∧
      ∀ i j, ¬ E i j → T i j = 0 := by
  let t (a : Copies l) : Finset (Copies r) := univ.filter fun b => E a.1 b.1
  have hall : ∀ s : Finset (Copies l), #s ≤ #(s.biUnion t) := by
    intro s
    have left := projection s
    have right := projection (s.biUnion t)ᶜ
    have b := cut (fun i => ∃ a ∈ s, a.1 = i) (fun j => ∃ b ∈ (s.biUnion t)ᶜ, b.1 = j) (by
      rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ e
      exact mem_compl.mp hb (mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨mem_univ _, e⟩⟩))
    rw [card_compl, copies_card] at right
    omega
  obtain ⟨f, inj, edge⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by rw [copies_card, copies_card, total]⟩)
  let T (i : I) (j : J) := ∑ a : Fin (l i), if (f ⟨i, a⟩).1 = j then 1 else 0
  refine ⟨T, ?_, ?_, ?_⟩
  · intro i
    unfold T
    rw [sum_comm]
    simp
  · intro j
    have c := Equiv.sum_comp e (fun b : Copies r => if b.1 = j then (1 : ℕ) else 0)
    rw [Fintype.sum_sigma, Fintype.sum_sigma (ι := J)] at c
    have h (i : J) :
        (∑ _ : Fin (r i), if i = j then (1 : ℕ) else 0) = if i = j then r i else 0 := by
      by_cases a : i = j <;> simp [a]
    change (∑ i, T i j) = ∑ i, ∑ _ : Fin (r i), if i = j then (1 : ℕ) else 0 at c
    simp_rw [h] at c
    simpa using c
  · intro i j h
    apply sum_eq_zero
    intro a _
    have b : E i (f ⟨i, a⟩).1 := (mem_filter.mp (edge ⟨i, a⟩)).2
    have ne : (f ⟨i, a⟩).1 ≠ j := fun k => h (k ▸ b)
    simp [ne]

end
end StrongTarget
