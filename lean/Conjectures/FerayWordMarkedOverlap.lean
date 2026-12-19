import Conjectures.FerayWordMarkedExchange

/-! Count the possible exchanges according to the overlap between the
marked set and its image under a permutation. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


def leavingMarks (A : Finset (Fin n)) (g : S n) := A.filter (fun x => g x ∉ A)

def enteringMarks (A : Finset (Fin n)) (g : S n) := Aᶜ.filter (fun x => g x ∈ A)

theorem entering_card (A : Finset (Fin n)) (g : S n) :
    (enteringMarks A g).card = (leavingMarks A g).card := by
  let p := fun x => g x ∈ A
  have h : (Finset.univ.filter p).card = A.card := by
    apply Finset.card_bij (fun x _ => g x)
    · exact fun _ hx => (Finset.mem_filter.mp hx).2
    · exact fun _ _ _ _ h => g.injective h
    · intro y hy
      exact ⟨g⁻¹ y, by simp [p, hy], by simp⟩
  have h₁ : A.filter p ∪ Aᶜ.filter p = Finset.univ.filter p := by
    rw [← Finset.filter_union, Finset.union_compl]
  have hd : Disjoint (A.filter p) (Aᶜ.filter p) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    exact Finset.mem_compl.mp (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hx).1
  rw [← h₁, Finset.card_union_of_disjoint hd] at h
  exact Nat.add_left_cancel (h.trans (Finset.card_filter_add_card_filter_not p).symm)

theorem leaving_bound (A : Finset (Fin n)) (g : S n) :
    (leavingMarks A g).card ≤ n - A.card := by
  rw [← entering_card, enteringMarks]
  simpa [Finset.card_compl] using Finset.card_filter_le Aᶜ (fun x => g x ∈ A)

theorem leaving_inverse (A : Finset (Fin n)) (g : S n) :
    (leavingMarks A g⁻¹).card = (leavingMarks A g).card := by
  rw [← entering_card A g]
  apply Finset.card_bij (fun x _ => g⁻¹ x)
  · intro x hx
    simp only [leavingMarks, Finset.mem_filter] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hx.2, by simpa using hx.1⟩
  · exact fun _ _ _ _ h => g⁻¹.injective h
  · intro y hy
    simp only [enteringMarks, Finset.mem_filter, Finset.mem_compl] at hy
    exact ⟨g y, by simp [leavingMarks, Finset.mem_filter, hy.1, hy.2], by simp⟩

theorem exchange_leaving {A : Finset (Fin n)} {g : S n} {x u : Fin n}
    (hu : u ∈ enteringMarks A g) :
    leavingMarks A (g * swap x u) = (leavingMarks A g).erase x := by
  simp only [enteringMarks, Finset.mem_filter, Finset.mem_compl] at hu
  apply Finset.ext
  intro y
  simp only [leavingMarks, Finset.mem_filter, Finset.mem_erase]
  by_cases hy : y ∈ A
  · by_cases he : y = x
    · subst y
      simp [Perm.mul_apply, hu.2]
    · have hne : y ≠ u := by intro h; exact hu.1 (h ▸ hy)
      simp [Perm.mul_apply, he, swap_apply_of_ne_of_ne he hne]
  · simp [hy]


theorem entering_subset (A : Finset (Fin n)) (g : S n) (x : Fin n) :
    enteringMarks A g ⊆ (A.erase x)ᶜ := by
  intro u hu
  exact Finset.mem_compl.mpr fun h => Finset.mem_compl.mp
    (Finset.mem_filter.mp hu).1 (Finset.mem_of_mem_erase h)

theorem exchange_choices {A : Finset (Fin n)} {g : S n} {x : Fin n}
    (hx : x ∈ leavingMarks A g) {u : Fin n}
    (hu : u ∈ (A.erase x)ᶜ \ enteringMarks A g) : g u ∉ A := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hu
  intro h
  by_cases he : u = x
  · subst u
    exact (Finset.mem_filter.mp hx).2 h
  · exact h₂ (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr fun ht =>
      (Finset.mem_compl.mp h₁) (Finset.mem_erase.mpr ⟨he,ht⟩), h⟩)

theorem exchange_count {A : Finset (Fin n)} {g : S n} {x : Fin n}
    (hx : x ∈ leavingMarks A g) :
    ((A.erase x)ᶜ \ enteringMarks A g).card =
      n - A.card + 1 - (leavingMarks A g).card := by
  have hm := (Finset.mem_filter.mp hx).1
  have hpos := Finset.card_pos.mpr ⟨x,hm⟩
  have hle : A.card ≤ n := by simpa using Finset.card_le_univ A
  rw [Finset.card_sdiff_of_subset (entering_subset A g x), entering_card,
    Finset.card_compl, Fintype.card_fin, Finset.card_erase_of_mem hm]
  omega


end
end FerayConjugatePowerWord.Mixture
