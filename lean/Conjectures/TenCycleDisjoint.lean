import Conjectures.TenCycleConnect

/-! A line meets at most r members of a disjoint family. Over all
ordered pairs of distinct lines in a family of size r³, there are
at most r⁸ candidates for connectors. -/

namespace DukeErdosRodlTenCycles.Sample

open Finset
open scoped Classical
noncomputable section

variable {Λ P : Type} [Fintype Λ]

variable {pts : Λ → Finset P} {r : ℕ} {Fam : Finset Λ}

omit [Fintype Λ] in
theorem meets_card (LH : LineHyp pts r)
    (hd : ∀ L ∈ Fam, ∀ L' ∈ Fam, L ≠ L' → ¬ Meets pts L L') (R : Λ) :
    (Fam.filter (Meets pts R)).card ≤ r := by
  let S := Fam.filter (Meets pts R)
  have ex (L : S) : ∃ x, x ∈ pts R ∧ x ∈ pts L := (mem_filter.mp L.property).2
  choose a ha using ex
  let f : S → ↥(pts R) := fun L => ⟨a L,(ha L).1⟩
  have inj : Function.Injective f := by
    intro L Q h
    have eq : a L = a Q := congrArg Subtype.val h
    apply Subtype.ext
    by_contra ne
    apply hd L (mem_filter.mp L.property).1 Q (mem_filter.mp Q.property).1 ne
    exact ⟨a L, (ha L).2, eq.symm ▸ (ha Q).2⟩
  exact (card_le_card_of_injective inj).trans (LH.card R).le

omit [Fintype Λ] in
theorem pairs_card {A : Finset Λ} (ha : A.card ≤ r) : A.offDiag.card ≤ r*(r-1) := by
  rw [offDiag_card, ← Nat.mul_sub_one]
  exact Nat.mul_le_mul ha (Nat.sub_le_sub_right ha _)

theorem candidates_card [DecidableEq Λ] (LH : LineHyp pts r) (sz : Fam.card = r^3)
    (hd : ∀ L ∈ Fam, ∀ L' ∈ Fam, L ≠ L' → ¬ Meets pts L L') :
    (candidates pts Fam).card ≤ r^8 := by
  have small : ∀ t ∈ Fam.offDiag, (connectors pts t.1 t.2).card ≤ r^2 := by
    intro t ht
    obtain ⟨hl,hl',hne⟩ := mem_offDiag.mp ht
    exact connectors_card LH (hd _ hl _ hl' hne)
  refine (card_biUnion_le_card_mul _ _ _ small).trans ?_
  calc
    Fam.offDiag.card * r^2 ≤ (r^3*r^3)*r^2 := by
      rw [offDiag_card, sz]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = r^8 := by ring

end
end DukeErdosRodlTenCycles.Sample
