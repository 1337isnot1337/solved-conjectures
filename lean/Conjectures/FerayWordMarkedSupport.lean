import Conjectures.FerayWordMiddleDegrees

/-! A stabilizer description of the intermediate dimensions in the
Féray word estimate. Marking a letter means fixing it pointwise. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


def markStab (A : Finset (Fin n)) : Subgroup (S n) :=
  fixingSubgroup (S n) (A : Set (Fin n))

theorem mem_markStab (A : Finset (Fin n)) (g : S n) :
    g ∈ markStab A ↔ ∀ x ∈ A, g x = x := mem_fixingSubgroup_iff _

theorem markStab_pair (x y : Fin n) : markStab {x,y} = pairStab false x y := by
  ext g
  simp [mem_markStab, mem_pairStab]

def hasMarkedVector (V : FDRep ℂ (S n)) (A : Finset (Fin n)) : Prop :=
  ∃ v : V, v ≠ 0 ∧ ∀ g ∈ markStab A, V.ρ g v = v

theorem hasMarkedVector_mono {V : FDRep ℂ (S n)} {A B : Finset (Fin n)}
    (h : hasMarkedVector V A) (hs : A ⊆ B) : hasMarkedVector V B := by
  obtain ⟨v, hv, hfix⟩ := h
  exact ⟨v, hv, fun g hg => hfix g ((mem_markStab _ _).mpr fun x hx =>
    (mem_markStab _ _).mp hg x (hs hx))⟩

theorem hasMarkedVector_pair (V : FDRep ℂ (S n)) (x y : Fin n) :
    hasMarkedVector V {x,y} ↔
      Representation.invariants (pairRestriction V false x y).ρ ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨v, hv, hfix⟩
    refine ⟨v, ?_, hv⟩
    refine (Representation.mem_invariants (pairRestriction V false x y).ρ v).mpr ?_
    intro g
    exact hfix g.val (by rw [markStab_pair]; exact g.property)
  · rintro ⟨v, hv, hn⟩
    refine ⟨v, hn, ?_⟩
    intro g hg
    rw [markStab_pair] at hg
    exact (Representation.mem_invariants _ _).mp hv ⟨g,hg⟩

theorem middle_no_small_support {i : IrredChar (S n)} (hi : i ∈ middleModes n) (hn : 2 ≤ n)
    (b : Bool) (A : Finset (Fin n)) (h : hasMarkedVector (twistRep b i.rep) A) :
    3 ≤ A.card := by
  by_contra! hlt
  obtain ⟨B, hAB, _, hB⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ A)
    (show A.card ≤ 2 by omega) (show 2 ≤ Finset.univ.card by simpa using hn)
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hB
  have hne := (hasMarkedVector_pair _ x y).mp (hasMarkedVector_mono h hAB)
  exact hne ((Finset.mem_filter.mp hi).2.1 x y hxy b)


private theorem support_exists (i : IrredChar (S n)) :
    ∃ r, ∃ (b : Bool) (A : Finset (Fin n)), A.card = r ∧
      hasMarkedVector (twistRep b i.rep) A := by
  let _ : Nontrivial i.rep := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (S n))
    (Representation.asModule i.rep.ρ)
  obtain ⟨v,hv⟩ := exists_ne (0 : i.rep)
  refine ⟨n, false, Finset.univ, by simp, v, hv, ?_⟩
  intro g hg
  have he : g = 1 := by
    apply Equiv.ext
    intro x
    exact (mem_markStab _ _).mp hg x (Finset.mem_univ _)
  rw [he, map_one]
  rfl

/-- Choose the least number of marked letters supporting an invariant
vector, minimizing over both orientations. -/
def supportSize (i : IrredChar (S n)) : ℕ :=
  Nat.find (support_exists i)

theorem supportSize_spec (i : IrredChar (S n)) :
    ∃ (b : Bool) (A : Finset (Fin n)), A.card = supportSize i ∧
      hasMarkedVector (twistRep b i.rep) A := by
  unfold supportSize
  exact Nat.find_spec (support_exists i)

theorem supportSize_min (i : IrredChar (S n)) (b : Bool) (A : Finset (Fin n))
    (h : hasMarkedVector (twistRep b i.rep) A) : supportSize i ≤ A.card := by
  unfold supportSize
  exact Nat.find_min' (support_exists i) ⟨b, A, rfl, h⟩

theorem supportSize_le (i : IrredChar (S n)) : supportSize i ≤ n := by
  obtain ⟨_, A, ha, _⟩ := supportSize_spec i
  rw [← ha]
  simpa using Finset.card_le_univ A

theorem middle_supportSize_ge (hn : 2 ≤ n) {i : IrredChar (S n)} (hi : i ∈ middleModes n) :
    3 ≤ supportSize i := by
  obtain ⟨b, A, ha, h⟩ := supportSize_spec i
  rw [← ha]
  exact middle_no_small_support hi hn b A h


end
end FerayConjugatePowerWord.Mixture
