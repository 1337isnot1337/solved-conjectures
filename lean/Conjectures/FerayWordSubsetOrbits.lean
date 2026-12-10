import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Logic.Equiv.Fintype

/-! The orbits of the symmetric group on subsets, for the cycle moment in Féray's word. -/

namespace FerayConjugatePowerWord.Cycles

open scoped Pointwise

/-- Two subsets of `Fin n` lie in the same permutation orbit exactly when their sizes agree. -/
theorem subsetOrbit_iff_ncard_eq {n : ℕ} (s t : Set (Fin n)) :
    MulAction.orbitRel (Equiv.Perm (Fin n)) (Set (Fin n)) s t ↔ s.ncard = t.ncard := by
  classical
  constructor
  · rintro ⟨g, rfl⟩
    exact Set.ncard_smul_set g t
  · intro h
    let e : t ≃ s := Fintype.equivOfCardEq
      ((Set.fintypeCard_eq_ncard t).trans (h.symm.trans (Set.fintypeCard_eq_ncard s).symm))
    refine ⟨e.extendSubtype, ?_⟩
    change e.extendSubtype '' t = s
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact e.extendSubtype_mem y hy
    · intro hx
      let y := e.symm ⟨x, hx⟩
      refine ⟨y, y.property, (e.extendSubtype_apply_of_mem y y.property).trans ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)

/-- Subset size identifies the permutation-orbit quotient with all sizes from zero to `n`. -/
noncomputable def subsetOrbitsEquiv (n : ℕ) :
    MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Set (Fin n)) ≃ Fin (n + 1) := by
  let size (s : Set (Fin n)) : Fin (n + 1) :=
    ⟨s.ncard, Nat.lt_succ_of_le (by simpa using s.ncard_le_card)⟩
  let f := Quotient.lift size fun s t h => Fin.ext ((subsetOrbit_iff_ncard_eq s t).mp h)
  apply Equiv.ofBijective f
  constructor
  · intro q r
    refine Quotient.inductionOn₂ q r ?_
    intro s t h
    exact Quotient.sound ((subsetOrbit_iff_ncard_eq s t).mpr (congrArg Fin.val h))
  · intro k
    have hk : k.val ≤ (Set.univ : Set (Fin n)).ncard := by
      simpa using Nat.le_of_lt_succ k.isLt
    obtain ⟨s, _, hs⟩ := Set.exists_subset_card_eq hk
    exact ⟨Quotient.mk _ s, Fin.ext hs⟩

/-- The permutation action on all subsets of `Fin n` has `n + 1` orbits, also for `n = 0`. -/
theorem card_subsetOrbits (n : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Set (Fin n))) = n + 1 := by
  rw [Nat.card_congr (subsetOrbitsEquiv n), Nat.card_fin]

end FerayConjugatePowerWord.Cycles
