import WildSwitchData

/-!
# A failing centre and two orders of the same exchanges

Switch the names 22 and 28 on a common closed set. At the fixed centre
the new colour 28 fails. Taking either of the two indicated exchanges
first repairs it while breaking exactly one different colour. Taking
both exchanges succeeds in either order.
-/

namespace WildExchange.Bundle
open Example WildFour

private def renumber (x : Vertex) : Equiv.Perm (Fin 33) :=
  if x ∈ [3,8,9,15,20,23] then Equiv.swap 22 28 else Equiv.refl _

private theorem along : ∀ x c, renumber x c = renumber (palette.mate c x) c := by
  decide +kernel

noncomputable def changed : Factorization Vertex (Fin 33) where
  colour x y := renumber x (palette.colour x y)
  symm := by
    intro x y
    rw [palette.symm y x]
    by_cases h : x = y
    · rw [h]
    have e := (palette.edge (palette.colour x y) x y h).mp rfl
    have eq := along x (palette.colour x y)
    rwa [e] at eq
  mate c x := palette.mate ((renumber x).symm c) x
  ne c x := palette.ne _ _
  edge := by
    intro c x y h
    rw [← Equiv.eq_symm_apply,palette.edge _ x y h]

theorem changed_uses : twoFrom palette changed := by
  intro c
  refine ⟨c,Equiv.swap 22 28 c,?_⟩
  intro x
  change palette.mate ((renumber x).symm c) x = _ ∨ palette.mate ((renumber x).symm c) x = _
  unfold renumber
  split
  · exact Or.inr rfl
  exact Or.inl rfl

private noncomputable def failed (P : Layout Vertex) :=
  (List.finRange 33).filter (failedTest changed P)

private theorem reads (P : Layout Vertex) : bad changed P = (failed P).toFinset := by
  ext c
  simp [mem_bad, failed, failedTest_iff]

/-- Row 33 counted from zero exchanges 4 with 25 and 20 with 27. -/
theorem square :
    let (s,t) := moves 33
    bad changed centre = {28} ∧
    bad changed (change centre s) = {14} ∧
    bad changed (change centre t) = {1} ∧
    bad changed (change (change centre s) t) = ∅ ∧
    change (change centre s) t = change (change centre t) s := by
  let s := (moves 33).1
  let t := (moves 33).2
  have a : failed centre = [28] := by decide +kernel
  have b : failed (change centre s) = [14] := by unfold s; decide +kernel
  have c : failed (change centre t) = [1] := by unfold t; decide +kernel
  have d : failed (change (change centre s) t) = [] := by unfold s t; decide +kernel
  change bad changed centre = {28} ∧ bad changed (change centre s) = {14} ∧
    bad changed (change centre t) = {1} ∧ bad changed (change (change centre s) t) = ∅ ∧
    change (change centre s) t = change (change centre t) s
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [reads,a]; simp
  · rw [reads,b]; simp
  · rw [reads,c]; simp
  · rw [reads,d]; simp
  ext x
  revert x
  unfold s t
  decide +kernel

end WildExchange.Bundle
