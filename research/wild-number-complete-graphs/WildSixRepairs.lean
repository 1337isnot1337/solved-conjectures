import WildSixChecks
import WildPrismRepairs

/-!
# A simultaneous repair for every permitted matching

The closed sides at the start have a useful property. A single
exchange preserves at least one of the three sides as a set.
-/

namespace WildExchange.SixCycles
open Finset WildFour
open Prisms (Vertex Partner side first second pair names)
variable {C : Type*} [Fintype C] (F : Factorization Vertex C)

def Fits := ∀ c, allowed (F.mate c)

private theorem read {m : Partner} (h : allowed m) :
    (mapTest start m = true ↔ m 33 = 24 ∨ m 33 = 27 ∨ m 33 = 30) ∧
    (mapTest (change start s) m = true ↔ m 33 = 30) ∧
    (mapTest (change start t) m = true ↔ m 33 = 24) ∧
    mapTest finalLayout m = false := by
  have a := checked h
  simp only [correct, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at a
  rw [a.1.1.1, a.1.1.2, a.1.2, a.2]
  simp [Fin.ext_iff, or_assoc]

theorem outcomes (h : Fits F) (c : C) :
    (c ∈ bad F start ↔ F.mate c 33 = 24 ∨ F.mate c 33 = 27 ∨ F.mate c 33 = 30) ∧
    (c ∈ bad F (change start s) ↔ F.mate c 33 = 30) ∧
    (c ∈ bad F (change start t) ↔ F.mate c 33 = 24) ∧
    c ∉ bad F finalLayout := by
  simp only [mem_bad, ← failedTest_iff]
  obtain ⟨a,b,d,e⟩ := read (h c)
  exact ⟨a,b,d,fun g => Bool.false_ne_true (e.symm.trans g)⟩

theorem orders :
    change (change start s) t = change (change start t) s ∧
    s.1.1 ≠ s.2.1 ∧ t.1.1 ≠ t.2.1 ∧ s.1.1 ≠ t.1.1 ∧
      s.1.1 ≠ t.2.1 ∧ s.2.1 ≠ t.1.1 ∧ s.2.1 ≠ t.2.1 := by
  constructor
  · ext p
    revert p
    decide +kernel
  decide +kernel

theorem success (h : Fits F) : bad F finalLayout = ∅ := by
  exact eq_empty_iff_forall_notMem.mpr fun c => (outcomes F h c).2.2.2

set_option maxHeartbeats 16000000 in
private theorem cuts {m : Partner} (h : allowed m) :
    (m 33 = 24 → side start first m) ∧
    (m 33 = 30 → side start second m) ∧
    (m 33 = 27 → side start pair m) := by
  obtain ⟨n,rfl⟩ := h
  refine ⟨?_,?_,?_⟩ <;> revert n <;>
    unfold side <;> decide +kernel

theorem no_shortcut (h : Fits F) (p : Move) : bad F (change start p) ≠ ∅ := by
  have a := (cuts (h (F.colour 33 24))).1
    ((F.edge _ _ _ (by decide : (33 : Vertex) ≠ 24)).mp rfl)
  have b := (cuts (h (F.colour 33 30))).2.1
    ((F.edge _ _ _ (by decide : (33 : Vertex) ≠ 30)).mp rfl)
  have d := (cuts (h (F.colour 33 27))).2.2
    ((F.edge _ _ _ (by decide : (33 : Vertex) ≠ 27)).mp rfl)
  exact Prisms.three_sides F start p a b d

theorem sharp (h : Fits F) (nc : Fintype.card C = 33) :
    HasWildNumber F.colour 22 ∧
    HasWildNumber (fun x y => F.colour (names (some x)) (names (some y))) 22 :=
  sharp_both F names (by simp) nc finalLayout (by decide +kernel) (success F h)

end WildExchange.SixCycles
