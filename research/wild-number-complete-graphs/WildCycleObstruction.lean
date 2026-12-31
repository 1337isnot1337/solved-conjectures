import WildCycleMoves

/-!
# Seven forced failures at three triples

The first three triples of the initial layout agree with origin
triples. Their root edges witness two, three and two failures.
-/

namespace WildExchange.Cycles
open Finset WildFour Cyclic Double

def seven : Finset Port :=
  {(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,2)}

def two : Finset Port := {(2,0),(2,2)}

def five : Finset Port := {(0,1),(0,2),(1,0),(1,1),(1,2)}

private def readPort (q : Port) := (initial (some q)).getD (0,0)

private theorem at_root : ∀ q : Port, initial (some q) = some (readPort q) := by
  decide +kernel

set_option maxHeartbeats 12000000

private theorem check : ∀ q ∈ seven, ∀ a : Fin (choices (readPort q)),
    variant (readPort q) a.val (initial (some (left q))) =
      initial (some (right q)) := by
  decide +kernel

variable {C : Type*} [Fintype C] (F : Factorization Point C)

def paint (q : Port) := F.colour none (initial (some q))

omit [Fintype C] in
private theorem edge (q : Port) : F.mate (paint F q) none = initial (some q) := by
  have h : none ≠ initial (some q) := by rw [at_root]; exact nofun
  exact (F.edge _ _ _ h).mp rfl

omit [Fintype C] in
private theorem injective : Function.Injective (paint F) := by
  intro x y e
  apply Option.some.inj
  apply initial.injective
  rw [← edge F x,← edge F y,e]

omit [Fintype C] in
theorem locked (h : Fits F) {q : Port} (hq : q ∈ seven) :
    frozen F initial q (paint F q) := by
  have e := edge F q
  obtain ⟨p,a,eq⟩ := h (paint F q)
  constructor
  · exact initial.symm_apply_eq.mpr e
  apply initial.symm_apply_eq.mpr
  rw [eq,at_root] at e
  have ep : p = readPort q := Option.some.inj e
  subst p
  rw [eq]
  exact check q hq a

private theorem count (T : Finset Port) (L : Line)
    (freeze : ∀ q ∈ T, frozen F L q (paint F q)) :
    T.card ≤ (bad F L).card := by
  classical
  rw [← card_image_of_injective T (injective F)]
  apply card_le_card
  intro c hc
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hc
  exact isolates F L q _ (freeze q hq).1 (freeze q hq).2

theorem failures (h : Fits F) :
    7 ≤ (bad F initial).card ∧ 2 ≤ (bad F (change initial s)).card ∧
    5 ≤ (bad F (change initial t)).card := by
  refine ⟨?_,?_,?_⟩
  · rw [show 7 = seven.card by decide +kernel]
    exact count F seven _ (fun _ hq => locked F h hq)
  · rw [show 2 = two.card by decide +kernel]
    have aux : ∀ q ∈ two, q ∈ seven ∧ q.1 ≠ s.1.1 ∧ q.1 ≠ s.2.1 := by decide +kernel
    exact count F two _ (fun q hq => preserves F initial
      (locked F h (aux q hq).1) (aux q hq).2.1 (aux q hq).2.2)
  rw [show 5 = five.card by decide +kernel]
  have aux : ∀ q ∈ five, q ∈ seven ∧ q.1 ≠ t.1.1 ∧ q.1 ≠ t.2.1 := by decide +kernel
  exact count F five _ (fun q hq => preserves F initial
    (locked F h (aux q hq).1) (aux q hq).2.1 (aux q hq).2.2)

theorem no_single (h : Fits F) : ¬ immediate F initial := by
  have g : guarded F initial {0,1} := by
    refine ⟨(0,1),(1,0),paint F (0,1),paint F (1,0),by decide,by decide,by decide,
      (injective F).ne (by decide),locked F h (by decide),locked F h (by decide)⟩
  exact blocked F initial _ g (z := (2,2)) (by decide) (locked F h (by decide))

theorem optimal (h : Fits F) : distance_two F result initial := by
  have ne : bad F initial ≠ ∅ :=
    card_pos.mp (lt_of_lt_of_le (by decide : 0 < 7) (failures F h).1) |>.ne_empty
  exact ⟨by decide +kernel,ne,no_single F h,s,t,apart,wins F h,orders⟩

end WildExchange.Cycles
