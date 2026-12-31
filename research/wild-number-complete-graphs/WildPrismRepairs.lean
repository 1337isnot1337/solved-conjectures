import WildPrismChecks
import WildExchangeSharp

/-!
# A simultaneous repair for every permitted matching

The closed sides at the start have a useful property. A single
exchange preserves at least one of the three sides as a set.
-/

namespace WildExchange.Prisms
open Finset WildFour
variable {C : Type*} [Fintype C] (F : Factorization Vertex C)

def Fits := ∀ c, allowed (F.mate c)

private theorem read {m : Partner} (h : allowed m) :
    (mapTest start m = true ↔ m 33 = 2 ∨ m 33 = 5 ∨ m 33 = 8) ∧
    (mapTest (change start s) m = true ↔ m 33 = 8) ∧
    (mapTest (change start t) m = true ↔ m 33 = 2) ∧
    mapTest finalLayout m = false := by
  have a := checked h
  simp only [correct, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at a
  rw [a.1.1.1, a.1.1.2, a.1.2, a.2]
  simp [Fin.ext_iff, or_assoc]

theorem outcomes (h : Fits F) (c : C) :
    (c ∈ bad F start ↔ F.mate c 33 = 2 ∨ F.mate c 33 = 5 ∨ F.mate c 33 = 8) ∧
    (c ∈ bad F (change start s) ↔ F.mate c 33 = 8) ∧
    (c ∈ bad F (change start t) ↔ F.mate c 33 = 2) ∧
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

def side (P : Layout Vertex) (D : Finset (Option Block)) (m : Partner) :=
  ∀ p : Option Port, p.map Prod.fst ∈ D → (P.symm (m (P p))).map Prod.fst ∈ D

def first : Finset (Option Block) := {none, some 0}
def second : Finset (Option Block) := {none, some 1}
def pair : Finset (Option Block) := {some 0, some 1}

private theorem cuts {m : Partner} (h : allowed m) :
    (m 33 = 2 → side start first m) ∧
    (m 33 = 8 → side start second m) ∧
    (m 33 = 5 → side start pair m) := by
  rcases h with ⟨n,rfl⟩|⟨n,rfl⟩ <;> refine ⟨?_,?_,?_⟩ <;> revert n <;>
    unfold side <;> decide +kernel

private theorem preserve (Q : Layout Vertex) (p : Move) (D : Finset (Option Block))
    (same : some p.1.1 ∈ D ↔ some p.2.1 ∈ D)
    (c : C) (closed : side Q D (F.mate c))
    (ne : D.Nonempty) (small : D ≠ univ) : bad F (change Q p) ≠ ∅ := by
  let a := Equiv.swap (some p.1) (some p.2)
  have eq (q : Option Port) : (a q).map Prod.fst ∈ D ↔ q.map Prod.fst ∈ D := by
    by_cases h : q = some p.1
    · rw [h]
      simpa only [a, Equiv.swap_apply_left, Option.map_some] using same.symm
    by_cases g : q = some p.2
    · rw [g]
      simpa only [a, Equiv.swap_apply_right, Option.map_some] using same
    rw [show a q = q from Equiv.swap_apply_of_ne_of_ne h g]
  apply nonempty_iff_ne_empty.mp
  refine ⟨c,(mem_bad _ _ _).mpr ⟨D,ne,small,?_⟩⟩
  intro q hq
  exact (eq _).mpr (closed _ ((eq q).mpr hq))

/-- A single exchange cannot open the two rooted triples and their union. -/
theorem three_sides (Q : Layout Vertex) (p : Move) {x y z : C}
    (a : side Q first (F.mate x))
    (b : side Q second (F.mate y))
    (d : side Q pair (F.mate z)) : bad F (change Q p) ≠ ∅ := by
  have choice : (some p.1.1 ∈ first ↔ some p.2.1 ∈ first) ∨
      (some p.1.1 ∈ second ↔ some p.2.1 ∈ second) ∨
      (some p.1.1 ∈ pair ↔ some p.2.1 ∈ pair) := by
    simp only [first,second,pair,mem_insert,mem_singleton,Option.some.injEq,
      reduceCtorEq,false_or]
    have u : (0 : Block) ≠ 1 := by decide
    grind
  rcases choice with u|u|u
  · exact preserve F Q p first u _ a ⟨none,by decide⟩ (by decide)
  · exact preserve F Q p second u _ b ⟨none,by decide⟩ (by decide)
  exact preserve F Q p pair u _ d ⟨some 0,by decide⟩ (by decide)

theorem no_shortcut (h : Fits F) (p : Move) : bad F (change start p) ≠ ∅ := by
  have a := (cuts (h (F.colour 33 2))).1
    ((F.edge _ _ _ (by decide : (33 : Vertex) ≠ 2)).mp rfl)
  have b := (cuts (h (F.colour 33 8))).2.1
    ((F.edge _ _ _ (by decide : (33 : Vertex) ≠ 8)).mp rfl)
  have d := (cuts (h (F.colour 33 5))).2.2
    ((F.edge _ _ _ (by decide : (33 : Vertex) ≠ 5)).mp rfl)
  exact three_sides F start p a b d

def names : Option (Fin 33) ≃ Vertex where
  toFun
    | none => 33
    | some x => x.castSucc
  invFun x := if h : x.val < 33 then some ⟨x.val,h⟩ else none
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem sharp (h : Fits F) (nc : Fintype.card C = 33) :
    HasWildNumber F.colour 22 ∧
    HasWildNumber (fun x y => F.colour (names (some x)) (names (some y))) 22 :=
  sharp_both F names (by simp) nc finalLayout (by decide +kernel) (success F h)

end WildExchange.Prisms
