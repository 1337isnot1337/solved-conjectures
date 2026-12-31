import WildColumnLayout

/-!
# A factorization changing all 33 columns

At nonzero centres pair a quadratic residue in one team with
eight times that residue in the next. At centre zero cycle the
three colours. Every change uses step one.
-/

namespace WildExchange.Pairs.Sample
open WildFour Cyclic

private def positive (x : Block) : Bool :=
  [0,1,3,4,5,9].contains x

def direction (p : Port) := if positive p.1 then Kind.forward else Kind.backward
def first (p : Port) : Layer := if positive p.1 then p.2 else p.2-1

def params (p : Port) : Trial :=
  let a := if positive p.1 then p.1 else 7*p.1
  let j := first p
  (0,tab fun k => if k = j then a else if k = j+1 then 8*a else 6*a)

def play (p : Port) := partner (direction p) (first p) (params p)

set_option maxHeartbeats 30000000

private theorem matching : ∀ c x, play c x ≠ x ∧ play c (play c x) = x := by
  decide +kernel

private theorem separate : ∀ x c d, play c x = play d x → c = d := by
  decide +kernel

private theorem allEdges (x y : Point) (h : x ≠ y) : ∃ c, play c x = y := by
  let f : Port → {z : Point // z ≠ x} := fun c => ⟨play c x, (matching c x).1⟩
  have inj : Function.Injective f := fun c d hd => separate x c d (congrArg Subtype.val hd)
  have surj := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by simp [Ne, Fintype.card_subtype_compl,Point,Port,Block]⟩).2
  obtain ⟨c, hc⟩ := surj ⟨y, h.symm⟩
  exact ⟨c, congrArg Subtype.val hc⟩

/-- The palette of the example. -/
noncomputable def palette : Factorization Point Port where
  colour x y := if h : x ≠ y then (allEdges x y h).choose else (0,0)
  symm := by
    intro x y
    by_cases h : x = y
    · subst y
      rfl
    have hr : y ≠ x := Ne.symm h
    rw [dite_eq_left h, dite_eq_left hr]
    exact separate x _ _ ((allEdges x y h).choose_spec.trans
      ((congrArg (play _) (allEdges y x hr).choose_spec.symm).trans
        (matching _ y).2).symm)
  mate := play
  ne c x := (matching c x).1
  edge c x y h := by
    rw [dite_eq_left h]
    exact ⟨fun e => e ▸ (allEdges x y h).choose_spec,
      fun e => separate x _ _ ((allEdges x y h).choose_spec.trans e.symm)⟩

theorem root : ∀ c, play c none = some c := by decide +kernel

/-- Every matching sends a point of the home team to another team. -/
theorem changed : ∀ p : Port, ∃ i : Block, ∃ j : Layer, j ≠ p.2 ∧
    play p (some (p.1+1,p.2)) = some (i,j) := by
  decide +kernel

theorem uses_switches : ∀ p, ∃ j t, palette.mate p = partner .forward j t ∨
    palette.mate p = partner .backward j t := by
  intro p
  refine ⟨first p,params p,?_⟩
  change play p = _ ∨ play p = _
  unfold play direction
  split <;> simp

end WildExchange.Pairs.Sample
