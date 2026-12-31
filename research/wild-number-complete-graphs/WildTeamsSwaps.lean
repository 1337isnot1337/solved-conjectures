import WildExchangeForce

/-!
# Same-team moves

Number the ordinary rows first, in groups of three of type AAB, BBC
and CCA. Put their repeated team in the first two slots. Rows 9 and
10 are the transversal seeds. The calculations concern positions only.
-/

namespace WildExchange.Teams
open Finset Cyclic

def team (p : Port) := (p.1.val / 3 + if p.2.val = 2 then 1 else 0) % 3

def legal (s : Move) :=
  s.1.1 < s.2.1 ∧ s.2.1.val < 9 ∧ team s.1 = team s.2

instance (s) : Decidable (legal s) := by unfold legal; infer_instance

def swaps := univ.filter legal

def nine : Finset Block := {0,1,2,3,4,5,6,7,8}

def avoids (s : Move) (b : Block) : Prop := ordinary b s ∧ b.val/3 ≠ team s.1

instance (s b) : Decidable (avoids s b) := by unfold avoids ordinary; infer_instance

theorem numbers : swaps.card = 99 ∧ nine.card = 9 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem compatible : ∀ s, legal s → 4 ≤ (nine.filter (avoids s)).card := by decide +kernel

/-- The mate belongs to the repeated team or to the first seed. -/
def placed (b : Block) (y : Port) := y.1.val = 9 ∨ team y = b.val/3

theorem untouched {s : Move} {b : Block} {y : Port}
    (h : legal s) (ok : avoids s b) (mate : placed b y) : y ≠ s.1 ∧ y ≠ s.2 := by
  have q : s.1.1.val < 9 := Nat.lt_trans h.1 h.2.1
  constructor
  · rintro rfl
    exact mate.elim (fun r => by omega) (fun r => ok.2 r.symm)
  rintro rfl
  exact mate.elim (fun r => by have := h.2.1; omega) (fun r => ok.2 (r.symm.trans h.2.2.symm))

/-- A moved point is the unique one among the three formerly together
that no longer lies with either of the other two. -/
def alone (P : Line) (Q : Line) (p : Port) :=
  name Q (P (some p)) ≠ name Q (P (some (p.1,p.2+1))) ∧
    name Q (P (some p)) ≠ name Q (P (some (p.1,p.2+2)))

private def tag (s : Move) (p : Port) :=
  ((Equiv.swap (some s.1) (some s.2)) (some p)).map Prod.fst

set_option maxHeartbeats 6500000 in
private theorem changed : ∀ s : Move, legal s → ∀ p : Port,
    (tag s p ≠ tag s (p.1,p.2+1) ∧ tag s p ≠ tag s (p.1,p.2+2)) ↔
    p = s.1 ∨ p = s.2 := by decide +kernel

theorem alone_iff (P : Line) {s : Move} (h : legal s) (p : Port) :
    alone P (change P s) p ↔ p = s.1 ∨ p = s.2 := by
  simpa only [alone,name,change,Equiv.symm_trans_apply,Equiv.symm_apply_apply,
    Equiv.symm_swap,tag] using changed s h p

def together (Q : Line) (x y : Point) := name Q x = name Q y

theorem identified (P : Line) {s t : Move} (hs : legal s) (ht : legal t)
    (same : ∀ x y, together (change P s) x y ↔ together (change P t) x y) : s = t := by
  have hit (p : Port) : (p = s.1 ∨ p = s.2) ↔ p = t.1 ∨ p = t.2 := by
    rw [← alone_iff P hs,← alone_iff P ht]
    unfold together at same
    simp only [alone,ne_eq,same]
  have a := (hit s.1).mp (.inl rfl)
  have b := (hit s.2).mp (.inr rfl)
  have c := hs.1
  have d := ht.1
  rcases a with e|e <;> rcases b with f|f
  · rw [e,f] at c
    exact (lt_irrefl _ c).elim
  · exact Prod.ext e f
  · rw [e,f] at c
    exact (not_lt_of_ge d.le c).elim
  · rw [e,f] at c
    exact (lt_irrefl _ c).elim
end WildExchange.Teams
