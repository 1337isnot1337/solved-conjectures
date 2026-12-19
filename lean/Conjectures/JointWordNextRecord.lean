import Conjectures.JointWordRoute

/-! With two additional probes for the hits, the old marked sample
determines the new one using just the split choices. Even repeated
probes are permitted. The two hits occupy the first two positions. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {P : Type} {k m : ℕ}

def prependHits (p : P × P) (r : Fin k → P) : Fin (k+2) → P :=
  Fin.cons p.1 (Fin.cons p.2 r)

def hitChild (w : Reading (Fin (k+2)) m) (b : Fin k → Bool) (i : Fin k) :=
  w.1 i.succ.succ 0 ∧ b i = true

def splitRecord (w : Reading (Fin (k+2)) m) (b : Fin k → Bool) (a : ZMod m) :
    Reading (Fin k) m :=
  (fun i j => if hitChild w b i then hitChild w b j
    else ¬ hitChild w b j ∧ w.1 i.succ.succ j.succ.succ,
   fun i => if hitChild w b i then a
    else w.2 i.succ.succ - (if w.1 i.succ.succ 0 then a else 0))

def reroute (w : Reading (Fin (k+2)) m) (i : Fin k) : Fin (k+2) :=
  if w.1 i.succ.succ (Fin.succ (0 : Fin (k+1))) then 0 else i.succ.succ

def mergeRecord (w : Reading (Fin (k+2)) m) : Reading (Fin k) m :=
  (fun i j => w.1 (reroute w i) (reroute w j), fun i =>
    if w.1 (reroute w i) 0 then w.2 0 + w.2 (Fin.succ (0 : Fin (k+1)))
    else w.2 (reroute w i))

def nextRecord (w : Reading (Fin (k+2)) m) (b : Fin k → Bool) (a : ZMod m) :
    Reading (Fin k) m :=
  if w.1 0 (Fin.succ (0 : Fin (k+1))) then splitRecord w b a else mergeRecord w

variable (z : SlotState P (ZMod m)) (p : P × P) (r : Fin k → P)

theorem routed_index (i : Fin k) :
    prependHits p r (reroute (recordDraw z (prependHits p r)) i) = joinedSlot p.1 p.2 (r i) := by
  simp only [reroute,recordDraw,prependHits,Fin.cons_succ,Fin.cons_zero,joinedSlot]
  split <;> simp

theorem merged_record (hp : p.1 ≠ p.2) :
    mergeRecord (recordDraw z (prependHits p r)) =
      recordDraw (pool p.1 p.2 z.1,pool p.1 p.2 z.2) (joinedSlot p.1 p.2 ∘ r) := by
  let w := recordDraw z (prependHits p r)
  refine Prod.ext ?_ ?_
  · funext i j
    change (prependHits p r (reroute w i) = prependHits p r (reroute w j)) =
      (joinedSlot p.1 p.2 (r i) = joinedSlot p.1 p.2 (r j))
    unfold w
    rw [routed_index,routed_index]
  · funext i
    change (if prependHits p r (reroute w i) = p.1 then z.2 p.1 + z.2 p.2
      else z.2 (prependHits p r (reroute w i))) = pool p.1 p.2 z.2 (joinedSlot p.1 p.2 (r i))
    have hn : joinedSlot p.1 p.2 (r i) ≠ p.2 := by
      unfold joinedSlot
      split <;> assumption
    unfold w
    rw [routed_index,pool,ite_eq_right hn]

theorem split_record (e : Option P ≃ P) (a : ZMod m) (u : ℝ) (b : Fin k → Bool) :
    splitRecord (recordDraw z (prependHits p r)) b a =
      recordDraw (branch p.1 (u * z.1 p.1) z.1 ∘ e.symm,branch p.1 a z.2 ∘ e.symm)
        (fun i => e (coinIndex p.1 (r i,b i))) := by
  refine Prod.ext ?_ ?_
  · funext i j
    simp only [splitRecord,hitChild,recordDraw,prependHits,Fin.cons_zero,Fin.cons_succ,
      e.injective.eq_iff,coinIndex]
    by_cases hi : r i = p.1 ∧ b i = true
    · by_cases hj : r j = p.1 ∧ b j = true <;> simp [hi,hj]
    by_cases hj : r j = p.1 ∧ b j = true <;> simp [hi,hj]
  · funext i
    simp only [splitRecord,hitChild,recordDraw,prependHits,Fin.cons_zero,Fin.cons_succ,
      Function.comp_apply,Equiv.symm_apply_apply,coinIndex]
    split <;> simp_all [branch,spike]

theorem next_record (e : Option P ≃ P) (a : ZMod m) (u : ℝ) (b : Fin k → Bool) :
    nextRecord (recordDraw z (prependHits p r)) b a =
      recordDraw (play e p z u a) (fun i => route e p (r i,b i)) := by
  have he : (recordDraw z (prependHits p r)).1 0 (Fin.succ (0 : Fin (k+1))) ↔ p.1 = p.2 := by
    simp [prependHits,recordDraw]
  by_cases hp : p.1 = p.2
  · simp only [nextRecord,he,hp,ite_true,play,route]
    simpa only [hp] using split_record z p r e a u b
  simp only [nextRecord,he,hp,ite_false,play,route]
  exact merged_record z p r hp


end
end FerayNonpower.Joint
