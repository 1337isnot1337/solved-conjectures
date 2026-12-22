import Conjectures.PathPairBatches

namespace PathPair
open Finset Function
open scoped Classical
noncomputable section

variable {I X Y Z : Type} [Fintype I] {b d n : ℕ} {f : I → X} {g : I → Y}

private theorem propagate (w : ℕ → I → X) (a : I → Fin b)
    (hin : Cap (fun i => (w 0 i,a i)) b) (load : ∀ j ≤ d, Cap (w j) (b*b)) :
    ∃ c : ℕ → I → Fin b, c 0 = a ∧ (∀ j < d, Separate (w j) (c j) (c (j+1))) ∧
      Cap (fun i => (w d i,c d i)) b := by
  induction d with
  | zero => exact ⟨fun _ => a,rfl,by simp,hin⟩
  | succ d ih =>
    obtain ⟨c,r,s,h⟩ := ih fun j hj => load j (by omega)
    obtain ⟨l,u,v⟩ := advance h (load (d+1) le_rfl)
    let c' (j : ℕ) := if j = d+1 then l else c j
    have last : c' (d+1) = l := ite_eq_left rfl
    have before (j : ℕ) (hj : j ≤ d) : c' j = c j := ite_eq_right (by omega)
    refine ⟨c',(before _ (by omega)).trans r,?_,by rw [last]; exact v⟩
    intro j hj
    rw [before _ (by omega)]
    by_cases e : j = d
    · subst j
      rw [last]
      exact u
    rw [before _ (by omega)]
    exact s j (by omega)

theorem relay (_hb : 0 < b) (w : ℕ → I → X) (a z : I → Fin b)
    (hin : Cap (fun i => (w 0 i,a i)) b) (hout : Cap (fun i => (w d i,z i)) b)
    (load : ∀ j ≤ d, Cap (w j) (b*b)) :
    ∃ c : ℕ → I → Fin b, c 0 = a ∧ c (d+2) = z ∧
      ∀ j ≤ d+1, Injective (fun i => (w (min j d) i,c j i,c (j+1) i)) := by
  obtain ⟨c,r,s,h⟩ := propagate w a hin load
  obtain ⟨l,u,v⟩ := finish h hout
  let c' (j : ℕ) := if j ≤ d then c j else if j = d+1 then l else z
  have end1 : c' (d+1) = l := by simp [c']
  have end2 : c' (d+2) = z := by simp [c']
  have before (j : ℕ) (hj : j ≤ d) : c' j = c j := ite_eq_left hj
  refine ⟨c',(before _ (by omega)).trans r,end2,?_⟩
  intro j hj
  by_cases e : j = d+1
  · subst j
    rw [end1,end2,min_eq_right (by omega)]
    exact v
  rw [before _ (by omega),min_eq_left (by omega)]
  by_cases e' : j = d
  · subst j
    rw [end1]
    exact u
  rw [before _ (by omega)]
  exact s j (by omega)
end
end PathPair
