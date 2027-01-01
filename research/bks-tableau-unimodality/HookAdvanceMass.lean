import HookAdvanceSwap

/-!
# Area constraints on gains

After the interior swaps, Q is the set of pivot positions.
The minimal possible sum for its cardinality gives bounds for
either single move, a pair, or two disjoint pairs.
-/

namespace HookAudit.Gaps
open Finset Moves

variable {Q : Finset ℕ} {N n t x v : ℕ}

structure Area (Q : Finset ℕ) (N n t : ℕ) : Prop where
  pos : 0 ∉ Q
  total : mass Q + t + N = n + mass (range (Q.card+1))

private theorem least (A : Finset ℕ) (pos : 0 ∉ A) :
    mass (range (A.card+1)) ≤ mass A := by
  have board : Board (insert 0 A) ∅ (fun _ => ∅) := by constructor <;> simp
  have m : Matching (insert 0 A) ∅ (fun _ => ∅) id := ⟨fun _ _ _ _ e => e,by simp⟩
  have h := budget board m
  simpa [mass,score,card_insert_of_notMem pos,sum_insert pos] using h

theorem Area.base (a : Area Q N n t) : t+N ≤ n := by
  have := a.total
  have := least Q a.pos
  omega

theorem Area.row (a : Area Q N n t) (px : 0 < x) (hx : x ∉ Q) :
    t + N + (Q.card+1) ≤ n + x := by
  have h := least (insert x Q) (by simp [Ne.symm px.ne',a.pos])
  rw [card_insert_of_notMem hx,mass,sum_range_succ,mass,sum_insert hx] at h
  have k := a.total
  unfold mass at k
  omega

theorem Area.column (a : Area Q N n t) (hv : v ∈ Q) :
    t + N + v ≤ n + Q.card := by
  have h := least (Q.erase v) (fun e => a.pos (mem_erase.mp e).2)
  have card : 0 < Q.card := card_pos.mpr ⟨v,hv⟩
  rw [card_erase_of_mem hv,Nat.sub_add_cancel card] at h
  have k := a.total
  unfold mass at k h
  rw [sum_range_succ] at k
  have s := sum_erase_add Q (fun i => i) hv
  omega

private theorem move (a : Area Q N n t) (px : 0 < x) (hx : x ∉ Q) (hv : v ∈ Q) :
    Area (insert x (Q.erase v)) N (n+x) (t+v) := by
  have no : x ∉ Q.erase v := fun h => hx (mem_erase.mp h).2
  have card : 0 < Q.card := card_pos.mpr ⟨v,hv⟩
  refine ⟨?_,?_⟩
  · simp [Ne.symm px.ne',a.pos]
  rw [card_insert_of_notMem no,card_erase_of_mem hv,Nat.sub_add_cancel card,
    mass,sum_insert no]
  have s := sum_erase_add Q (fun i => i) hv
  have h := a.total
  unfold mass at h ⊢
  omega

theorem Area.pair (a : Area Q N n t) (px : 0 < x) (hx : x ∉ Q) (hv : v ∈ Q) :
    t + N + v ≤ n + x := by
  have h := (move a px hx hv).base
  omega

theorem Area.twice (a : Area Q N n t) (px : 0 < x) (hx : x ∉ Q) (hv : v ∈ Q)
    (hx' : x+1 ∉ Q) (hv' : v-1 ∈ Q) :
    t + N + 2*v ≤ n + 2*x + 2 := by
  have b := move a px hx hv
  have j := b.pair (show 0 < x+1 by omega)
    (by simp [hx']) (mem_insert_of_mem (mem_erase.mpr ⟨by
      have : 0 < v := Nat.pos_of_ne_zero fun e => a.pos (e ▸ hv)
      omega,hv'⟩))
  omega

end HookAudit.Gaps
