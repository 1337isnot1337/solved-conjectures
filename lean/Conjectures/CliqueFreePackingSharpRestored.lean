import Conjectures.CliqueFreePackingSharpCharges

/-! Restoration is a sequence of changes of the retention flags alone.
The original conflict flags are kept fixed. The same proposal
oscillation bound applies throughout the sequence. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

variable {I : Type}

theorem retain_reads {X : Finset I} (q : I → ℝ) {ω ω' : I → Bool}
    (h : ∀ i ∈ X, ω i = ω' i) : retain q X ω = retain q X ω' := by
  have e : quiet X ω ↔ quiet X ω' :=
    forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]
  unfold retain clear
  rw [e]

theorem flag_reads (q : I → ℝ) (N : I → Finset I) (i : I) {ω ω' : I → Bool}
    (h : ∀ j ∈ N i, ω j = ω' j) : flag q N i ω = flag q N i ω' := factor_reads q h

def remove (N : I → Finset I) (ω : I → Bool) (i : I) :=
  if rejected N ω i then false else ω i

private theorem change_many [DecidableEq I] {c : I → ℝ} {f : (I → Bool) → ℝ}
    (h : Oscillation c f) (ω : I → Bool) (X : Finset I) (v : I → Bool)
    (same : ∀ i ∉ X, v i = ω i) : |f v - f ω| ≤ ∑ i ∈ X, c i := by
  induction X using Finset.induction_on generalizing v with
  | empty =>
    have e : v = ω := funext fun i => same i (by simp)
    simp [e]
  | @insert i X hi ih =>
    let u := Function.update v i (ω i)
    have gap := h i v u (fun j hj => by simp [u,Function.update_of_ne hj])
    have agree : ∀ j ∉ X, u j = ω j := by
      intro j hj
      by_cases e : j = i
      · simp [u,e]
      rw [show u j = v j by simp [u,e]]
      exact same j (by simp [e,hj])
    rw [sum_insert hi]
    exact (abs_sub_le _ (f u) _).trans (add_le_add gap (ih u agree))

theorem removal [DecidableEq I] [Fintype I] {c : I → ℝ} {f : (I → Bool) → ℝ}
    (h : Oscillation c f) (N : I → Finset I) (ω : I → Bool) :
    |f (remove N ω) - f ω| ≤ rejectedCost N c ω := by
  rw [rejectedCost,← sum_filter]
  refine change_many h ω _ _ fun i hi => ?_
  simp only [mem_filter,mem_univ,true_and] at hi
  simp [remove,hi]

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {D : B → Board k V} {G : SimpleGraph V} {N : Cell B k V → Finset (Cell B k V)}
    {q : Cell B k V → ℝ} {b : B} {z : Fin k ⊕ V}

theorem remove_kept (G : SimpleGraph V) (D : B → Board k V)
    (ω : Cell B k V → Bool) (i : Cell B k V) (hi : i ∈ support D i.1) :
    remove (rivals G D) ω i = kept G D ω i := by
  apply Bool.eq_iff_iff.mpr
  rw [kept_iff,remove]
  split
  · next e =>
      exact iff_of_false Bool.false_ne_true (fun h => by
        obtain ⟨_,j,hj,he⟩ := e
        exact Bool.false_ne_true ((h.2.2 _ hj).symm.trans he))
  next e =>
    exact ⟨fun h => by_contra fun hn => e (rejected_of_not_accepted hi h hn),fun h => h.2.1⟩

theorem retain_kept (G : SimpleGraph V) (D : B → Board k V)
    (q : Cell B k V → ℝ) (ω : Cell B k V → Bool) (b : B) (z : Fin k ⊕ V) :
    retain q (line D b z) (remove (rivals G D) ω) =
      retain q (line D b z) (kept G D ω) :=
  retain_reads q (fun i hi => remove_kept G D ω i (line_active hi))

theorem retained_kept (G : SimpleGraph V) (D : B → Board k V)
    (f : Weights B k V) (a : Rates) (b : B) (z : Fin k ⊕ V)
    (M mark q : Cell B k V → ℝ) (ω : Cell B k V → Bool) :
    retained N q D f a b z M mark ω (remove (rivals G D) ω) =
      retained N q D f a b z M mark ω (kept G D ω) := by
  let w := remove (rivals G D) ω
  have r (i) : retain q (rowSet D i) w = retain q (rowSet D i) (kept G D ω) :=
    retain_kept G D q ω i.1 (.inl (row i))
  have c (i) : retain q (colSet D i) w = retain q (colSet D i) (kept G D ω) :=
    retain_kept G D q ω i.1 (.inr (col i))
  have o (i) : retain q (opposite D z i) w = retain q (opposite D z i) (kept G D ω) := by
    cases z with
    | inl _ => exact c i
    | inr _ => exact r i
  unfold w at r c o
  simp only [retained,testRetained,cellRetained,r,c,o]

variable [DecidableEq B] [DecidableEq V]
    {ω ω' v v' : Cell B k V → Bool} {i : Cell B k V}

theorem test_reads (q : Cell B k V → ℝ)
    (h : ∀ j ∈ firstFlags N D z i, ω j = ω' j ∧ v j = v' j) :
    testRetained N q D z i ω v = testRetained N q D z i ω' v' := by
  rw [testRetained,testRetained,flag_reads q N i (fun j hj => (h j (mem_union_left _ hj)).1),
    retain_reads q (fun j hj => (h j (mem_union_right _ hj)).2)]

theorem cell_reads (q : Cell B k V → ℝ)
    (h : ∀ j ∈ secondFlags N D i, ω j = ω' j ∧ v j = v' j) :
    cellRetained N q D i ω v = cellRetained N q D i ω' v' := by
  rw [cellRetained,cellRetained,flag_reads q N i (fun j hj => (h j (mem_union_left _ hj)).1),
    retain_reads q (X:=rowSet D i) (fun j hj => (h j (mem_union_right _ (mem_union_left _ hj))).2),
    retain_reads q (X:=colSet D i) (fun j hj => (h j (mem_union_right _ (mem_union_right _ hj))).2)]

end
end CliqueFreePacking.Sharp
