import Conjectures.EightCycleReferenceRow
import Conjectures.EightCycleExpand

namespace EightCycle.Copies
open Finset
noncomputable section

open scoped Classical
open Function
variable {I J F S U V : Type*} {m n k q D B r t : ℕ}

variable [Field F] [Fintype J]
  {T : Finset (Board J S F)} {A : Finset (Board (Option I) J F)}
  {g : Board (Option I) J F → Board (Option I) S F} {Y : Finset (Board I J F)}
  {u v : J → F} {X W : Board I J F} {M : Board J S F}

omit [Fintype J] in
theorem coordinate {i : I} {j : J}
    (he : eraseAt (i,j) X = eraseAt (i,j) W)
    (a : I) (b : J) (hne : (a,b) ≠ (i,j)) : X (a,b) = W (a,b) := by
  have h := congrFun he (a,b)
  simpa only [eraseAt,update_of_ne hne] using h

def residual (g : Board (Option I) J F → Board (Option I) S F) (u : J → F)
    (M : Board J S F) (X : Board I J F) := tail (g (stack u X)) - act X M

theorem rigid_axis (h : Matched T A g) (t : Tests A Y u v) {Z : Board I J F}
    (hz : Z ∈ Y) (hx : X ∈ Y) (hw : W ∈ Y) (p : I × J)
    (he : eraseAt p X = eraseAt p W) :
    residual g u (observations g u v Z) X = residual g u (observations g u v Z) W := by
  obtain ⟨i,j⟩ := p
  let M := observations g u v Z
  ext ⟨a,s⟩
  change g (stack u X) (some a,s) - act X M (a,s) = g (stack u W) (some a,s) - act W M (a,s)
  by_cases ha : a=i
  · subst a
    have hk (b : J) (hb : b ≠ j) : X (i,b) = W (i,b) :=
      coordinate he i b (by simpa using hb)
    obtain ⟨N,_,_,_,_,hn,_⟩ := h _ (t.test j X hx).2 _ (t.kept W hw)
    have hj : M (j,s) = N (j,s) := observed h t hz hx hw hn s
    have ht := congrFun hn (some i,s)
    have h1 := h.rows (t.test j X hx).2 (t.kept X hx) (i:=some i) (fun _ => rfl) s
    rw [Pi.sub_apply,Pi.sub_apply,h1,act_stack,act_stack,act_diff X W N i j s hk,← hj,
      ← act_diff X W M i j s hk] at ht
    rw [sub_eq_iff_eq_add.mp ht]
    ring
  · have hk (b : J) : X (a,b) = W (a,b) :=
      coordinate he a b (fun e => ha (Prod.mk.inj e).1)
    rw [same_act X W M a s hk,h.rows (t.kept X hx) (t.kept W hw) (i:=some a) hk s]

end
end EightCycle.Copies
