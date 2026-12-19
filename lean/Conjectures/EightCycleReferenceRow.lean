import Conjectures.EightCycleMatch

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

structure Tests (A : Finset (Board (Option I) J F)) (Y : Finset (Board I J F))
    (u v : J → F) : Prop where
  kept : ∀ X ∈ Y, stack u X ∈ A
  test : ∀ j, ∀ X ∈ Y, v j ≠ u j ∧ stack (update u j (v j)) X ∈ A

def observations (g : Board (Option I) J F → Board (Option I) S F) (u v : J → F)
    (X : Board I J F) : Board J S F :=
  fun p => (g (stack (update u p.1 (v p.1)) X) (none,p.2) - g (stack u X) (none,p.2)) /
    (v p.1 - u p.1)

theorem observed (h : Matched T A g) (t : Tests A Y u v) {Z : Board I J F}
    (hz : Z ∈ Y) (hx : X ∈ Y) (hw : W ∈ Y) {j : J}
    (he : g (stack (update u j (v j)) X) - g (stack u W) =
      act (stack (update u j (v j)) X) M - act (stack u W) M) (s : S) :
    observations g u v Z (j,s) = M (j,s) := by
  have h1 := h.rows (t.test j Z hz).2 (t.test j X hx).2 (i:=none) (fun _ => rfl) s
  have h2 := h.rows (t.kept Z hz) (t.kept W hw) (i:=none) (fun _ => rfl) s
  have ha := act_diff (stack (update u j (v j)) X) (stack u W) M none j s
    (fun _ hk => update_of_ne hk _ _)
  rw [stack_none,stack_none,update_self] at ha
  have hb := congrFun he (none,s)
  rw [Pi.sub_apply,Pi.sub_apply,ha] at hb
  change (g (stack (update u j (v j)) Z) (none,s) - g (stack u Z) (none,s)) /
    (v j - u j) = _
  rw [h1,h2,hb,div_eq_iff (sub_ne_zero.mpr (t.test j Z hz).1),mul_comm]

theorem observed_row (h : Matched T A g) (t : Tests A Y u v)
    (hx : X ∈ Y) (j : J) :
    ∃ M ∈ T, ∀ s, observations g u v X (j,s) = M (j,s) := by
  obtain ⟨M,hm,_,_,_,he,_⟩ := h _ (t.test j X hx).2 _ (t.kept X hx)
  exact ⟨M,hm,observed h t hx hx hx he⟩

end
end EightCycle.Copies
