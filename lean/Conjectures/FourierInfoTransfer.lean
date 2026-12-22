import Conjectures.FourierInfoSum

namespace FourierDim.Info
open Finset Real
open scoped Classical
noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

variable {p q : X → ℝ}

omit [Fintype Y] in
private theorem cut (g : X → Y) (y : Y) (hp : Law p) (hq : Law q) (a : AC p q) :
    (0 < push p g y → 0 < push q g y) ∧
    push p g y * log (push p g y / push q g y) ≤
      push (fun i => p i * log (p i/q i)) g y := by
  let u (v : X → ℝ) (i : X) := if g i = y then v i else 0
  have n (v) (h : Law v) (i) : 0 ≤ u v i := by
    unfold u
    split
    · exact h.nn i
    · exact le_rfl
  have b : AC (u p) (u q) := by
    intro i
    unfold u
    split
    · exact a i
    · exact id
  refine ⟨ac_total (n p hp) (n q hq) b, (log_sum (n p hp) (n q hq) b).trans_eq ?_⟩
  apply sum_congr rfl
  intro i _
  by_cases e : g i = y <;> simp [u,e]

omit [Fintype Y] in
theorem ac_push (hp : Law p) (hq : Law q) (a : AC p q) (g : X → Y) :
    AC (push p g) (push q g) :=
  fun y => (cut g y hp hq a).1

theorem kl_push (hp : Law p) (hq : Law q) (a : AC p q) (g : X → Y) :
    KL (push p g) (push q g) ≤ KL p q := by
  apply (sum_le_sum (s:=univ) fun y _ => (cut g y hp hq a).2).trans_eq
  simpa only [mul_one,KL] using push_avg (fun i => p i * log (p i/q i)) g (fun _ => 1)

end
end FourierDim.Info
