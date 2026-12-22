import Conjectures.ErdosFaudreeOrdmanFourSquareCoefficients

/-! Each leaf uses one combination of stationary rows and four
independent combinations of valid profile bounds. -/

namespace ErdosFaudreeOrdmanRectangle.Four.Cycle
open Finset Lift
noncomputable section

open ErdosFaudreeOrdmanRectangle.Star

abbrev Pay := List (ℕ × ℕ)

def bill (L : List Form) : Pay → Form
  | [] => const 0
  | (i,t)::cs => add (mul t (L[i]?.getD (const 0))) (bill L cs)

def corner (L : List Form) (F : Forms) (t : Ray) (s : Pay) : Bool :=
  check (dotForm t F) (bill L s) 1 0

inductive Tree
  | leaf (M : Mix) (a b c d : Pay)
  | node (i j : Fin 4) (left right : Tree)

def Tree.test (L : List Form) (F : Forms) (rate : ℕ) (V : Corners) : Tree → Bool
  | .leaf M a b c d =>
    M.covers rate && corner L (M.goal F) (V 0) a && corner L (M.goal F) (V 1) b &&
      corner L (M.goal F) (V 2) c && corner L (M.goal F) (V 3) d
  | .node i j l r => decide (i ≠ j) && l.test L F rate (split V i j) && r.test L F rate (split V j i)

variable {B : Board} {U V : Vec} {p : ℝ} {x : ℕ → ℝ}
    {F : Forms} {q v : Vec} {m : ℝ} {L : List Form} {rate : ℕ}

theorem bill_valid (hx : x 0 = 1) (h : All x L) (s : Pay) : Valid x (bill L s) := by
  have z : Valid x (const 0) := (Eval.const hx 0).valid (by norm_num)
  induction s with
  | nil => exact z
  | cons t l ih =>
    obtain ⟨i,t⟩ := t
    have term : Valid x (L[i]?.getD (const 0)) := by
      by_cases hi : i < L.length
      · simpa only [List.getElem?_eq_getElem hi,Option.getD_some] using
          h _ (List.getElem_mem (l:=L) hi)
      simpa [List.getElem?_eq_none (not_lt.mp hi)] using z
    exact (term.mul t).add ih

theorem corner_bound (hx : x 0 = 1) (rows : All x L) (h : ∀ j, Eval x (F j) (q j))
    {t : Ray} {s : Pay} (pass : corner L F t s) : weight (fun i => t i) q ≤ 0 :=
  sound hx (eval_dot t h) (bill_valid hx rows s) pass

theorem Tree.correct {T : Tree} {W : Corners} (e : Equilibrium B v m)
    (rows : All (inputs B U V p) L) (h : ∀ j, Eval (inputs B U V p) (F j) (q j))
    (high : rate ≠ 29 → 7*m ≤ 1) (span : Span W v) (pass : T.test L F rate W) :
    weight v q + ((rate:ℝ)-9)*(7*m-1) ≤ 0 := by
  induction T generalizing W with
  | node i j l r ih ik =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at pass
    rcases span.bisect i j pass.1.1 with a|b
    · exact ih a pass.1.2
    exact ik b pass.2
  | leaf M a b c d =>
    simp only [test,Bool.and_eq_true] at pass
    obtain ⟨⟨⟨⟨hc,ha⟩,hb⟩,hd⟩,he⟩ := pass
    apply M.close e high hc
    apply span.interpolate
    intro i
    fin_cases i
    · exact corner_bound rfl rows (M.eval h) ha
    · exact corner_bound rfl rows (M.eval h) hb
    · exact corner_bound rfl rows (M.eval h) hd
    · exact corner_bound rfl rows (M.eval h) he

theorem internal {T : Tree} (pass : T.test baseRows (fun _ => const 0) 29 axes)
    (h : Good B) (e : Equilibrium B v m) : m ≤ 1/7 := by
  have hz (j : Fin 4) : Eval (inputs B 0 0 0) (const 0) (0:ℝ) := by
    simpa using (Eval.const (x:=inputs B 0 0 0) rfl 0)
  have b := Tree.correct (q:=fun _ => 0) e (base_ok h) hz (by simp)
    (initial_span e.nn) pass
  simp [weight] at b
  linarith

end
end ErdosFaudreeOrdmanRectangle.Four.Cycle
