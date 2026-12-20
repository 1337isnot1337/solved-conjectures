import Conjectures.ErdosFaudreeOrdmanFourSquareSimplex
import Conjectures.ErdosFaudreeOrdmanFourSquarePair

/-! The rows used in certificates. All inequalities have zero right
side and are scaled by 1000. -/

namespace ErdosFaudreeOrdmanRectangle.Four.Cycle
open Finset Lift
noncomputable section

open ErdosFaudreeOrdmanRectangle.Star

def All (x : ℕ → ℝ) (L : List Form) := ∀ f ∈ L, Valid x f

variable {x : ℕ → ℝ} {P Q : List Form} {u v p r s : Form} {a b c d e : ℝ}

theorem All.join (p : All x P) (q : All x Q) : All x (P ++ Q) := by
  intro f hf
  exact (List.mem_append.mp hf).elim (p f) (q f)

theorem All.cons {f : Form} (h : Valid x f) (tail : All x P) : All x (f::P) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl|hg
  · exact h
  exact tail g hg

theorem All.nil (x : ℕ → ℝ) : All x [] := by simp [All]

def line (f : Form) := sub (mul 1000 f) (const 1000)

theorem line_valid (hx : x 0 = 1) (ev : Eval x u a) (ha : a ≤ 1) : Valid x (line u) := by
  apply ((ev.mul 1000).sub (Eval.const hx 1000)).valid
  push_cast
  linarith

def edgeList (u v p : Form) : List Form :=
  [sub (const 527) (mul 1000 p), line p,
   line (add v (mul 2 p)), line (add (mul 3 v) (mul 3 p)),
   line (add u (mul 2 p)), line (add (mul 3 u) (mul 3 p)),
   line (add (add u v) (mul 4 p)),
   line (add (add u (mul 3 v)) (mul 6 p)),
   line (add (add (mul 3 u) v) (mul 6 p)),
   line (add (add (mul 3 u) (mul 3 v)) (mul 9 p)),
   line (add (add (mul 6 u) (mul 6 v)) (mul 16 p))]

theorem edgeList_ok (hx : x 0 = 1) (hu : Eval x u a) (hv : Eval x v b) (hp : Eval x p c)
    (h : Edge a b c) : All x (edgeList u v p) := by
  refine All.cons ((Eval.const hx 527).sub (hp.mul 1000) |>.valid ?_) ?_
  · push_cast
    linarith only [h.high]
  exact All.cons (line_valid hx hp h.one) <|
    All.cons (line_valid hx (hv.add (hp.mul 2)) (by simpa using h.right)) <|
    All.cons (line_valid hx ((hv.mul 3).add (hp.mul 3)) (by simpa using h.threeRight)) <|
    All.cons (line_valid hx (hu.add (hp.mul 2)) (by simpa using h.left)) <|
    All.cons (line_valid hx ((hu.mul 3).add (hp.mul 3)) (by simpa using h.threeLeft)) <|
    All.cons (line_valid hx ((hu.add hv).add (hp.mul 4)) (by simpa using h.both)) <|
    All.cons (line_valid hx ((hu.add (hv.mul 3)).add (hp.mul 6)) (by simpa using h.fiveRight)) <|
    All.cons (line_valid hx (((hu.mul 3).add hv).add (hp.mul 6)) (by simpa using h.fiveLeft)) <|
    All.cons (line_valid hx (((hu.mul 3).add (hv.mul 3)).add (hp.mul 9)) (by simpa using h.nine)) <|
    All.cons (line_valid hx (((hu.mul 6).add (hv.mul 6)).add (hp.mul 16)) (by simpa using h.sixteen))
      (All.nil x)

def extraList (u v p r s : Form) : List Form :=
  [line (add (add p r) s),
   line (add (add (add v (mul 2 p)) r) (mul 2 s)),
   line (add (add (add u (mul 2 p)) (mul 2 r)) s),
   line (add (add (add (add u v) (mul 4 p)) (mul 2 r)) (mul 2 s)),
   line (add (add (add (mul 3 u) (mul 3 p)) (mul 3 r)) s),
   line (add (add (add (mul 3 v) (mul 3 p)) r) (mul 3 s))]

theorem extraList_ok (hx : x 0 = 1) (hu : Eval x u a) (hv : Eval x v b) (hp : Eval x p c)
    (hr : Eval x r d) (hs : Eval x s e) (h : Extra a b c d e) : All x (extraList u v p r s) :=
  All.cons (line_valid hx ((hp.add hr).add hs) h.tri) <|
  All.cons (line_valid hx (((hv.add (hp.mul 2)).add hr).add (hs.mul 2)) (by simpa using h.right)) <|
  All.cons (line_valid hx (((hu.add (hp.mul 2)).add (hr.mul 2)).add hs) (by simpa using h.left)) <|
  All.cons (line_valid hx ((((hu.add hv).add (hp.mul 4)).add (hr.mul 2)).add (hs.mul 2))
    (by simpa using h.both)) <|
  All.cons (line_valid hx ((((hu.mul 3).add (hp.mul 3)).add (hr.mul 3)).add hs)
    (by simpa using h.threeLeft)) <|
  All.cons (line_valid hx ((((hv.mul 3).add (hp.mul 3)).add hr).add (hs.mul 3))
    (by simpa using h.threeRight)) (All.nil x)

end
end ErdosFaudreeOrdmanRectangle.Four.Cycle
