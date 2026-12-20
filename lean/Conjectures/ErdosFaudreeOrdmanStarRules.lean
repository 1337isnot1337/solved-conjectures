import Conjectures.ErdosFaudreeOrdmanStarForms

/-! Linear inequalities used in a star cell. All profiles and all
disjoint pairs are checked on the canonical masks. The two inequalities
involving the auxiliary variable are the two pieces of the slope bound. -/

namespace ErdosFaudreeOrdmanRectangle.Star
open Finset Lift
noncomputable section

def touch (q : ℕ) (t : Pattern) (i j : ℕ) : Bool :=
  decide ((slot q t i ∩ slot q t j).Nonempty)

def permitted (q : ℕ) (t : Pattern) (s : List ℕ) : Bool :=
  decide (s.length ≤ 5 ∧ ∀ i j : Fin s.length, i ≠ j → touch q t (s.get i) (s.get j) = true)

def profile (s : List ℕ) : Form :=
  let f (i : ℕ) := s[i]?.getD 0
  sub (tally (fun i =>
    sub (tally (fun j => edge (f i) (f j)) s.length) (edge (f i) (f i))) s.length) (const 2)

variable {q : ℕ} {Y : Mask q → Mask q → ℝ} {t : Pattern}
    {e : Fin q ≃ Fin q} {w : ℝ}

theorem touch_iff (t : Pattern) (e : Fin q ≃ Fin q) (i j : ℕ) :
    touch q t i j = true ↔ meet (masks q) (mask t e i) (mask t e j) := by
  simp only [touch,decide_eq_true_eq,Finset.Nonempty,mem_inter,meet,masks,mem_filter,
    mem_univ,true_and,mask,mem_map]
  constructor
  · rintro ⟨c,hi,hj⟩
    exact ⟨e c,⟨c,hi,rfl⟩,c,hj,rfl⟩
  rintro ⟨_,⟨c,hi,rfl⟩,b,hj,hb⟩
  exact ⟨c,hi,e.toEmbedding.injective hb ▸ hj⟩

theorem valid_profile (h : Dual (masks q) Y) (s : List ℕ) (hs : permitted q t s) :
    Valid (values Y t e w) (profile s) := by
  simp only [permitted,decide_eq_true_eq] at hs
  let f (i : ℕ) := s[i]?.getD 0
  let y (i j : ℕ) := clipped Y (mask t e (f i)) (mask t e (f j))
  have ev (i j : ℕ) : Eval (values Y t e w) (edge (f i) (f j)) (y i j) := eval_edge h _ _
  have hv := eval_tally (x:=values Y t e w) rfl s.length _
    (fun i => (∑ j : Fin s.length, y i j.val) - y i i)
    (fun i => (eval_tally rfl s.length _ (y i) (ev i)).sub (ev i i))
  have hf (i : Fin s.length) : f i.val = s.get i := by simp [f]
  apply (hv.sub (Eval.const rfl 2)).valid
  rw [sub_nonpos,Nat.cast_ofNat]
  exact h.clipped_profile hs.1 (fun i => mask t e (f i.val)) fun i j he =>
    (touch_iff t e _ _).mp (by rw [hf,hf]; exact hs.2 i j he)

inductive Rule
  | low | high | lower | upper | limit | pos | one | two
  | diag (i : ℕ)
  | arm (i : ℕ)
  | apart (i j : ℕ)
  | list (s : List ℕ)

def unit : ℕ := 10^12
def scale : ℕ := 10^8

def pair (q : ℕ) (t : Pattern) := edge (first q t) (last q t)

def rule (B : Box) (t : Pattern) (g : ℕ) : Rule → Form
  | .low => add (const B.lo) (mul 1000 (edge 0 0))
  | .high => sub (const 0) (add (const B.hi) (mul 1000 (edge 0 0)))
  | .lower => sub (const B.p) (mul 1000 (arms B.q 0))
  | .upper => sub (mul 1000 (arms B.q 0)) (const B.r)
  | .limit => if B.limited then
      sub (add (mul 4 (arms B.q 0)) (mul 6 (edge 0 0))) (const 9) else const 0
  | .pos => sub (const 0) (pair B.q t)
  | .one => sub (add (mul unit (var 1)) (mul (10000*g) (pair B.q t))) (mul unit (pair B.q t))
  | .two => sub (add (mul unit (var 1)) (mul (20000*g) (pair B.q t)))
      (add (mul unit (pair B.q t)) (const (5858*g)))
  | .diag i => edge i i
  | .arm i => if i < B.q then sub (const B.floor) (mul 1000 (edge 0 (i+1))) else const 0
  | .apart i j => if touch B.q t i j then const 0 else edge i j
  | .list s => if permitted B.q t s then profile s else const 0

structure Aux (g : ℕ) (y w : ℝ) : Prop where
  pos : 0 ≤ y
  one : (unit:ℝ)*w + 10000*g*y ≤ unit*y
  two : (unit:ℝ)*w + 20000*g*y ≤ unit*y + 5858*g

variable {B : Box} {g : ℕ} {Z : Mask B.q → Mask B.q → ℝ} {u : Fin B.q ≃ Fin B.q}

theorem valid_rule (h : Dual (masks B.q) Z) (a : Inputs B Z)
    (hw : Aux g (clipped Z (mask t u (first B.q t)) (mask t u (last B.q t))) w) (r : Rule) :
    Valid (values Z t u w) (rule B t g r) := by
  have cv := Eval.const (x:=values Z t u w) rfl
  have zv := (cv 0).valid (by simp)
  have ed (i j) := eval_edge (t:=t) (e:=u) (w:=w) h i j
  have c := ed 0 0
  have f := eval_arms (t:=t) (e:=u) (w:=w) h 0
  rw [slot_zero] at c f
  have p := ed (first B.q t) (last B.q t)
  have v : Eval (values Z t u w) (var 1) w := Eval.var _ 1
  cases r <;> rw [rule]
  case low => exact ((cv B.lo).add (c.mul 1000)).valid (by push_cast; linarith only [a.low])
  case high => exact ((cv 0).sub ((cv B.hi).add (c.mul 1000))).valid (by push_cast; linarith only [a.high])
  case lower => exact ((cv B.p).sub (f.mul 1000)).valid (by push_cast; linarith only [a.lower])
  case upper => exact ((f.mul 1000).sub (cv B.r)).valid (by push_cast; linarith only [a.upper])
  case limit =>
    split
    next hl => exact (((f.mul 4).add (c.mul 6)).sub (cv 9)).valid (by push_cast; linarith only [a.limit hl])
    exact zv
  case pos => exact ((cv 0).sub p).valid (by push_cast; linarith only [hw.pos])
  case one => exact (((v.mul unit).add (p.mul (10000*g))).sub (p.mul unit)).valid (by rw [sub_nonpos]; push_cast; exact hw.one)
  case two => exact (((v.mul unit).add (p.mul (20000*g))).sub ((p.mul unit).add (cv (5858*g)))).valid (by rw [sub_nonpos]; push_cast; exact hw.two)
  case diag i => exact (ed i i).valid (h.clipped_diag _)
  case arm i =>
    split
    next hi =>
      let j : Fin B.q := ⟨i,hi⟩
      have ev := ed 0 (j.val+1)
      rw [slot_zero,slot_leaf] at ev
      exact ((cv B.floor).sub (ev.mul 1000)).valid (by push_cast; linarith only [a.arm (u j)])
    exact zv
  case apart i j =>
    split
    · exact zv
    next he => exact (ed i j).valid (h.clipped_zero (mt (touch_iff t u i j).mpr he)).le
  case list s =>
    split
    next he => exact valid_profile h s he
    exact zv

end
end ErdosFaudreeOrdmanRectangle.Star
