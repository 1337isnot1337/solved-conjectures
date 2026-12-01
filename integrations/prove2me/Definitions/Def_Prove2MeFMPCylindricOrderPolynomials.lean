import Mathlib

namespace Prove2MeFMPCylindricOrderPolynomials

structure Shape where
  rows : ℕ
  outer : Fin rows → ℕ
  inner : Fin rows → ℕ
  shift : ℕ

def columnBound (S : Shape) : ℕ := Finset.univ.sup S.outer

abbrev Cell (S : Shape) :=
  {p : Fin S.rows × Fin (columnBound S+1) | S.inner p.1 < p.2.val ∧ p.2.val ≤ S.outer p.1}

def Boundaries (S : Shape) : Prop :=
  0 < S.rows ∧ Antitone S.outer ∧ Antitone S.inner ∧ ∀ i, S.inner i ≤ S.outer i

def Seam (S : Shape) (slack : ℕ) : Prop :=
  ∀ i j : Fin S.rows, i.val=0 → j.val+1=S.rows →
    S.outer i ≤ S.outer j+S.shift+slack ∧ S.inner i ≤ S.inner j+S.shift+slack

def Standard (S : Shape) : Prop := Boundaries S ∧ Seam S 0
def Relaxed (S : Shape) : Prop := Boundaries S ∧ Seam S 1

def Step (S : Shape) (u v : Cell S) : Prop :=
  (u.val.1=v.val.1 ∧ v.val.2.val=u.val.2.val+1) ∨
  (v.val.1.val=u.val.1.val+1 ∧ v.val.2=u.val.2) ∨
  (u.val.1.val+1=S.rows ∧ v.val.1.val=0 ∧ v.val.2.val=u.val.2.val+S.shift)

def Acyclic (S : Shape) : Prop :=
  ¬ ∃ d : ℕ, 0 < d ∧ ∃ w : Fin (d+1) → Cell S, w 0=w (Fin.last d) ∧
    ∀ i : Fin d, Step S (w i.castSucc) (w i.succ)

noncomputable def fillCount (S : Shape) (t : ℕ) : ℕ :=
  Set.ncard {f : Cell S → Fin t | ∀ u v, Step S u v → f v ≤ f u}

def Counts (S : Shape) (p : Polynomial ℚ) : Prop :=
  ∀ t : ℕ, 0 < t → p.eval (t : ℚ)=(fillCount S t : ℚ)

def exampleShape : Shape :=
  ⟨5,fun i => [9,9,8,6,2][i.val]!,fun i => [7,7,6,1,0][i.val]!,6⟩

end Prove2MeFMPCylindricOrderPolynomials
