import Conjectures.PostageHidden

namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

def dot (i r : Cell h T) : ℤ := if i = r then 1 else 0

def panel (P : Pair T) (o : Fin h) (A : Finset T) (r : Cell h T) :=
  ∃ v ∈ A, v ≠ P.pivot A ∧ side o A v = r

instance (P : Pair T) (o : Fin h) (A : Finset T) (r : Cell h T) :
    Decidable (panel P o A r) := by
  unfold panel
  infer_instance

def stripe (P : Pair T) (o : Fin h) (A : Finset T) (r : Cell h T) : ℤ :=
  if panel P o A r then 1 else 0

def root (P : Pair T) (a : Fin h ↪ T) (i : Cell h T) :=
  ∃ A, kind P a i = .assist A ∧ A ≠ labels a ∧ a i.1 = P.pivot A

def screen (P : Pair T) (o : Fin h) (a : Fin h ↪ T) (f : Data h T)
    (r i : Cell h T) : ℤ :=
  match kind P a i with
  | .plain => if buried P o a r then 0 else f (key a i,r)
  | .tag => dot (aim P o a i) r
  | .assist A => if A ≠ labels a ∧ a i.1 = P.pivot A then stripe P o A r
    else dot (aim P o a i) r

theorem screen_poly (P : Pair T) (o : Fin h) (a : Fin h ↪ T)
    (r i : Cell h T) : Poly (fun f => screen P o a f r i) := by
  unfold screen
  cases kind P a i with
  | plain =>
    by_cases hb : buried P o a r
    · simp only [hb,ite_true]
      exact Poly.const _
    simp only [hb,ite_false]
    exact Poly.var _
  | tag => exact Poly.const _
  | assist _ => exact Poly.const _

omit [Fintype T] in
theorem root_spec (hi : root P a i) (o : Fin h) :
    ∃ A, kind P a i = .assist A ∧ A ≠ labels a ∧
      a i.1 = P.pivot A ∧ panel P o A (aim P o a i) := by
  obtain ⟨A,ha,hb,hv⟩ := hi
  obtain ⟨hg,hg'⟩ := gap_ok P (assist_iff.mp ha).2.1 hb
  have hn : gap P a A ≠ P.pivot A := fun h => hg' ((h.trans hv.symm).symm ▸ inside a i.1)
  exact ⟨A,ha,hb,hv,_,hg,hn,by simp [aim,ha,auxRow,hb,hv]⟩

omit [Fintype T] [DecidableEq T] in
theorem panel_unique (hp : panel P o A r) (hq : panel P o B r) : A = B := by
  obtain ⟨v,_,_,rfl⟩ := hp
  obtain ⟨w,_,_,he⟩ := hq
  simp [side] at he
  exact he.1.symm

omit [Fintype T] in
theorem root_unique (hi : root P a i) (hj : root P a j)
    (hA : kind P a i = .assist A) (hB : kind P a j = .assist A) : i = j := by
  obtain ⟨A',ha,_,hv⟩ := hi
  obtain ⟨B',hb,_,hw⟩ := hj
  rw [hA] at ha
  rw [hB] at hb
  cases ha
  cases hb
  exact assist_same hA hB (hv.trans hw.symm)

end
end Postage.Signed
