import Conjectures.SumCurvePriority

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open Rohrbach

variable {T : Type} [Fintype T] (f : T → ℕ)

abbrev Tag (T : Type) (n t : ℕ) := T ⊕ (Fin n × Bool × Fin t)

def index (f : T → ℕ) : Tag T n t → ℕ
  | .inl a => f a
  | .inr (i,b,_) => if b then i.val else 0

def codes (t : ℕ) : Fin (t^2) ≃ (Fin t × Fin t) :=
  (finCongr (sq t)).trans finProdFinEquiv.symm

abbrev Row (n t : ℕ) := Rows n (t^2)

def reserve (p : Row n t) : Tag T n t × Tag T n t :=
  (.inr (p.1,false,(codes _ p.2).1),.inr (p.1,true,(codes _ p.2).2))

omit [Fintype T] in
theorem reserve_inj : Function.Injective (reserve (T:=T) (n:=n) (t:=t)) := by
  intro p r he
  simp only [reserve,Prod.mk.injEq,Sum.inr.injEq] at he
  exact Prod.ext he.1.1 ((codes _).injective (Prod.ext he.1.2.2 he.2.2.2))

def take (K i : ℕ) : Fin (capacity f K i) ↪ {p // edge f i p} :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin,← num_card]
    exact min_le_right _ _))

def actual (p : Row n t) (hp : realRow f p) :=
  take f (t^2) p.1.val ⟨p.2.val,hp⟩

def duo (p : Row n t) : Tag T n t × Tag T n t :=
  if h : realRow f p then
    (.inl (actual f p h).val.1,.inl (actual f p h).val.2)
  else reserve p

theorem duo_real (p : Row n t) (h : realRow f p) :
    ∃ a b : T, (duo f p).1 = .inl a ∧ (duo f p).2 = .inl b := by
  rw [duo,dite_eq_left h]
  exact ⟨_,_,rfl,rfl⟩

theorem duo_ne (p : Row n t) : (duo f p).1 ≠ (duo f p).2 := by
  rw [duo]
  split
  · exact fun e => edge_ne (actual f p ‹_›).property (Sum.inl.inj e)
  simp [reserve]

theorem duo_score (p : Row n t) : index f (duo f p).1 + index f (duo f p).2 = p.1.val := by
  rw [duo]
  split
  · exact (actual f p ‹_›).property.1
  simp [reserve,index]

end
end SumCurve
