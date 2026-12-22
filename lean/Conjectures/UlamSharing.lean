import Conjectures.UlamDefs
import Mathlib.Data.Fintype.Perm

/-! Count the permutations sending a fixed edge to a triple of a given
host. Each possible image has a fiber of the same size. -/

namespace Ulam
open Finset Filter
open scoped Classical
noncomputable section

namespace Sharing

variable {V : Type} [Fintype V] {e f g : Finset V}

def imageAt (e : Finset V) (p : Equiv.Perm V) := e.map p.toEmbedding

def fiber (e f : Finset V) := univ.filter fun p => imageAt e p = f

@[simp] theorem in_fiber {p : Equiv.Perm V} : p ∈ fiber e f ↔ imageAt e p = f := by
  simp [fiber]

theorem equal_count (e : Finset V) (same : f.card = g.card) :
    (fiber e f).card = (fiber e g).card := by
  obtain ⟨u,h⟩ := Equiv.Perm.exists_map_finset_eq f g same
  have act (p : Equiv.Perm V) : imageAt e (p.trans u) = (imageAt e p).map u.toEmbedding := by
    rw [imageAt,imageAt,Finset.map_map]
    rfl
  refine card_bij (fun p _ => p.trans u) ?_ ?_ ?_
  · intro p hp
    rw [in_fiber,act,in_fiber.mp hp,h]
  · intro p _ q _ eq
    ext a
    exact u.injective (congrArg (fun z : Equiv.Perm V => z a) eq)
  intro p hp
  have back : (p.trans u.symm).trans u = p := by ext a; simp
  refine ⟨p.trans u.symm,?_,back⟩
  rw [in_fiber,← Finset.map_inj (f:=u.toEmbedding),← act,back,in_fiber.mp hp,h]

def hits (e : Finset V) (S : System V) :=
  univ.filter fun p => imageAt e p ∈ S

private theorem hit_count (he : e.card = 3) {S : System V} (good : Triple S) :
    (hits e S).card = S.card * (fiber e e).card := by
  have eq (f : Finset V) (hf : f ∈ S) :
      ((hits e S).filter fun p => imageAt e p = f).card = (fiber e e).card := by
    refine Eq.trans ?_ (equal_count e ((good f hf).trans he.symm))
    congr 1
    ext p
    simp [hits]
    exact fun hp => hp.symm ▸ hf
  rw [card_eq_sum_card_fiberwise (s:=hits e S) (f:=imageAt e) (t:=S) (fun _ hp => (mem_filter.mp hp).2)]
  exact (sum_congr rfl eq).trans (by simp)

theorem density (he : e.card = 3) {S : System V} (good : Triple S) :
    (hits e S).card * (Fintype.card V).choose 3 = S.card * Fintype.card (Equiv.Perm V) := by
  let T := powersetCard 3 (univ : Finset V)
  have all : hits e T = univ := by
    ext p
    simp [hits,imageAt,T,he]
  have uniform : Triple T := fun _ h => (mem_powersetCard.mp h).2
  have total := hit_count he uniform
  rw [all,card_univ,show T.card = (Fintype.card V).choose 3 by simp [T,card_powersetCard]]
    at total
  rw [hit_count he good,total]
  ac_rfl

end Sharing

end
end Ulam
