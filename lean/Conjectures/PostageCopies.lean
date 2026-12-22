import Conjectures.PostagePlan

namespace Postage.Place
open Finset
noncomputable section

variable {h n m k K O d t s Q : ℕ} {pos : Bool} {A : Finset ℤ}
  {S T X Y : Type} [Fintype S] [Fintype T] [Fintype X] [Fintype Y]

variable (C : Seed pos h n A)
abbrev Index := {i : Fin n // i ∉ C.bad}
abbrev Copies (t : ℕ) := Index C × (Fin h → Fin t)
abbrev Labels (A : Finset ℤ) (t : ℕ) := ↥A × Fin t

def join (u : Copies C t) : Fin h ↪ Labels A t where
  toFun i := (C.edge u.1.val i,u.2 i)
  inj' _ _ he := C.distinct u.1.property (congrArg Prod.fst he)

def initial (a : Labels A t) := a.1.val

theorem join_sum (u : Copies C t) : (∑ i, initial (join C u i)) = (u.1.val.val:ℤ) :=
  C.target u.1.val

theorem join_unique (u v : Copies C t) (he : ∀ i, ∃ j, join C u i = join C v j) :
    u = v := by
  have hu := same_sum (join C u).injective he initial
  rw [join_sum,join_sum] at hu
  have hm : u.1 = v.1 := Subtype.ext (Fin.ext (Int.ofNat_inj.mp hu))
  refine Prod.ext hm ?_
  funext i
  obtain ⟨j,hj⟩ := he i
  have hc : C.edge u.1.val i = C.edge v.1.val j := congrArg Prod.fst hj
  rw [hm] at hc
  have hij := C.distinct v.1.property hc
  subst j
  exact congrArg Prod.snd hj

theorem index_size : Fintype.card (Index C) + C.bad.card = n := by
  simpa [Index,Fintype.card_subtype,sdiff_eq_filter] using
    card_sdiff_add_card_eq_card (s:=C.bad) (subset_univ C.bad)

theorem copies_size (t : ℕ) :
    Fintype.card (Copies C t) + C.bad.card * t^h = n * t^h := by
  simpa [Copies,add_mul] using congrArg (· * t^h) (index_size C)

theorem copies_bound (z : ℕ) :
    num (fun u : Copies C t => u.1.val.val = z) ≤ t^h := by
  have hm := num_inj_card (p:=fun u : Copies C t => u.1.val.val = z)
    Prod.snd fun u hu v hv he => Prod.ext (Subtype.ext (Fin.ext (hu.trans hv.symm))) he
  simpa using hm

end
end Postage.Place
