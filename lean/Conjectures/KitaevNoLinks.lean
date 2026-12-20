import Conjectures.KitaevLastTours
import Conjectures.KitaevLastRow

/-! An edge between two balanced tours would make their exchange
average strictly cheaper. Thus the pieces of a minimal partition
have no edges between them. -/

namespace KitaevTours.Last
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {D : SemiTransitive G} {F : Costs V}
    {T U : Tour V}

private theorem saturate (l : List V) (f g : V → ℕ) (k : ℕ) (cap : ∀ x, f x + g x ≤ k) :
    total l f + total l g ≤ k * l.length ∧
    (k * l.length ≤ total l f + total l g → ∀ x ∈ l, f x + g x = k) := by
  induction l with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total_cons,List.length_cons,Nat.mul_add,mul_one]
    have := cap x
    constructor
    · omega
    intro h y hy
    rcases List.mem_cons.mp hy with rfl|m
    · omega
    exact ih.2 (by omega) y m

theorem no_link (ht : Half D.costs T) (hu : Half D.costs U) (un : U.nodes.Nodup)
    (sep : Separate D.costs T U) (x : V) (hx : x ∈ T.nodes) (y : V) (hy : y ∈ U.nodes) :
    ¬G.Adj x y := by
  let F := D.costs
  have fail : ¬Merge F T U (T.nodes.length/2 + U.nodes.length/2) := sep
  have pt : T.price F ≤ T.nodes.length/2 := ht.cheap
  have pu : U.price F ≤ U.nodes.length/2 := hu.cheap
  have tight : T.nodes.length/2 + U.nodes.length/2 ≤ T.price F + U.price F := by
    obtain ⟨W,p,c⟩ := Tour.pair_rule F T U ht.large hu.large un
    by_contra! h
    exact fail ⟨W,p,by omega⟩
  have t := ht.even
  have u := hu.even
  have eqT : T.nodes.length = 2*T.price F := by omega
  have eqU : U.nodes.length = 2*U.price F := by omega
  let f (a : V) := total U.nodes (F.c a)
  let g (a : V) := total U.nodes (fun b => F.c b a)
  have row (a) := saturate U.nodes (F.c a) (fun b => F.c b a) 2 (bound D a)
  have step (a b : V) (p : Cut F T a b) :
      U.nodes.length + U.price F + U.nodes.length*F.c a b ≤ f a + g b := by
    have inner := average (T:=U) (F:=F) (fun c => F.c c b) (F.c a) (F.c a b+1) 1
      (fun c d q => by
        obtain ⟨W,w,price⟩ := p.join q
        by_contra! low
        exact fail ⟨W,w,by omega⟩) hu.large
    rw [Nat.mul_add,mul_one,one_mul] at inner
    unfold f g
    omega
  have total_le := average f g _ _ step ht.large
  have eq : T.nodes.length * (U.nodes.length + U.price F) + U.nodes.length*T.price F =
      2 * U.nodes.length * T.nodes.length := by
    rw [eqT,eqU]
    ring
  rw [eq] at total_le
  have at_x := (saturate T.nodes f g (2*U.nodes.length) (fun a => (row a).1)).2 total_le x hx
  have at_xy : D.costs.c x y + D.costs.c y x = 2 := (row x).2 at_x.ge y hy
  intro adj
  have := (D.pair_iff x y adj.ne).mpr adj
  omega

end
end KitaevTours.Last
