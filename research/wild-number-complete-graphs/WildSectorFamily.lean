import WildSectorOrigins
import WildSectorInvolution
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-!
# Independent permutations at all 55 prisms

Two different centres have distinct origins in each team and
distinct differences between each pair of teams. This gives
edge disjointness when the chosen layers agree. For different
layers, the location of a single edge already separates them.
-/

namespace WildExchange.Sectors.Rows
open Cyclic Pairs WildFour

abbrev Plan := Block → Fin 5 → Equiv.Perm Layer

def choose (g : Plan) (t : Block) (d : Radius) :=
  if d = 0 then Equiv.refl Layer else g t ⟨(d.val-1)%5,Nat.mod_lt _ (by decide)⟩

def select (g : Plan) (p : Port) : Choices := fun d => choose g p.1 d p.2

def mate (b c : Row) (g : Plan) (p : Port) :=
  column (point b c p.1) (select g p)

variable {b c : Row} (h : Compatible b c)

include h in
private theorem at_team (j : Layer) :
    Function.Injective fun t => get (point b c t) j := by
  fin_cases j
  · exact Function.injective_id
  · exact h.first
  exact h.next

private theorem reverse {f g : Row} (e : Function.Injective fun t => f t - g t) :
    Function.Injective fun t => g t - f t := by
  intro i k a
  apply e
  simpa only [neg_sub] using congrArg Neg.neg a

include h in
private theorem difference (j k : Layer) (ne : j ≠ k) :
    Function.Injective fun t => get (point b c t) k - get (point b c t) j := by
  fin_cases j <;> fin_cases k <;> try exact (ne rfl).elim
  · exact h.diff
  · exact h.last
  · exact reverse h.diff
  · exact h.cross
  · exact reverse h.last
  exact reverse h.cross

include h in
private theorem separate (g : Plan) (x : Point) {p q : Port}
    (eq : mate b c g p x = mate b c g q x) : p = q := by
  let v := point b c p.1
  let w := point b c q.1
  let j := select g p (radius v x)
  let l := select g q (radius w x)
  change basic j v x = basic l w x at eq
  have u := same_layer v w j l x eq
  rw [← u] at eq
  have t : p.1 = q.1 := by
    rcases same_position v w j x eq with a|⟨y,z,d,a⟩
    · exact at_team h j a
    exact difference h y z d a
  apply Prod.ext t
  apply (choose g p.1 (radius v x)).injective
  change choose g p.1 (radius (point b c p.1) x) p.2 =
    choose g q.1 (radius (point b c q.1) x) q.2 at u
  rwa [← t] at u

include h in
private theorem covers (g : Plan) (x y : Point) (d : x ≠ y) :
    ∃ p, mate b c g p x = y := by
  let f : Port → {z : Point // z ≠ x} :=
    fun p => ⟨mate b c g p x,(matched _ _ _).1⟩
  have inj : Function.Injective f := fun _ _ e => separate h g x (congrArg Subtype.val e)
  have surj := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simp [Ne,Fintype.card_subtype_compl,Point,Port,Block]⟩).2
  obtain ⟨p,hp⟩ := surj ⟨y,d.symm⟩
  exact ⟨p,congrArg Subtype.val hp⟩

noncomputable def palette (g : Plan) : Factorization Point Port where
  colour x y := if e : x ≠ y then (covers h g x y e).choose else (0,0)
  symm := by
    intro x y
    by_cases e : x = y
    · subst x
      rfl
    rw [dite_eq_left e,dite_eq_left (Ne.symm e)]
    apply separate h g x
    rw [(covers h g x y e).choose_spec]
    have w (p : Port) : mate b c g p (mate b c g p y) = y := (matched _ _ _).2
    exact ((congrArg (mate b c g _) (covers h g y x (Ne.symm e)).choose_spec.symm).trans
      (w _)).symm
  mate := mate b c g
  ne p x := (matched _ _ _).1
  edge p x y e := by
    rw [dite_eq_left e]
    exact ⟨fun u => u ▸ (covers h g x y e).choose_spec,
      fun u => separate h g x ((covers h g x y e).choose_spec.trans u.symm)⟩

theorem root (g : Plan) (p : Port) :
    (palette h g).mate p none = some (get (point b c p.1) p.2,p.2) := rfl

theorem distinct : Function.Injective (mate b c) := by
  intro g f e
  funext t d
  apply Equiv.ext
  intro j
  let v := point b c t
  let k : Radius := ⟨d.val+1,by omega⟩
  let x : Point := some (t+⟨d.val+1,by omega⟩,0)
  have res : radius v x = k := by
    have all : ∀ (a : Block) (i : Fin 5),
        min ((a + ⟨i.val+1,by omega⟩) - a).val (11-((a + ⟨i.val+1,by omega⟩) - a).val) =
          i.val+1 := by decide +kernel
    exact Fin.ext (all t d)
  have n : k ≠ 0 := fun a => by
    have z := congrArg Fin.val a
    simp [k] at z
  have eq := same_layer v v (select g (t,j) (radius v x)) (select f (t,j) (radius v x)) x
    (congrFun (congrFun e (t,j)) x)
  have index : (⟨(k.val-1)%5,Nat.mod_lt _ (by decide)⟩ : Fin 5) = d :=
    Fin.ext (by simp [k])
  simpa only [select,res,choose,ite_eq_right n,index] using eq

theorem count : Fintype.card Plan = 6^55 := by
  simp only [Plan,Block,Layer,Fintype.card_fun,Fintype.card_perm,Fintype.card_fin]
  decide +kernel

end WildExchange.Sectors.Rows
