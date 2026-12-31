import WildDensitySelect
import WildSectorInvolution

/-!
# Constructing the examples

Adapt the construction of WildSectorFamily. Here one uses the same
layer at every sector, and the competing columns come from the
three independent lists.
-/

namespace WildExchange.Double.Density.Shifts
open WildFour Cyclic Sectors
open Fin.CommRing

def mate (s : Plan) (p : Port) := partner p (shift s p)

private theorem matching (s : Plan) (p : Port) (x : Point) :
    mate s p x ≠ x ∧ mate s p (mate s p x) = x :=
  matched (Pairs.tab fun k => if k = p.2 then p.1 else if k = p.2+1 then 0 else shift s p)
    (fun _ => p.2) x

theorem recover (a : Port) (t : Block) :
    partner a t (some (0,a.2+1)) = some (t,a.2+2) := by
  revert a t
  decide +kernel

private theorem same (s : Plan) (x : Point) {a b : Port} (e : mate s a x = mate s b x) :
    a = b := by
  obtain ⟨u,i⟩ := a
  obtain ⟨v,j⟩ := b
  unfold mate partner at e
  have ij : i = j := same_layer _ _ _ _ _ e
  subst j
  refine Prod.ext ?_ rfl
  change u = v
  rcases x with _|⟨w,k⟩
  · simp [Pairs.basic] at e
    exact e
  by_cases eq : k = i
  · subst k
    have r : ∀ u v w, reflect u w = reflect v w → u = v := by decide +kernel
    simp only [Pairs.basic,ite_true,Pairs.at_tab] at e
    split_ifs at e with h t
    · exact h.symm.trans t
    exact r _ _ _ (congrArg Prod.fst (Option.some.inj e))
  apply separate s i
  have tri : k = i+1 ∧ 2*i-k = i+2 ∨ k = i+2 ∧ 2*i-k = i+1 :=
    (by decide : ∀ i k : Layer, k ≠ i →
      k = i+1 ∧ 2*i-k = i+2 ∨ k = i+2 ∧ 2*i-k = i+1) _ _ eq
  have neq : i+2 ≠ i ∧ i+2 ≠ i+1 ∧ i+1 ≠ i :=
    (by decide : ∀ j : Layer, j+2 ≠ j ∧ j+2 ≠ j+1 ∧ j+1 ≠ j) i
  simp only [Pairs.basic,eq,↓reduceIte,Pairs.at_tab] at e
  rcases tri with ⟨a,b⟩|⟨a,b⟩
  · rw [b] at e
    simpa [a,neq.1,neq.2.1,neq.2.2] using e
  rw [b] at e
  simpa [a,neq.1,neq.2.1,neq.2.2] using e

variable (s : Plan)

private theorem covers (x y : Point) (d : x ≠ y) : ∃ p, mate s p x = y := by
  let f : Port → {z : Point // z ≠ x} := fun p => ⟨mate s p x,(matching _ _ _).1⟩
  have inj : Function.Injective f := fun _ _ e => same s x (congrArg Subtype.val e)
  have surj := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simp [Ne,Fintype.card_subtype_compl,Point,Port,Block]⟩).2
  obtain ⟨p,hp⟩ := surj ⟨y,d.symm⟩
  exact ⟨p,congrArg Subtype.val hp⟩

noncomputable def palette : Factorization Point Port where
  colour x y := if e : x ≠ y then (covers s x y e).choose else (0,0)
  symm := by
    intro x y
    by_cases e : x = y
    · subst x
      rfl
    rw [dite_eq_left e,dite_eq_left (Ne.symm e)]
    apply same s x
    rw [(covers s x y e).choose_spec]
    exact ((congrArg (mate s _) (covers s y x (Ne.symm e)).choose_spec.symm).trans
      (matching _ _ _).2).symm
  mate := mate s
  ne p x := (matching _ _ _).1
  edge p x y e := by
    rw [dite_eq_left e]
    exact ⟨fun u => u ▸ (covers s x y e).choose_spec,
      fun u => same s x ((covers s x y e).choose_spec.trans u.symm)⟩

theorem rooted (p : Port) : (palette s).mate p none = some p := by
  simp [palette,mate,partner,Pairs.basic]

theorem admitted : allowed (palette s) :=
  fun c => ⟨c,shift s c,accepted s c,rfl⟩

theorem count : Fintype.card Plan = 41616 := by
  simp [Plan]

theorem distinct : Function.Injective mate := by
  intro s t e
  apply unique
  funext p
  have z := congrFun (congrFun e p) (some (0,p.2+1))
  unfold mate at z
  rw [recover,recover] at z
  exact congrArg Prod.fst (Option.some.inj z)

theorem recover_plan {p q : Plan} (r : Equiv.Perm Port)
    (e : ∀ c, (palette p).mate c = (palette q).mate (r c)) : p = q := by
  apply distinct
  funext c
  have eq : c = r c := by
    have t := congrFun (e c) none
    rw [rooted,rooted] at t
    exact Option.some.inj t
  exact (e c).trans (congrArg (palette q).mate eq.symm)

end WildExchange.Double.Density.Shifts
