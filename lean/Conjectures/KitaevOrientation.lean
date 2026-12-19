import Conjectures.KitaevCosts

/-! The orientation needed by the count-vector argument, from a representing word.
This is the forward direction of Halldórsson–Kitaev–Pyatkin, Theorem 3.
Prefix counts avoid choosing a first-occurrence order. -/

namespace KitaevTours

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w : List V}

/-- Every letter occurs, and every edge is characterized by alternation.
The input word need not have uniform multiplicities. -/
structure Represents (G : SimpleGraph V) (w : List V) : Prop where
  covers : ∀ v, v ∈ w
  edges : ∀ x y, x ≠ y → (Separated x y w ∧ Separated y x w ↔ G.Adj x y)

private def Ahead (w : List V) (x y : V) : Prop :=
  ∀ p q, w = p ++ q → p.count y ≤ p.count x

private theorem comparable {x y : V} (ha : Alternates x y w) :
    Ahead w x y ∨ Ahead w y x := by
  by_contra! hn
  unfold Ahead at hn
  push Not at hn
  obtain ⟨⟨p,q,hp,hx⟩,r,s,hr,hy⟩ := hn
  rcases List.append_eq_append_iff.mp (hp.symm.trans hr) with ⟨l,rfl,_⟩ | ⟨l,rfl,_⟩
  · have := ha p l s hr
    simp only [List.count_append] at hy
    omega
  · have := ha r l q hp
    simp only [List.count_append] at hx
    omega

namespace Represents
variable (hw : Represents G w)
include hw

omit hw in
private theorem reach {x y : V}
    (h : Relation.ReflTransGen (fun a b => G.Adj a b ∧ Ahead w a b) x y) :
    Ahead w x y := by
  induction h with
  | refl => exact fun _ _ _ => le_rfl
  | tail _ hz ih => exact fun p q he => (hz.2 p q he).trans (ih p q he)

private theorem edge {x y : V} (h : G.Adj x y) : Alternates x y w :=
  (alternates_iff h.ne).mpr ((hw.edges x y h.ne).mpr h)

def orientation : SemiTransitive G where
  arc x y := G.Adj x y ∧ Ahead w x y
  adj := by
    intro x y
    constructor
    · intro h
      exact (comparable (hw.edge h)).imp (fun a => ⟨h,a⟩) (fun a => ⟨h.symm,a⟩)
    · exact fun h => h.elim (fun a => a.1) (fun a => a.1.symm)
  antisymm := by
    intro x y hxy hyx
    by_contra hne
    obtain ⟨p,q,hp⟩ := List.append_of_mem (hw.covers x)
    have h₁ := reach hxy p _ hp
    have h₂ := reach hyx (p ++ [x]) q (by simp [hp])
    simp only [List.count_append,List.count_cons_self,List.count_cons_of_ne hne,
      List.count_nil] at h₂
    omega
  clique := by
    intro x u v y h hxu huv hvy hne
    have bound (p q : List V) (hp : w = p ++ q) :
        p.count v ≤ p.count u ∧ p.count u ≤ p.count v + 1 := by
      have a := reach hxu p q hp
      have b := reach hvy p q hp
      have c := hw.edge h [] p q hp
      exact ⟨reach huv p q hp, by omega⟩
    apply (hw.edges u v hne).mp
    apply (alternates_iff hne).mp
    intro p q r he
    have a := bound p (q ++ r) (by rw [he,List.append_assoc])
    have b := bound (p ++ q) r he
    simp only [List.count_append] at b
    omega

variable [Fintype V] [Nontrivial V]

theorem tour (u : V) (vs : List V) (unique : (u :: vs).Nodup)
    (cover : ∀ v, v ∈ u :: vs) :
    ∃ (k : ℕ) (out : List V), 0 < k ∧ k + (edgeSteps G u u vs + 1)/2 ≤ Fintype.card V ∧
      (∀ x, out.count x = k) ∧ Represents G out := by
  obtain ⟨k,out,hp,hb,hm,ha⟩ := hw.orientation.cyclic_bound u vs unique cover
  exact ⟨k,out,hp,hb,hm,fun x => List.count_pos_iff.mp (by rw [hm]; exact hp),ha⟩

theorem hamiltonian (u : V) (vs : List V) (unique : (u :: vs).Nodup)
    (cover : ∀ v, v ∈ u :: vs) (cycle : List.IsChain G.Adj (u :: (vs ++ [u]))) :
    ∃ (k : ℕ) (out : List V), 0 < k ∧ k ≤ Fintype.card V / 2 ∧
      (∀ x, out.count x = k) ∧ Represents G out := by
  obtain ⟨k,out,hp,hb,hm,ha⟩ := hw.orientation.hamiltonian_bound u vs unique cover cycle
  exact ⟨k,out,hp,hb,hm,fun x => List.count_pos_iff.mp (by rw [hm]; exact hp),ha⟩

end Represents
end KitaevTours
