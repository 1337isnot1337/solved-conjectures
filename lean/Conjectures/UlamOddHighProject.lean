import Conjectures.UlamOddCount

/-! Repeatedly choose a point from a link cover. Starting from S, at most (rh)^j extensions suffice to cover the edges through S. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real
variable {V : Type} [DecidableEq V] {n m d r j k i h b : ℕ} {A B J : System V}
  {S T I U : Finset V} {x : V} {t z : ℝ}

variable [Fintype V]

theorem project (a : Uniform r A) (le : S.card+j ≤ r)
    (no : ∀ i, S.card ≤ i → i < S.card+j → i ∉ sizes A r h) :
    ∃ P : System V, Uniform (S.card+j) P ∧ P.card ≤ (r*h)^j ∧
      ∀ e ∈ A, S ⊆ e → ∃ T ∈ P, S ⊆ T ∧ T ⊆ e := by
  induction j with
  | zero =>
    exact ⟨{S},by simp [Uniform],by simp,fun e _ he => ⟨S,mem_singleton_self _,Subset.rfl,he⟩⟩
  | succ j ih =>
    obtain ⟨P,p,cap,get⟩ := ih (by omega) (fun i l u => no i l (by omega))
    have step (T) (ht : T ∈ P) :
        ∃ C : Finset V, C.card ≤ r*h ∧ Disjoint C T ∧
          ∀ e ∈ A, T ⊆ e → ∃ x ∈ C, x ∈ e := by
      have eq := p T ht
      obtain ⟨C,l,sep,c⟩ := next_set a T (by omega) h (Nat.sub_le _ _)
      rw [ite_eq_right (no T.card (by omega) (by omega))] at l
      exact ⟨C,l,sep,c⟩
    choose! C good using step
    let R (T : Finset V) := (C T).image fun x => insert x T
    refine ⟨P.biUnion R,?_,?_,?_⟩
    · intro e he
      obtain ⟨T,ht,m⟩ := mem_biUnion.mp he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp m
      rw [card_insert_of_notMem (disjoint_left.mp (good _ ht).2.1 hx),p T ht,Nat.add_assoc]
    · refine card_biUnion_le.trans ((sum_le_sum
        (show ∀ T ∈ P, (R T).card ≤ r*h from fun _ ht =>
          card_image_le.trans (good _ ht).1)).trans ?_)
      rw [sum_const,smul_eq_mul,pow_succ]
      exact Nat.mul_le_mul_right _ cap
    · intro e he hs
      obtain ⟨T,ht,s,c⟩ := get e he hs
      obtain ⟨x,hx,u⟩ := (good T ht).2.2 e he c
      exact ⟨insert x T,mem_biUnion.mpr ⟨T,ht,mem_image_of_mem _ hx⟩,
        s.trans (subset_insert _ _),insert_subset u c⟩

theorem projection (a : Uniform r A) (le : S.card+j ≤ r)
    (no : ∀ i, S.card ≤ i → i < S.card+j → i ∉ sizes A r h) :
    ∃ P : System V, Uniform j P ∧ P.card ≤ (r*h)^j ∧
      ∀ e ∈ around A S, ∃ T ∈ P, T ⊆ e := by
  obtain ⟨P,u,l,get⟩ := project a le no
  refine ⟨around P S,?_,?_,?_⟩
  · simpa using u.around S
  · rw [around_card]
    exact (card_filter_le _ _).trans l
  intro e he
  obtain ⟨T,ht,s,k⟩ := get _ (mem_around.mp he).2 subset_union_right
  refine ⟨T \ S,mem_image.mpr ⟨T,mem_filter.mpr ⟨ht,s⟩,rfl⟩,?_⟩
  intro x hx
  obtain ⟨xT,xS⟩ := mem_sdiff.mp hx
  exact (mem_union.mp (k xT)).resolve_right xS

end
end Ulam.Odd.High
