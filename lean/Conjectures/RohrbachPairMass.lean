import Conjectures.RohrbachBasis

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


variable {α : Type} [Fintype α] {J : Finset ℕ}

theorem disjoint_count (f : α → ℤ) (P : α → Prop)
    (h : ∀ i ∈ J, ∀ x, f x = i → P x) :
    ∑ i ∈ J, num (fun x => f x = (i:ℤ)) ≤ num P := by
  simp only [num_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  by_cases hc : ∃ i ∈ J, f x = i
  · obtain ⟨i,hi,hx⟩ := hc
    rw [sum_eq_single_of_mem i hi (fun j _ hj => by
      have hn : f x ≠ (j:ℤ) := by omega
      simp [Postage.Place.bit,hn])]
    simp [Postage.Place.bit,hx,h i hi _ hx]
  rw [sum_eq_zero (s:=J) (fun j hj => show Postage.Place.bit (f x = j) = 0 from
    ite_eq_right (fun he => hc ⟨j,hj,he⟩))]
  exact Nat.zero_le _

def pairSum (A : Finset ℤ) (p : A × A) := p.1.val + p.2.val

def twice (A : Finset ℤ) (a : A) := a.val + a.val

theorem two_or_diag (ha : BasisAt n A) (hi : i ≤ n) :
    2 ≤ num (fun p => pairSum A p = i) + num (fun a => twice A a = i) := by
  obtain ⟨x,hx,y,hy,he⟩ := ha.2 i hi
  let p : A × A := (⟨x,hx⟩,⟨y,hy⟩)
  have hp : p ∈ hits (fun p => pairSum A p = i) := mem_hits.mpr he
  by_cases hxy : x = y
  · have hd : p.1 ∈ hits (fun a => twice A a = i) :=
      mem_hits.mpr (show x+x=(i:ℤ) by omega)
    exact Nat.add_le_add (show 1 ≤ num (fun p => pairSum A p = i) from card_pos.mpr ⟨_,hp⟩)
      (show 1 ≤ num (fun a => twice A a = i) from card_pos.mpr ⟨_,hd⟩)
  have hn : p ≠ p.swap := fun e => hxy (congrArg (fun z : A × A => z.1.val) e)
  have hs : p.swap ∈ hits (fun p => pairSum A p = i) :=
    mem_hits.mpr (show y+x=(i:ℤ) by omega)
  have ht := card_le_card (show {p,p.swap} ⊆ hits (fun p => pairSum A p = i) by
    exact insert_subset hp (singleton_subset_iff.mpr hs))
  rw [card_pair hn] at ht
  exact ht.trans (Nat.le_add_right _ _)

/-- The loss from the diagonal is at most the size of the basis. -/
theorem pair_count (ha : BasisAt n A) (P : A × A → Prop)
    (hj : ∀ i ∈ J, i ≤ n) (hp : ∀ i ∈ J, ∀ p, pairSum A p = i → P p) :
    2*J.card ≤ num P + A.card := by
  have hl := sum_le_sum fun i hi => two_or_diag ha (hj i hi)
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib] at hl
  apply hl.trans
  refine add_le_add (disjoint_count _ _ hp) ?_
  have hd := (disjoint_count (J:=J) (twice A) (fun _ => True)
    (fun _ _ _ _ => trivial)).trans (num_upper _)
  simpa using hd

end
end Rohrbach
