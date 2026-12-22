import Conjectures.UlamMatching

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] {A M : System V} {p : Finset V}
    {s : ℕ}

theorem Triple.codegree_eq (t : Triple A) (hp : p.card = 2) :
    codegree A p = (univ.filter fun x => p ∈ link A x).card := by
  symm
  apply card_bij (fun x _ => insert x p)
  · intro x hx
    exact mem_filter.mpr ⟨(mem_link.mp (mem_filter.mp hx).2).2,subset_insert _ _⟩
  · intro x hx y _ eq
    have mem : x ∈ insert y p := eq ▸ mem_insert_self x p
    exact (mem_insert.mp mem).resolve_right (mem_link.mp (mem_filter.mp hx).2).1
  · intro e he
    obtain ⟨a,b⟩ := mem_filter.mp he
    have c : (e \ p).card = 1 := by rw [card_sdiff_of_subset b,t e a,hp]
    obtain ⟨x,hx⟩ := card_eq_one.mp c
    have free := (mem_sdiff.mp (show x ∈ e \ p by rw [hx]; exact mem_singleton_self _)).2
    have h : insert x p = e := by
      simpa only [hx,singleton_union] using sdiff_union_of_subset b
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,mem_link.mpr ⟨free,h.symm ▸ a⟩⟩,h⟩

theorem StarBound.charge (h : StarBound A s) (t : Triple A) (d : Matching M)
    (pairs : ∀ p ∈ M, p.card = 2) :
    ∑ p ∈ M, codegree A p ≤ Fintype.card V * s := by
  classical
  have bound (x : V) : (M.filter fun p => p ∈ link A x).card ≤ s :=
    h x _ (fun _ a => (mem_filter.mp a).2) (d.mono (filter_subset _ _))
  calc
    _ = ∑ p ∈ M, (univ.filter fun x => p ∈ link A x).card :=
      sum_congr rfl (fun p hp => t.codegree_eq (pairs p hp))
    _ = ∑ x, (M.filter fun p => p ∈ link A x).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _ : V, s := sum_le_sum fun x _ => bound x
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul]

theorem Triple.top_pair (t : Triple A) (ne : A.Nonempty) :
    ∃ p : Finset V, p.card = 2 ∧ 0 < codegree A p ∧
      ∀ q : Finset V, q.card = 2 → codegree A q ≤ codegree A p := by
  obtain ⟨e,he⟩ := ne
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by rw [t e he]; decide)
  have hx' : e.erase x ∈ powersetCard 2 univ :=
    mem_powersetCard.mpr ⟨subset_univ _,by rw [card_erase_of_mem hx,t e he]⟩
  obtain ⟨p,hp,top⟩ := exists_max_image _ (codegree A) ⟨_,hx'⟩
  refine ⟨p,(mem_powersetCard.mp hp).2,?_,fun q hq =>
    top q (mem_powersetCard.mpr ⟨subset_univ _,hq⟩)⟩
  exact lt_of_lt_of_le (card_pos.mpr ⟨e,mem_filter.mpr ⟨he,erase_subset _ _⟩⟩) (top _ hx')

end
end Ulam
