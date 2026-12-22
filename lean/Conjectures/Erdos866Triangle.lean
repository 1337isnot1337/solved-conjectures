import Conjectures.Erdos866Extend
import Conjectures.Erdos866Sparse

/-!
In a witness-free set of size at least n, sufficiently many even labels
force the set of halves to be triangle-free.
-/
namespace E866
open Finset
variable {A : Finset ℕ} {n : ℕ}

private theorem anchor (h : ¬ Witness A) (ha : A ⊆ Icc 1 (2*n)) (hc : n ≤ A.card)
    (ht : threshold ≤ (halves n A).card) :
    ∃ u ∈ halves n A, H (holes n A).card ≤ u ∧
      3 ≤ ((halves n A).filter (fun x => u + H (holes n A).card ≤ x)).card := by
  let E := halves n A
  let L := H (holes n A).card
  have het : 10 ≤ E.card := threshold_large.trans ht
  have hd : (holes n A).card ≤ E.card := by
    have := count ha
    unfold E
    omega
  have hl : L ≤ 10*E.card := by unfold L H; omega
  let S := E.filter fun x => L ≤ x
  have h1 : S.card + (E.filter (fun x => ¬ L ≤ x)).card = E.card :=
    card_filter_add_card_filter_not _
  have h2 : 4*(E.filter (fun x => ¬ L ≤ x)).card < E.card := by
    refine sparse h (filter_subset _ _) ht (fun x _ y hy => ?_)
    have := (mem_filter.mp hy).2
    change y < x + 10*E.card
    omega
  have hs : S.Nonempty := card_pos.mp (by omega)
  let u := S.min' hs
  have hu : u ∈ S := min'_mem S hs
  have hu' := mem_filter.mp hu
  refine ⟨u,hu'.1,hu'.2,?_⟩
  have h3 : 4*(S.filter (fun x => ¬ u + L ≤ x)).card < E.card := by
    have sub : S ⊆ E := filter_subset _ _
    refine sparse h ((filter_subset _ _).trans sub) ht (fun x hx y hy => ?_)
    have := (mem_filter.mp hy).2
    have hx' : u ≤ x := min'_le _ x (mem_filter.mp hx).1
    change y < x + 10*E.card
    omega
  have h4 := card_filter_add_card_filter_not (s:=S) (fun x => u+L ≤ x)
  have sub : S.filter (fun x => u+L ≤ x) ⊆ E.filter (fun x => u+L ≤ x) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
  exact (show 3 ≤ (S.filter (fun x => u+L ≤ x)).card by omega).trans (card_le_card sub)

theorem structure_theorem (ha : A ⊆ Icc 1 (2*n)) (hc : n ≤ A.card)
    (ht : threshold ≤ (halves n A).card) : ¬ Witness A ↔ Free (halves n A) := by
  refine ⟨fun h => ?_, free_avoids ha⟩
  obtain ⟨u,hu,hu0,ht'⟩ := anchor h ha hc ht
  obtain ⟨p,hp,q,hq,r,hr,hpq,hqr⟩ := triple ht'
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  have hq' := (mem_filter.mp hq).1
  have hr' := (mem_filter.mp hr).1
  have bound (b c : ℕ) (hb : b ∈ halves n A) (hc : c ∈ halves n A) (hpb : p < b)
      (hbc : b < c) : b ≤ n - (u+H (holes n A).card) := by
    have hc' := (mem_half.mp hc).2.1
    have hb' := (mem_half.mp hb).2.1
    by_contra! hh
    have he := extension h hp hb hc hu hpb hbc (by omega) hu0
    omega
  have hq0 := bound q r hq' hr' hpq hqr
  intro a ha b hb c hc hab hbc
  have hb0 : b ≤ n - (u+H (holes n A).card) := by
    rcases le_or_gt b q with hn|hn
    · exact hn.trans hq0
    exact bound b c hb hc (hpq.trans hn) hbc
  by_contra! htri
  have he := extension h ha hb hc hu hab hbc htri hu0
  have hc' := (mem_half.mp hc).2.1
  have hp0 := (mem_half.mp hp).2.1
  omega

end E866
