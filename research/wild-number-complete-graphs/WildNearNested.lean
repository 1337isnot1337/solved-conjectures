import WildNearCommon

/-!
# The possible sizes of two nested maximum degree cuts

Split the neighbourhood N of a maximum degree vertex at a
maximum degree vertex of N. Its neighbours L form an independent
set. The remaining part B is also independent when e ≥ 359.
-/

namespace WildFour.Factorization.Rooted.Design.Tight.Near
open Finset

variable {C : Type*} [DecidableEq C] (G : Finset C → Prop) [DecidablePred G]
  {A B L N S : Finset C} {x y : C}

abbrev Regime (k l : ℕ) :=
  (k = 22 ∧ 11 ≤ l ∧ l ≤ 13) ∨ (23 ≤ k ∧ k ≤ 24 ∧ 12 ≤ l ∧ l ≤ 13)

set_option maxHeartbeats 1000000 in
private theorem rows : ∀ i : Fin 12, ∀ j : Fin 34,
    let k := 22+i.val
    let l := j.val
    let a := 33-k
    let b := k-l
    l ≤ k → 359 ≤ a*k+b*l → 718 ≤ 2*(a*k)+k*l →
      Regime k l ∧ a*k+b*l ≤ 363 := by decide +kernel

private theorem sizes (k l e : ℕ) (lo : 22 ≤ k) (hi : k ≤ 33) (sub : l ≤ k)
    (h : 359 ≤ e+(33-k)*k) (u : e ≤ (k-l)*l) (v : 2*e ≤ k*l) :
    Regime k l ∧ (33-k)*k+(k-l)*l ≤ 363 := by
  have row := rows ⟨k-22,by omega⟩ ⟨l,by omega⟩
  dsimp at row
  rw [show 22+(k-22) = k by omega] at row
  exact row sub (by omega) (by omega)

theorem nested (sz : S.card = 33) (free : Free G S 4) (many : 359 ≤ (edges G S).card)
    (mx : MaxAt G S x) (n : N = nbr G S x) (my : MaxAt G N y) (l : L = nbr G N y)
    (b : B = N \ L) :
    Regime N.card L.card ∧ (33-N.card)*N.card+B.card*L.card ≤ 363 ∧
    Blank G B ∧ Blank G L ∧ (edges G N).card = across G B L := by
  let A := S \ N
  have ns : N ⊆ S := n.symm ▸ filter_subset ..
  have ln : L ⊆ N := l.symm ▸ filter_subset ..
  have sep : Disjoint B L := b.symm ▸ sdiff_disjoint
  have eq : B ∪ L = N := by rw [b,sdiff_union_of_subset ln]
  have acard : A.card = 33-N.card := by rw [show A = S \ N by rfl,card_sdiff_of_subset ns,sz]
  have bcard : B.card = N.card-L.card := by rw [b,card_sdiff_of_subset ln]
  have hi := card_le_card ns
  rw [sz] at hi
  have h := (max_cut G (A := A) sdiff_disjoint (sdiff_union_of_subset ns) mx n).1
  have r := max_cut G sep eq my l
  rw [acard] at h
  have m := max_degree G mx
  have d := max_degree G my
  rw [sz,← n] at m
  rw [← l] at d
  have no : Free G N 3 := n.symm ▸ free_neighbours G mx.1 free
  have hl : Blank G L := l.symm ▸ blank_nbr G my.1 no
  have u : (edges G N).card ≤ B.card * L.card := by
    have w := r.1
    rw [blank_edges G hl] at w
    omega
  obtain ⟨rs,t⟩ := sizes N.card L.card (edges G N).card (by omega) hi (card_le_card ln)
    (by omega) (by rwa [← bcard]) d
  rw [← bcard] at t
  have hb : Blank G B := by
    intro a ha c hc ne e
    have common' := common G ha hc ne sep
    have r' := r.2
    rw [blank_edges G hl] at r'
    have val : 11 ≤ L.card := by unfold Regime at rs; omega
    have pos : 0 < (nbr G L a ∩ nbr G L c).card := by omega
    obtain ⟨w,hw⟩ := card_pos.mp pos
    obtain ⟨p,q⟩ := mem_inter.mp hw
    obtain ⟨wl,aw,wa⟩ := (mem_nbr G).mp p
    obtain ⟨_,cw,wc⟩ := (mem_nbr G).mp q
    have f := blank_nbr G (ln wl) no
    exact f a ((mem_nbr G).mpr ⟨(mem_sdiff.mp (b ▸ ha)).1,aw.symm,by rwa [pair_comm]⟩)
      c ((mem_nbr G).mpr ⟨(mem_sdiff.mp (b ▸ hc)).1,cw.symm,by rwa [pair_comm]⟩) ne e
  have sum := split_edges G sep
  rw [eq,blank_edges G hb,blank_edges G hl] at sum
  exact ⟨rs,t,hb,hl,by omega⟩

end WildFour.Factorization.Rooted.Design.Tight.Near
