import WildTightSets

/-!
# Counting outside neighbours from a common ten-set

Only the geometric assertion about four pairwise tight colours enters as
a hypothesis. If two different ten-sets arise from overlapping cliques,
we count matching edges in their common six-set. This proves the
outside-neighbour bound directly from the ten-set assertion.
-/

namespace WildFour.Factorization.Rooted.Design.Tight
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  (F : Factorization V C)

/-- Four pairwise tight colours share a ten-set paired internally by each. -/
def TenRule : Prop :=
  ∀ K : Finset C, K.card = 4 → Clique (tight F) K →
    ∃ H : Finset V, H.card = 10 ∧ Stable F K H

/-- Ten-sets preserved by at least three colours of K. -/
private def candidate (K : Finset C) (J : Finset V) :=
  J.card = 10 ∧ ∃ L ⊆ K, L.card = 3 ∧ Stable F L J

variable {F} {K : Finset C} {H J X : Finset V}

private theorem represented (rule : TenRule F) (cl : Clique (tight F) K)
    {x : C} (hx : x ∈ outside (tight F) K) :
    ∃ J, candidate F K J ∧ ∀ y ∈ J, F.mate x y ∈ J := by
  obtain ⟨xk,n⟩ := mem_filter.mp hx
  obtain ⟨L,ls,size⟩ := exists_subset_card_eq n
  have sub : L ⊆ K := ls.trans (filter_subset ..)
  have card : (insert x L).card = 4 := by
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp xk).2 (sub h)),size]
  have good : Clique (tight F) (insert x L) := by
    intro y hy z hz ne
    rcases mem_insert.mp hy with rfl|yL <;> rcases mem_insert.mp hz with rfl|zL
    · exact (ne rfl).elim
    · exact (mem_filter.mp (ls zL)).2
    · rw [pair_comm]
      exact (mem_filter.mp (ls yL)).2
    · exact cl y (sub yL) z (sub zL) ne
  obtain ⟨J,ten,j⟩ := rule _ card good
  exact ⟨J,⟨ten,L,sub,size,j.restrict (subset_insert ..)⟩,j x (mem_insert_self ..)⟩

private theorem core (nv : Fintype.card V = 34)
    (ks : K.card = 4) (cl : Clique (tight F) K)
    (ten : H.card = 10) (h : Stable F K H) (cand : candidate F K J) (ne : J ≠ H) :
    ∃ L ⊆ K, L.card = 3 ∧ (H ∩ J).card = 6 ∧ Stable F L (H ∩ J) ∧
      ∀ W, candidate F K W → H ∩ J ⊆ W := by
  obtain ⟨size,L,sub,three,j⟩ := cand
  have cap : (H ∩ J).card ≤ 6 := by
    have pos : 0 < (H \ J).card := by
      by_contra! zero
      have incl : H ⊆ J := by
        intro x hx
        by_contra xj
        exact (Nat.not_lt.mpr zero) (card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,xj⟩⟩)
      exact ne (eq_of_subset_of_card_le incl (by omega)).symm
    have a := ((h.restrict sub).diff j).large pos
    have b := card_sdiff_add_card_inter H J
    omega
  have same (W) (cw : candidate F K W) : (H ∩ J).card = 6 ∧ H ∩ J ⊆ W := by
    obtain ⟨w10,M,mk,m3,m⟩ := cw
    have count := card_union_add_card_inter L M
    have upper := card_le_card (union_subset sub mk)
    obtain ⟨P,ps,p⟩ := exists_subset_card_eq (show 2 ≤ (L ∩ M).card by omega)
    have pl := ps.trans inter_subset_left
    have pm := ps.trans inter_subset_right
    have pk := pl.trans sub
    have full : tight F P := by
      obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp p
      exact cl x (pk (by simp)) y (pk (by simp)) xy
    have many := leftover_size nv p full
    have first := leftover_subset nv p full ten (h.restrict pk)
    have second := leftover_subset nv p full size (j.restrict pl)
    have eq := eq_of_subset_of_card_le (subset_inter first second) (by omega)
    rw [← eq]
    exact ⟨many,leftover_subset nv p full w10 (m.restrict pm)⟩
  exact ⟨L,sub,three,(same J ⟨size,L,sub,three,j⟩).1,(h.restrict sub).inter j,
    fun _ cw => (same _ cw).2⟩

omit [Fintype C] [Fintype V] [DecidableEq C] in
private theorem two (six : X.card = 6) (sub : X ⊆ J) (ten : J.card = 10)
    {c : C} (paired : ∀ x ∈ J, F.mate c x ∈ J) : 2 ≤ (F.ends X c).card := by
  have incl : (X \ F.ends X c).image (F.mate c) ⊆ J \ X := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨xX,no⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨paired _ (sub xX),fun mem => no (mem_filter.mpr ⟨xX,mem⟩)⟩
  have h := card_le_card incl
  have es : F.ends X c ⊆ X := filter_subset ..
  rw [card_image_of_injective _ (F.mate_inj c),card_sdiff_of_subset es,
    card_sdiff_of_subset sub] at h
  omega

omit [Fintype C] [Fintype V] in
private theorem count_six (A : Finset C) (six : X.card = 6)
    {L : Finset C} (sub : L ⊆ A) (size : L.card = 3) (st : Stable F L X)
    (low : ∀ c ∈ A, 2 ≤ (F.ends X c).card) : A.card ≤ 9 := by
  have row (x) (hx : x ∈ X) : (A.filter (fun c => F.mate c x ∈ X)).card ≤ 5 := by
    have incl : ((A.filter fun c => F.mate c x ∈ X).image (fun c => F.mate c x))
        ⊆ X.erase x := by
      intro y hy
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
      exact mem_erase.mpr ⟨F.ne c x,(mem_filter.mp hc).2⟩
    have h := card_le_card incl
    rw [card_image_of_injective _ (F.colour_mate_inj x),card_erase_of_mem hx,six] at h
    exact h
  have bottom (c) (hc : c ∈ A) :
      2 + (if c ∈ L then 4 else 0) ≤ (F.ends X c).card := by
    split
    next h => rw [ends,card_filter_eq_iff.mpr (st c h),six]
    next => exact low c hc
  have hi := sum_le_sum row
  have lo := sum_le_sum bottom
  rw [sum_const_nat (fun _ _ => rfl),six] at hi
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    sum_const_nat (fun _ _ => rfl),sum_const_nat (fun _ _ => rfl),size] at lo
  simp only [ends,card_filter] at lo hi
  rw [sum_comm] at hi
  omega

theorem sparse_of_ten (nv : Fintype.card V = 34) (rule : TenRule F) :
    Sparse (tight F) := by
  intro K ks cl
  obtain ⟨H,ten,h⟩ := rule K ks cl
  let D := outside (tight F) K
  have dis : Disjoint K D :=
    disjoint_left.mpr fun _ hk hd => (mem_sdiff.mp (mem_filter.mp hd).1).2 hk
  suffices h : (K ∪ D).card ≤ 9 by
    rw [card_union_of_disjoint dis,ks] at h
    change D.card ≤ 5
    omega
  by_cases diff : ∃ J, candidate F K J ∧ J ≠ H
  · obtain ⟨J,cand,ne⟩ := diff
    obtain ⟨L,lk,three,six,st,all⟩ := core nv ks cl ten h cand ne
    refine count_six _ six (lk.trans subset_union_left) three st ?_
    intro c hc
    rcases mem_union.mp hc with hk|hd
    · exact two six inter_subset_left ten (h c hk)
    · obtain ⟨W,cw,w⟩ := represented rule cl hd
      exact two six (all _ cw) cw.1 w
  · have holds : Stable F (K ∪ D) H := by
      intro c hc
      rcases mem_union.mp hc with hk|hd
      · exact h _ hk
      · obtain ⟨J,cand,j⟩ := represented rule cl hd
        have eq : J = H := by
          by_contra ne
          exact diff ⟨J,cand,ne⟩
        exact eq ▸ j
    have := holds.large (by omega)
    omega

theorem squares_of_ten (nv : Fintype.card V = 34) (rule : TenRule F) :
    (edges (tight F) univ).card ≤ 363 ∧ allSquares F ≤ 3531 :=
  tight_squares F nv (sparse_of_ten nv rule)

end WildFour.Factorization.Rooted.Design.Tight
