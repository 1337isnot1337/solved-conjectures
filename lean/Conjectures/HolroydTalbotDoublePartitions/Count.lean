import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Conjectures.HolroydTalbotDoublePartitions.Compress
import Conjectures.HolroydTalbotDoublePartitions.Trace

/-!
# Grouping admissible sets by their outside portion
-/

set_option linter.unusedSectionVars false

namespace HolroydTalbotDoublePartitions

open Finset

namespace DP

variable {V ι κ : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] (D : DP V ι κ)

/-- The blocks met by a set. -/
def bl (A : Finset V) : Finset ι := A.image fun v => D.blk (D.c v)

open Classical in
/-- Admissible `l`-sets outside the first parts meeting exactly the blocks in `H`. -/
noncomputable def outs (H : Finset ι) (l : ℕ) : Finset (Finset V) :=
  univ.filter fun U => D.Adm U ∧ (∀ v ∈ U, v ∉ D.O) ∧ U.card = l ∧ D.bl U = H

theorem mem_outs {H : Finset ι} {l : ℕ} {U : Finset V} :
    U ∈ D.outs H l ↔ D.Adm U ∧ (∀ v ∈ U, v ∉ D.O) ∧ U.card = l ∧ D.bl U = H := by simp [outs]

/-- The vertices of first parts available outside the blocks in `H`. -/
def av (H : Finset ι) : Finset V := D.O.filter fun v => D.blk (D.c v) ∉ H

theorem mem_av {H : Finset ι} {v : V} : v ∈ D.av H ↔ v ∈ D.O ∧ D.blk (D.c v) ∉ H := by simp [av]

theorem av_subset (H : Finset ι) : D.av H ⊆ D.O := filter_subset _ _

open Classical in
/-- Admissible `k`-sets with a prescribed property of the trace on the first parts. -/
noncomputable def admQ (Q : Finset V → Prop) (k : ℕ) : Finset (Finset V) :=
  univ.filter fun A => D.Adm A ∧ A.card = k ∧ Q (A ∩ D.O)

theorem mem_admQ {Q : Finset V → Prop} {k : ℕ} {A : Finset V} :
    A ∈ D.admQ Q k ↔ D.Adm A ∧ A.card = k ∧ Q (A ∩ D.O) := by simp [admQ]

theorem card_admQ (Q : Finset V → Prop) (k : ℕ) :
    (D.admQ Q k).card = ∑ H : Finset ι, ∑ t ∈ range (k + 1),
      (D.outs H (k - t)).card * trc Q (D.av H) t := by
  classical
  rw [← sum_product (s := (univ : Finset (Finset ι))) (t := range (k + 1))
    (f := fun q => (D.outs q.1 (k - q.2)).card * trc Q (D.av q.1) q.2)]
  rw [card_eq_sum_card_fiberwise (f := fun A => (D.bl (A \ D.O), (A ∩ D.O).card))
    (t := (univ : Finset (Finset ι)) ×ˢ range (k + 1))]
  · refine sum_congr rfl fun q hq => ?_
    obtain ⟨H, t⟩ := q
    have ht : t ≤ k := Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 hq).2)
    unfold trc
    rw [← card_product]
    refine card_bij (fun A _ => (A \ D.O, A ∩ D.O)) ?_ ?_ ?_
    · intro A hA
      obtain ⟨h1, h2⟩ := mem_filter.1 hA
      obtain ⟨a, b, c⟩ := D.mem_admQ.1 h1
      simp only [Prod.mk.injEq] at h2
      have h3 := card_sdiff_add_card_inter A D.O
      refine mem_product.2 ⟨D.mem_outs.2 ⟨a.mono sdiff_subset, fun v hv => (mem_sdiff.1 hv).2,
        by dsimp only; omega, h2.1⟩, mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, h2.2⟩, c⟩⟩
      intro v hv
      obtain ⟨hv1, hv2⟩ := mem_inter.1 hv
      refine D.mem_av.2 ⟨hv2, fun hvH => ?_⟩
      rw [← h2.1] at hvH
      obtain ⟨u, hu, huv⟩ := mem_image.1 hvH
      obtain ⟨hu1, hu2⟩ := mem_sdiff.1 hu
      apply hu2
      rw [D.mem_O, huv, a u hu1 v hv1 huv]
      exact D.mem_O.1 hv2
    · intro A _ B _ h
      simp only [Prod.mk.injEq] at h
      rw [← sdiff_union_inter A D.O, h.1, h.2, sdiff_union_inter]
    · rintro ⟨U, T⟩ h
      obtain ⟨h1, h2⟩ := mem_product.1 h
      obtain ⟨a, b, c, d⟩ := D.mem_outs.1 h1
      obtain ⟨h3, h4⟩ := mem_filter.1 h2
      obtain ⟨h5, h6⟩ := mem_powersetCard.1 h3
      dsimp only at a b c d h4 h5 h6
      have hTO : T ⊆ D.O := h5.trans (D.av_subset H)
      have hUO : Disjoint U D.O := disjoint_left.2 b
      have e1 : (U ∪ T) \ D.O = U := by
        rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 hTO, union_empty,
          sdiff_eq_self_of_disjoint hUO]
      have e2 : (U ∪ T) ∩ D.O = T := by
        rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hUO, empty_union,
          inter_eq_left.2 hTO]
      have hUT : ∀ u ∈ U, ∀ v ∈ T, D.blk (D.c u) ≠ D.blk (D.c v) := by
        intro u hu v hv huv
        exact (D.mem_av.1 (h5 hv)).2 (huv ▸ d ▸ mem_image_of_mem _ hu)
      refine ⟨U ∪ T, mem_filter.2 ⟨D.mem_admQ.2 ⟨?_, ?_, by rw [e2]; exact h4⟩, ?_⟩, ?_⟩
      · intro u hu v hv huv
        rcases mem_union.1 hu with hu | hu <;> rcases mem_union.1 hv with hv | hv
        · exact a u hu v hv huv
        · exact absurd huv (hUT u hu v hv)
        · exact absurd huv.symm (hUT v hv u hu)
        · exact D.adm_O u (hTO hu) v (hTO hv) huv
      · rw [card_union_of_disjoint (disjoint_of_subset_right hTO hUO), c, h6]; omega
      · rw [e1, e2, d, h6]
      · rw [e1, e2]
  · intro A hA
    obtain ⟨a, b, c⟩ := D.mem_admQ.1 (mem_coe.1 hA)
    refine mem_coe.2 (mem_product.2 ⟨mem_univ _, mem_range.2 ?_⟩)
    have := card_le_card (inter_subset_left (s₁ := A) (s₂ := D.O))
    dsimp only; omega

/-- A full star counts `cc` on every available set containing its centre. -/
theorem trc_mem (S : Finset V) (x : V) (t : ℕ) :
    (trc (fun T => x ∈ T) S t : ℝ) = if x ∈ S then cc S.card t else 0 := by
  have hdec : trc (fun T => x ∈ T) S t = ((S.powersetCard t).filter (x ∈ ·)).card := by
    unfold trc; congr
  rw [hdec]
  unfold cc
  split_ifs with h1 h2
  · subst h2; simp
  · have := card_supersets S {x} (by simpa using h1) t (by rw [card_singleton]; omega)
    simp only [singleton_subset_iff, card_singleton] at this
    norm_cast
  · rw [Nat.cast_eq_zero, card_eq_zero]
    refine eq_empty_of_forall_notMem fun T hT => ?_
    obtain ⟨h2, h3⟩ := mem_filter.1 hT
    exact h1 ((mem_powersetCard.1 h2).1 h3)

/-- Every transversal choice of parts has at least `m` vertices. -/
def Wide (m : ℕ) : Prop :=
  ∀ g : ι → κ, (∀ i, D.blk (g i) = i) → m ≤ ∑ i, (D.part (g i)).card

theorem card_av (H : Finset ι) : (D.av H).card = ∑ i ∈ Hᶜ, (D.part (D.top i)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun v => D.blk (D.c v)) (t := Hᶜ)]
  · refine sum_congr rfl fun i hi => ?_
    congr 1
    ext v
    rw [mem_filter, D.mem_av, D.mem_O, D.mem_part]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; rw [h1, h2]
    · intro h
      have : D.blk (D.c v) = i := by rw [h, D.blk_top]
      refine ⟨⟨by rw [this, h], ?_⟩, this⟩
      rw [this]; exact mem_compl.1 hi
  · intro v hv
    exact mem_coe.2 (mem_compl.2 (D.mem_av.1 (mem_coe.1 hv)).2)

theorem av_empty : D.av ∅ = D.O := by ext v; simp [mem_av]

theorem card_O : D.O.card = ∑ i, (D.part (D.top i)).card := by
  rw [← av_empty, card_av, compl_empty]

variable {D}

/-- Short outside sets have many extensions with the same available set. -/
theorem outs_extension {m : ℕ} (hw : D.Wide m) (H : Finset ι) (l : ℕ)
    (hl : (D.av H).card + l < m) :
    ((m - (D.av H).card - l : ℕ) : ℝ) * (D.outs H l).card ≤ (l + 1) * (D.outs H (l + 1)).card := by
  classical
  have key : (D.outs H l).card * (m - (D.av H).card - l) ≤ (D.outs H (l + 1)).card * (l + 1) := by
    refine card_mul_le_card_mul (fun U U' : Finset V => U ⊆ U') ?_ ?_
    · intro U hU
      obtain ⟨a, b, c, d⟩ := D.mem_outs.1 hU
      -- the parts used by `U`
      have hg : ∀ i, ∃ j, D.blk j = i ∧ ((i ∈ H → ∃ u ∈ U, D.c u = j) ∧ (i ∉ H → j = D.top i)) := by
        intro i
        by_cases hi : i ∈ H
        · rw [← d] at hi
          obtain ⟨u, hu, hui⟩ := mem_image.1 hi
          exact ⟨D.c u, hui, fun _ => ⟨u, hu, rfl⟩, fun h => absurd (d ▸ hi) h⟩
        · exact ⟨D.top i, D.blk_top i, fun h => absurd h hi, fun _ => rfl⟩
      choose g g1 g2 g3 using hg
      have hsum := hw g g1
      rw [← sum_add_sum_compl H, sum_congr rfl (fun i hi => by rw [g3 i (mem_compl.1 hi)] :
        ∀ i ∈ Hᶜ, (D.part (g i)).card = (D.part (D.top i)).card), ← card_av] at hsum
      let M : Finset V := H.biUnion fun i => D.part (g i)
      have hM : M.card = ∑ i ∈ H, (D.part (g i)).card := by
        refine card_biUnion fun i _ i' _ hii => ?_
        refine disjoint_left.2 ?_
        intro v hv hv'
        apply hii
        rw [← g1 i, ← g1 i', ← D.mem_part.1 hv, ← D.mem_part.1 hv']
      have hMU : m - (D.av H).card - l ≤ (M \ U).card := by
        have := le_card_sdiff U M
        omega
      refine hMU.trans ?_
      refine card_le_card_of_injOn (fun v => insert v U) ?_ ?_
      · intro v hv
        obtain ⟨hv1, hv2⟩ := mem_sdiff.1 (mem_coe.1 hv)
        obtain ⟨i, hi, hvi⟩ := mem_biUnion.1 hv1
        obtain ⟨u, hu, hui⟩ := g2 i hi
        have hcv : D.c v = D.c u := by rw [hui, D.mem_part.1 hvi]
        refine mem_coe.2 (mem_filter.2 ⟨D.mem_outs.2 ⟨?_, ?_, ?_, ?_⟩, subset_insert _ _⟩)
        · change D.Adm (insert v U)
          intro x hx y hy hxy
          rcases mem_insert.1 hx with hx' | hx' <;> rcases mem_insert.1 hy with hy' | hy'
          · rw [hx', hy']
          · rw [hx', hcv] at hxy ⊢; exact a u hu y hy' hxy
          · rw [hy', hcv] at hxy ⊢; exact a x hx' u hu hxy
          · exact a x hx' y hy' hxy
        · intro x hx
          rcases mem_insert.1 hx with rfl | hx
          · intro h
            rw [D.mem_O, hcv, ← D.mem_O] at h
            exact b u hu h
          · exact b x hx
        · rw [card_insert_of_notMem hv2, c]
        · rw [← d]
          unfold bl
          rw [image_insert, insert_eq_of_mem]
          rw [hcv]; exact mem_image_of_mem _ hu
      · intro v hv v' hv' h
        have h1 := (mem_sdiff.1 (mem_coe.1 hv)).2
        have h2 : v ∈ insert v' U := by
          have h3 : insert v U = insert v' U := h
          rw [← h3]; exact mem_insert_self _ _
        exact (mem_insert.1 h2).resolve_right h1
    · intro U' hU'
      obtain ⟨-, -, c', -⟩ := D.mem_outs.1 hU'
      have : (U'.powersetCard l).card = l + 1 := by
        rw [card_powersetCard, c', Nat.choose_succ_self_right]
      rw [← this]
      refine card_le_card fun U hU => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hU
      exact mem_powersetCard.2 ⟨h2, (D.mem_outs.1 h1).2.2.1⟩
  have : ((D.outs H l).card : ℝ) * ((m - (D.av H).card - l : ℕ) : ℝ) ≤
      (D.outs H (l + 1)).card * ((l + 1 : ℕ) : ℝ) := by exact_mod_cast key
  push_cast at this ⊢
  linarith

/-- The empty outside set is alone in its group. -/
theorem card_outs_empty (l : ℕ) : (D.outs ∅ l).card = if l = 0 then 1 else 0 := by
  classical
  split_ifs with h
  · rw [card_eq_one]
    refine ⟨∅, ?_⟩
    ext U
    rw [D.mem_outs, mem_singleton]
    constructor
    · rintro ⟨-, -, h1, -⟩; rw [h] at h1; exact card_eq_zero.1 h1
    · rintro rfl; exact ⟨fun u hu => absurd hu (notMem_empty _), by simp, by simp [h], by simp [bl]⟩
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro U hU
    obtain ⟨-, -, h1, h2⟩ := D.mem_outs.1 hU
    unfold bl at h2
    rw [image_eq_empty] at h2
    rw [h2] at h1; exact h h1.symm

theorem card_outs_zero {H : Finset ι} (hH : H.Nonempty) : (D.outs H 0).card = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro U hU
  obtain ⟨-, -, h1, h2⟩ := D.mem_outs.1 hU
  rw [card_eq_zero.1 h1] at h2
  simp only [bl, image_empty] at h2
  exact hH.ne_empty h2.symm

/-- When the parts in block `i` have equal sizes, the group of block `i` has binomial counts. -/
theorem card_outs_single (i : ι)
    (hsz : ∀ j, D.blk j = i → (D.part j).card = (D.part (D.top i)).card) :
    ∃ N : ℕ, 0 < N ∧ ∀ l, 0 < l →
      (D.outs {i} l).card = N * (D.part (D.top i)).card.choose l := by
  classical
  refine ⟨(univ.filter fun j => D.blk j = i ∧ j ≠ D.top i).card, ?_, fun l hl => ?_⟩
  · obtain ⟨j, hj⟩ := D.two i
    exact card_pos.2 ⟨j, by simpa using hj⟩
  · have : D.outs {i} l = (univ.filter fun j => D.blk j = i ∧ j ≠ D.top i).biUnion
        fun j => (D.part j).powersetCard l := by
      ext U
      rw [D.mem_outs, mem_biUnion]
      constructor
      · rintro ⟨a, b, c, d⟩
        obtain ⟨u, hu⟩ := card_pos.1 (c ▸ hl : 0 < U.card)
        have hb : ∀ v ∈ U, D.blk (D.c v) = i := fun v hv => by
          have : D.blk (D.c v) ∈ D.bl U := mem_image_of_mem _ hv
          rw [d] at this; exact mem_singleton.1 this
        refine ⟨D.c u, mem_filter.2 ⟨mem_univ _, hb u hu, fun h => b u hu ?_⟩,
          mem_powersetCard.2 ⟨fun v hv => D.mem_part.2 (a v hv u hu ?_), c⟩⟩
        · rw [D.mem_O, hb u hu, h]
        · rw [hb v hv, hb u hu]
      · rintro ⟨j, hj, hU⟩
        obtain ⟨-, hj1, hj2⟩ := mem_filter.1 hj
        obtain ⟨h1, h2⟩ := mem_powersetCard.1 hU
        have hc : ∀ v ∈ U, D.c v = j := fun v hv => D.mem_part.1 (h1 hv)
        refine ⟨fun u hu v hv _ => by rw [hc u hu, hc v hv], fun v hv h => hj2 ?_, h2, ?_⟩
        · rw [D.mem_O, hc v hv, hj1] at h; exact h
        · obtain ⟨u, hu⟩ := card_pos.1 (h2 ▸ hl : 0 < U.card)
          ext i'
          rw [mem_singleton]
          constructor
          · intro h
            obtain ⟨v, hv, rfl⟩ := mem_image.1 h
            rw [hc v hv, hj1]
          · rintro rfl
            exact mem_image.2 ⟨u, hu, by rw [hc u hu, hj1]⟩
    rw [this, card_biUnion, sum_const_nat]
    · intro j hj
      rw [card_powersetCard, hsz j (mem_filter.1 hj).2.1]
    · intro j _ j' _ hjj
      refine disjoint_left.2 ?_
      intro U hU hU'
      obtain ⟨h1, h2⟩ := mem_powersetCard.1 hU
      obtain ⟨h1', -⟩ := mem_powersetCard.1 hU'
      obtain ⟨u, hu⟩ := card_pos.1 (h2 ▸ hl : 0 < U.card)
      exact hjj ((D.mem_part.1 (h1 hu)).symm.trans (D.mem_part.1 (h1' hu)))

end DP

end HolroydTalbotDoublePartitions
