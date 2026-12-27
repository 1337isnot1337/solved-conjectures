import Conjectures.ErdosMoserBilevelSubgraphs.Basic

/-!
# The descending construction (Section 3)

A state is a finite set `β` of blocks `(S, N)`: `S` is the small side (its vertices are the
roots) and `N` what remains of the large side.  `exists_descent` runs the stages
`t = T, T-1, …, t0` to exhaustion and records the common-neighbour property that the
exhaustion of each stage leaves behind.
-/

namespace ErdosMoserBilevelSubgraphs

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

abbrev Blocks (V : Type*) := Finset (Finset V × Finset V)

noncomputable def roots (β : Blocks V) : Finset V := β.biUnion Prod.fst
noncomputable def used (β : Blocks V) : Finset V := β.biUnion Prod.snd
/-- Vertices outside the reserve which lie in no block. -/
noncomputable def unused (Res : Finset V) (β : Blocks V) : Finset V :=
  univ \ (Res ∪ roots β ∪ used β)
/-- Vertices outside the reserve which are not roots. -/
noncomputable def elig (Res : Finset V) (β : Blocks V) : Finset V := univ \ (Res ∪ roots β)
/-- The class of label `i`: unused vertices for `i = 0`, large sides of blocks with `i`
roots otherwise. -/
noncomputable def cls (Res : Finset V) (β : Blocks V) (i : ℕ) : Finset V :=
  if i = 0 then unused Res β else (β.filter fun b => b.1.card = i).biUnion Prod.snd
/-- Unused vertices together with all classes of label at most `i`. -/
noncomputable def below (Res : Finset V) (β : Blocks V) (i : ℕ) : Finset V :=
  unused Res β ∪ (β.filter fun b => b.1.card ≤ i).biUnion Prod.snd
/-- The number of edges of the blocks. -/
def total (β : Blocks V) : ℕ := ∑ b ∈ β, b.1.card * b.2.card

/-- The blocks are complete bipartite graphs with disjoint vertex sets avoiding the reserve,
with `s` to `T` roots and at most `L` further vertices each. -/
structure Packing (G : SimpleGraph V) (Res : Finset V) (L T s : ℕ) (β : Blocks V) : Prop where
  low : ∀ b ∈ β, s ≤ b.1.card
  high : ∀ b ∈ β, b.1.card ≤ T
  size : ∀ b ∈ β, b.2.card ≤ L
  adj : ∀ b ∈ β, ∀ u ∈ b.1, ∀ v ∈ b.2, G.Adj u v
  res1 : ∀ b ∈ β, Disjoint b.1 Res
  res2 : ∀ b ∈ β, Disjoint b.2 Res
  disj : ∀ b ∈ β, ∀ c ∈ β, b ≠ c → Disjoint b.1 c.1 ∧ Disjoint b.2 c.2
  sep : Disjoint (roots β) (used β)

/-- A packing together with the lower bound on its number of edges in terms of its roots. -/
structure Valid (G : SimpleGraph V) (Res : Finset V) (L T s : ℕ) (β : Blocks V) : Prop
    extends Packing G Res L T s β where
  count : (L - T) * (roots β).card ≤ total β

/-- Every `(i+1)`-set of non-roots has fewer than `L` common neighbours below label `i`. -/
def Sparse (G : SimpleGraph V) (Res : Finset V) (L : ℕ) (β : Blocks V) (i : ℕ) : Prop :=
  ∀ S ⊆ elig Res β, S.card = i + 1 →
    ((below Res β i).filter fun a => ∀ s ∈ S, G.Adj a s).card < L

variable {G : SimpleGraph V} {Res : Finset V} {L T s : ℕ} {β : Blocks V}

private theorem step (hs : 1 ≤ s) (hsT : s ≤ T) (hTL : T < L) (h : Valid G Res L T s β)
    {S N : Finset V} (hS : S ⊆ elig Res β) (hSc : S.card = s) (hN : N ⊆ unused Res β)
    (hNc : N.card = L) (hadj : ∀ u ∈ S, ∀ v ∈ N, G.Adj u v) :
    ∃ β' : Blocks V, Valid G Res L T s β' ∧ (unused Res β').card < (unused Res β).card ∧
      ∀ i, s ≤ i → Sparse G Res L β i → Sparse G Res L β' i := by
  classical
  let f : Finset V × Finset V → Finset V × Finset V := fun b => (b.1, b.2 \ S)
  let β' : Blocks V := insert (S, N) (β.image f)
  have hSroot : Disjoint S (roots β) := by
    rw [Finset.disjoint_left]
    intro x hx hr
    have := hS hx
    simp [elig, hr] at this
  have hSres : Disjoint S Res := by
    rw [Finset.disjoint_left]
    intro x hx hr
    have := hS hx
    simp [elig, hr] at this
  have hNres : Disjoint N Res := by
    rw [Finset.disjoint_left]
    intro x hx hr
    have := hN hx
    simp [unused, hr] at this
  have hNroot : Disjoint N (roots β) := by
    rw [Finset.disjoint_left]
    intro x hx hr
    have := hN hx
    simp [unused, hr] at this
  have hNused : Disjoint N (used β) := by
    rw [Finset.disjoint_left]
    intro x hx hr
    have := hN hx
    simp [unused, hr] at this
  have hSN : Disjoint S N := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact G.irrefl (hadj x hx x hx')
  have hroots : roots β' = S ∪ roots β := by
    simp only [roots, β', biUnion_insert, image_biUnion, f]
  have hused : used β' = N ∪ (used β \ S) := by
    ext x
    simp only [used, β', biUnion_insert, image_biUnion, f, mem_union, mem_biUnion, mem_sdiff]
    constructor
    · rintro (h | ⟨b, hb, hx, hxS⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨b, hb, hx⟩, hxS⟩
    · rintro (h | ⟨⟨b, hb, hx⟩, hxS⟩)
      · exact Or.inl h
      · exact Or.inr ⟨b, hb, hx, hxS⟩
  have hmem : ∀ c ∈ β', c = (S, N) ∨ ∃ b ∈ β, c = (b.1, b.2 \ S) := by
    intro c hc
    rcases mem_insert.1 hc with rfl | hc
    · exact Or.inl rfl
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 hc
      exact Or.inr ⟨b, hb, rfl⟩
  have hsub1 : ∀ b ∈ β, b.1 ⊆ roots β := fun b hb => subset_biUnion_of_mem Prod.fst hb
  have hsub2 : ∀ b ∈ β, b.2 ⊆ used β := fun b hb => subset_biUnion_of_mem Prod.snd hb
  have hne : ∀ b ∈ β, b.1.Nonempty := fun b hb =>
    card_pos.1 (by have := h.low b hb; omega)
  have hinj : Set.InjOn f β := by
    intro b hb c hc hbc
    by_contra hcon
    have h1 := (h.disj b hb c hc hcon).1
    have h2 : b.1 = c.1 := by simpa [f] using congrArg Prod.fst hbc
    rw [h2, disjoint_self_iff_empty] at h1
    exact (hne c hc).ne_empty h1
  have hnew : (S, N) ∉ β.image f := by
    intro hc
    obtain ⟨b, hb, hbc⟩ := mem_image.1 hc
    have h2 : b.1 = S := by simpa [f] using congrArg Prod.fst hbc
    obtain ⟨x, hx⟩ := hne b hb
    exact Finset.disjoint_left.1 hSroot (h2 ▸ hx) (hsub1 b hb hx)
  have htot : total β' = S.card * N.card + ∑ b ∈ β, b.1.card * (b.2 \ S).card := by
    unfold total
    simp only [β']
    rw [sum_insert hnew, sum_image hinj]
  have hcount : (L - T) * (roots β').card ≤ total β' := by
    have h1 : total β ≤ (∑ b ∈ β, b.1.card * (b.2 \ S).card) + T * S.card := by
      have h2 : ∑ b ∈ β, (b.2 ∩ S).card ≤ S.card := by
        rw [← card_biUnion]
        · exact card_le_card (biUnion_subset.2 fun _ _ => inter_subset_right)
        · intro b hb c hc hbc
          exact (h.disj b hb c hc hbc).2.mono inter_subset_left inter_subset_left
      calc total β
          ≤ ∑ b ∈ β, (b.1.card * (b.2 \ S).card + T * (b.2 ∩ S).card) := by
            refine sum_le_sum fun b hb => ?_
            rw [← card_sdiff_add_card_inter b.2 S, mul_add]
            exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (h.high b hb)) _
        _ = (∑ b ∈ β, b.1.card * (b.2 \ S).card) + T * ∑ b ∈ β, (b.2 ∩ S).card := by
            rw [sum_add_distrib, mul_sum]
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _
    have h3 : (roots β').card = S.card + (roots β).card := by
      rw [hroots, card_union_of_disjoint hSroot]
    rw [h3, htot, hNc, mul_add]
    have h4 := h.count
    have h5 : (L - T) * S.card + T * S.card = S.card * L := by
      rw [← add_mul, Nat.sub_add_cancel hTL.le, mul_comm]
    omega
  have hv : Valid G Res L T s β' := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hcount⟩
    · intro c hc
      rcases hmem c hc with rfl | ⟨b, hb, rfl⟩
      · exact hSc.ge
      · exact h.low b hb
    · intro c hc
      rcases hmem c hc with rfl | ⟨b, hb, rfl⟩
      · exact hSc.le.trans hsT
      · exact h.high b hb
    · intro c hc
      rcases hmem c hc with rfl | ⟨b, hb, rfl⟩
      · exact hNc.le
      · exact (card_le_card sdiff_subset).trans (h.size b hb)
    · intro c hc
      rcases hmem c hc with rfl | ⟨b, hb, rfl⟩
      · exact hadj
      · exact fun u hu v hv => h.adj b hb u hu v (sdiff_subset hv)
    · intro c hc
      rcases hmem c hc with rfl | ⟨b, hb, rfl⟩
      · exact hSres
      · exact h.res1 b hb
    · intro c hc
      rcases hmem c hc with rfl | ⟨b, hb, rfl⟩
      · exact hNres
      · exact (h.res2 b hb).mono_left sdiff_subset
    · intro c hc d hd hcd
      rcases hmem c hc with rfl | ⟨b, hb, rfl⟩ <;> rcases hmem d hd with rfl | ⟨b', hb', rfl⟩
      · exact absurd rfl hcd
      · exact ⟨hSroot.mono_right (hsub1 b' hb'),
          hNused.mono_right (sdiff_subset.trans (hsub2 b' hb'))⟩
      · exact ⟨(hSroot.mono_right (hsub1 b hb)).symm,
          (hNused.mono_right (sdiff_subset.trans (hsub2 b hb))).symm⟩
      · have hbb : b ≠ b' := fun e => hcd (by rw [e])
        exact ⟨(h.disj b hb b' hb' hbb).1,
          (h.disj b hb b' hb' hbb).2.mono sdiff_subset sdiff_subset⟩
    · rw [hroots, hused, disjoint_union_left, disjoint_union_right, disjoint_union_right]
      exact ⟨⟨hSN, disjoint_sdiff⟩, hNroot.symm, h.sep.mono_right sdiff_subset⟩
  have hun : unused Res β' ⊆ unused Res β \ N := by
    intro x hx
    simp only [unused, mem_sdiff, mem_union, mem_univ, true_and, hroots, hused] at hx ⊢
    tauto
  have hbelow : ∀ i, s ≤ i → below Res β' i ⊆ below Res β i := by
    intro i hi x hx
    rcases mem_union.1 hx with hx | hx
    · exact mem_union_left _ (mem_sdiff.1 (hun hx)).1
    · obtain ⟨c, hc, hxc⟩ := mem_biUnion.1 hx
      rw [mem_filter] at hc
      rcases hmem c hc.1 with rfl | ⟨b, hb, rfl⟩
      · exact mem_union_left _ (hN hxc)
      · exact mem_union_right _ (mem_biUnion.2
          ⟨b, mem_filter.2 ⟨hb, hc.2⟩, sdiff_subset hxc⟩)
  have helig : elig Res β' ⊆ elig Res β := by
    refine sdiff_subset_sdiff Subset.rfl (union_subset_union Subset.rfl ?_)
    rw [hroots]; exact subset_union_right
  refine ⟨β', hv, ?_, ?_⟩
  · have h1 := card_le_card hun
    rw [card_sdiff_of_subset hN, hNc] at h1
    have h2 := card_le_card hN
    omega
  · intro i hi hsp S' hS' hc
    refine lt_of_le_of_lt (card_le_card (filter_subset_filter _ (hbelow i hi))) ?_
    exact hsp S' (hS'.trans helig) hc

/-- Run one stage to exhaustion. -/
private theorem stage (hs : 1 ≤ s) (hsT : s ≤ T) (hTL : T < L) (h : Valid G Res L T s β) :
    ∃ β' : Blocks V, Valid G Res L T s β' ∧
      (∀ i, s ≤ i → Sparse G Res L β i → Sparse G Res L β' i) ∧
      Sparse G Res L β' (s - 1) := by
  induction hn : (unused Res β).card using Nat.strong_induction_on generalizing β with
  | _ n ih =>
    by_cases hex : ∃ S N : Finset V, S ⊆ elig Res β ∧ S.card = s ∧ N ⊆ unused Res β ∧
        N.card = L ∧ ∀ u ∈ S, ∀ v ∈ N, G.Adj u v
    · obtain ⟨S, N, hS, hSc, hN, hNc, hadj⟩ := hex
      obtain ⟨β1, hv1, hlt, hp1⟩ := step hs hsT hTL h hS hSc hN hNc hadj
      obtain ⟨β', hv', hp', hq⟩ := ih _ (hn ▸ hlt) hv1 rfl
      exact ⟨β', hv', fun i hi hsp => hp' i hi (hp1 i hi hsp), hq⟩
    · refine ⟨β, h, fun _ _ h => h, fun S hS hc => ?_⟩
      by_contra hcon
      push Not at hcon
      have hbel : below Res β (s - 1) = unused Res β := by
        have : β.filter (fun b => b.1.card ≤ s - 1) = ∅ :=
          filter_eq_empty_iff.2 fun b hb => by
            have := h.low b hb
            omega
        simp [below, this]
      rw [hbel] at hcon
      obtain ⟨N, hN, hNc⟩ := exists_subset_card_eq hcon
      refine hex ⟨S, N, hS, by omega, hN.trans (filter_subset _ _), hNc, fun u hu v hv => ?_⟩
      exact ((mem_filter.1 (hN hv)).2 u hu).symm

/-- The descending construction through the stages `T, …, t0`. -/
theorem exists_descent (G : SimpleGraph V) (Res : Finset V) (L T t0 : ℕ) (ht0 : 1 ≤ t0)
    (htT : t0 ≤ T) (hTL : T < L) :
    ∃ β : Blocks V, Valid G Res L T t0 β ∧
      ∀ i, t0 - 1 ≤ i → i < T → Sparse G Res L β i := by
  have key : ∀ k, k ≤ T + 1 - t0 → ∃ β : Blocks V, Valid G Res L T (T + 1 - k) β ∧
      ∀ i, T - k ≤ i → i < T → Sparse G Res L β i := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨∅, ⟨⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp,
        by simp [roots, used]⟩, by simp [roots, total]⟩, fun i h1 h2 => ?_⟩
      omega
    | succ k ih =>
      intro hk
      obtain ⟨β, hv, hsp⟩ := ih (by omega)
      have hv' : Valid G Res L T (T - k) β :=
        { hv with low := fun b hb => le_trans (by omega) (hv.low b hb) }
      obtain ⟨β', hv'', hp, hq⟩ := stage (s := T - k) (by omega) (by omega) hTL hv'
      have e : T + 1 - (k + 1) = T - k := by omega
      refine ⟨β', e ▸ hv'', fun i h1 h2 => ?_⟩
      by_cases hi : T - k ≤ i
      · exact hp i hi (hsp i hi h2)
      · have : i = T - k - 1 := by omega
        exact this ▸ hq
  obtain ⟨β, hv, hsp⟩ := key (T + 1 - t0) le_rfl
  have e : T + 1 - (T + 1 - t0) = t0 := by omega
  rw [e] at hv
  exact ⟨β, hv, fun i h1 h2 => hsp i (by omega) h2⟩

/-! ### Consequences of validity -/

variable {t0 : ℕ}

theorem cls_subset_elig (h : Packing G Res L T t0 β) (i : ℕ) : cls Res β i ⊆ elig Res β := by
  intro x hx
  unfold cls at hx
  split at hx
  · simp only [unused, elig, mem_sdiff, mem_union] at hx ⊢
    tauto
  · obtain ⟨b, hb, hxb⟩ := mem_biUnion.1 hx
    rw [mem_filter] at hb
    simp only [elig, mem_sdiff, mem_univ, true_and, mem_union, not_or]
    refine ⟨Finset.disjoint_left.1 (h.res2 b hb.1) hxb, fun hr => ?_⟩
    exact Finset.disjoint_left.1 h.sep hr (mem_biUnion.2 ⟨b, hb.1, hxb⟩)

theorem cls_subset_below {i k : ℕ} (hik : i ≤ k) : cls Res β i ⊆ below Res β k := by
  intro x hx
  unfold cls at hx
  split at hx
  · exact mem_union_left _ hx
  · obtain ⟨b, hb, hxb⟩ := mem_biUnion.1 hx
    rw [mem_filter] at hb
    exact mem_union_right _ (mem_biUnion.2 ⟨b, mem_filter.2 ⟨hb.1, by omega⟩, hxb⟩)

theorem disjoint_cls (h : Packing G Res L T t0 β) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (cls Res β i) (cls Res β j) := by
  have key : ∀ i j : ℕ, i ≠ 0 → j ≠ 0 → i ≠ j →
      Disjoint (cls Res β i) (cls Res β j) := by
    intro i j hi hj hij
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [cls, ite_eq_right hi, ite_eq_right hj, mem_biUnion, mem_filter] at hx hx'
    obtain ⟨b, ⟨hb, hbc⟩, hxb⟩ := hx
    obtain ⟨c, ⟨hc, hcc⟩, hxc⟩ := hx'
    have hbc' : b ≠ c := fun e => hij (by rw [← hbc, ← hcc, e])
    exact Finset.disjoint_left.1 (h.disj b hb c hc hbc').2 hxb hxc
  have key0 : ∀ j : ℕ, j ≠ 0 → Disjoint (cls Res β 0) (cls Res β j) := by
    intro j hj
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [cls, ite_eq_right hj, mem_biUnion, mem_filter, ite_true] at hx hx'
    obtain ⟨c, ⟨hc, -⟩, hxc⟩ := hx'
    have : x ∈ used β := mem_biUnion.2 ⟨c, hc, hxc⟩
    simp [unused, this] at hx
  rcases eq_or_ne i 0 with rfl | hi
  · exact key0 j hij.symm
  rcases eq_or_ne j 0 with rfl | hj
  · exact (key0 i hij).symm
  exact key i j hi hj hij

/-- Outside the reserve and the roots, the vertices are split into the classes. -/
theorem biUnion_cls (h : Packing G Res L T t0 β) (ht0 : 1 ≤ t0) :
    (range (T + 1)).biUnion (cls Res β) = elig Res β := by
  refine Subset.antisymm (biUnion_subset.2 fun i _ => cls_subset_elig h i) fun x hx => ?_
  rw [mem_biUnion]
  by_cases hu : x ∈ used β
  · obtain ⟨b, hb, hxb⟩ := mem_biUnion.1 hu
    have h1 := h.low b hb
    have h2 := h.high b hb
    refine ⟨b.1.card, mem_range.2 (by omega), ?_⟩
    rw [cls, ite_eq_right (by omega)]
    exact mem_biUnion.2 ⟨b, mem_filter.2 ⟨hb, rfl⟩, hxb⟩
  · refine ⟨0, mem_range.2 (by omega), ?_⟩
    simp only [elig, mem_sdiff, mem_union, mem_univ, true_and] at hx
    simp only [cls, ite_true, unused, mem_sdiff, mem_union, mem_univ, true_and]
    tauto

theorem total_eq_sum_cls (h : Packing G Res L T t0 β) (ht0 : 1 ≤ t0) :
    total β = ∑ i ∈ range (T + 1), i * (cls Res β i).card := by
  have h1 : ∀ i ∈ range (T + 1), i * (cls Res β i).card
      = ∑ b ∈ β.filter (fun b => b.1.card = i), b.1.card * b.2.card := by
    intro i _
    rcases eq_or_ne i 0 with rfl | hi
    · have : β.filter (fun b => b.1.card = 0) = ∅ :=
        filter_eq_empty_iff.2 fun b hb => by have := h.low b hb; omega
      rw [this]; simp
    rw [cls, ite_eq_right hi, card_biUnion, mul_sum]
    · exact sum_congr rfl fun b hb => by rw [(mem_filter.1 hb).2]
    · intro b hb c hc hbc
      exact (h.disj b (mem_filter.1 hb).1 c (mem_filter.1 hc).1 hbc).2
  rw [sum_congr rfl h1]
  exact (sum_fiberwise_of_maps_to
    (fun b hb => mem_range.2 (Nat.lt_succ_of_le (h.high b hb))) _).symm

omit [Fintype V] in
/-- The pairwise disjointness of the two sides of the blocks. -/
theorem Packing.pairwise_disjoint (h : Packing G Res L T t0 β) :
    ∀ b ∈ β, ∀ c ∈ β, b ≠ c → Disjoint (b.1 ∪ b.2) (c.1 ∪ c.2) := by
  intro b hb c hc hbc
  have h1 : ∀ b ∈ β, b.1 ⊆ roots β := fun b hb => subset_biUnion_of_mem Prod.fst hb
  have h2 : ∀ b ∈ β, b.2 ⊆ used β := fun b hb => subset_biUnion_of_mem Prod.snd hb
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
  exact ⟨⟨(h.disj b hb c hc hbc).1, h.sep.mono (h1 b hb) (h2 c hc)⟩,
    h.sep.symm.mono (h2 b hb) (h1 c hc), (h.disj b hb c hc hbc).2⟩

omit [Fintype V] in
/-- With a reserved star of `T L` edges every size up to the total of the blocks occurs. -/
theorem hasBilevelSize_of_le_total (h : Packing G Res L T t0 β) {x : V} {Y : Finset V}
    (hRes : Res = insert x Y) (hY : T * L ≤ Y.card) (hxY : ∀ y ∈ Y, G.Adj x y)
    {k : ℕ} (hk : k ≤ total β) : HasBilevelSize G k := by
  refine hasBilevelSize_of_le_family G β Prod.fst Prod.snd {x} Y h.adj h.pairwise_disjoint
    (by simp) (by simpa using hxY) ?_ (by simp) ?_ (hk.trans (Nat.le_add_right _ _))
  · intro b hb
    rw [← insert_eq, ← hRes, disjoint_union_left]
    exact ⟨h.res1 b hb, h.res2 b hb⟩
  · intro b hb
    exact Or.inl (le_trans (Nat.mul_le_mul (h.high b hb) (h.size b hb)) (by omega))

/-- The density bound (2) for a set below label `i` against a set of non-roots. -/
theorem adjCount_le_of_sparse {i : ℕ} (hsp : Sparse G Res L β i) {A B : Finset V}
    (hA : A ⊆ below Res β i) (hB : B ⊆ elig Res β) (hAne : A.Nonempty) (hBc : i + 1 ≤ B.card) :
    (adjCount G A B : ℝ) ≤
      (((L : ℝ) / A.card) ^ (((i : ℝ) + 1)⁻¹) + (i : ℝ) / B.card) * (A.card * B.card) := by
  have := adjCount_le_sampling G A B (i + 1) L (by omega) hBc hAne (fun S hS hc => by
    refine Nat.cast_le.2 (le_of_lt (lt_of_le_of_lt (card_le_card ?_) (hsp S (hS.trans hB) hc)))
    intro a ha
    simp only [mem_filter] at ha ⊢
    exact ⟨hA ha.1, ha.2⟩)
  push_cast at this
  simpa using this

end ErdosMoserBilevelSubgraphs
