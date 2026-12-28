import Conjectures.ErdosMoserBilevelSubgraphs.Density
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Theorem 4: the deterministic construction

The class-update procedure of Section 8 as computable functions on `Fin N`: the mean test, the
choice of a `t`-set by conditional expectations, and the update of the blocks.  Proved here:
the number of updates is at most `T N / (L - T²)`, and the final blocks form a packing whose
classes satisfy the density bound.  `Guarantee.lean` gives the number of edges.

Lean has no model of running time here: nothing below is a statement about bit complexity.
-/

namespace ErdosMoserBilevelSubgraphs

open Finset Real Filter
open scoped Topology

variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (Res : Finset (Fin N))
  (L T : ℕ)

/-! ### The procedure -/

/-- The class of label `i`, computably. -/
def classOf (β : Blocks (Fin N)) (i : ℕ) : Finset (Fin N) :=
  if i = 0 then univ \ (Res ∪ β.biUnion Prod.fst ∪ β.biUnion Prod.snd)
  else (β.filter fun b => b.1.card = i).biUnion Prod.snd

/-- The common neighbours of `S` in `A`. -/
def commonIn (S A : Finset (Fin N)) : Finset (Fin N) := A.filter fun a => ∀ s ∈ S, G.Adj a s

/-- The numerator of the mean number of common neighbours in `A` of a uniform `t`-subset of
`B` containing `S`. -/
def score (A B : Finset (Fin N)) (t : ℕ) (S : Finset (Fin N)) : ℕ :=
  ∑ a ∈ commonIn G S A, (((B \ S).filter (G.Adj a)).card).choose (t - S.card)

/-- Add to `S` the first vertex of `B` for which the mean is largest. -/
def pick (A B : Finset (Fin N)) (t : ℕ) (S : Finset (Fin N)) : Finset (Fin N) :=
  match ((B \ S).sort (· ≤ ·)).argmax fun w => score G A B t (insert w S) with
  | some w => insert w S
  | none => S

/-- The mean test for the pair of labels `ij`. -/
def test (β : Blocks (Fin N)) (ij : ℕ × ℕ) : Bool :=
  decide (ij.1 ≤ ij.2 ∧ ij.1 < T ∧ ij.1 + 1 ≤ (classOf Res β ij.2).card ∧
    L * (classOf Res β ij.2).card.choose (ij.1 + 1)
      ≤ score G (classOf Res β ij.1) (classOf Res β ij.2) (ij.1 + 1) ∅)

/-- The first pair of labels passing the test. -/
def findPair (β : Blocks (Fin N)) : Option (ℕ × ℕ) :=
  ((List.range (T + 1)).product (List.range (T + 1))).find? (test G Res L T β)

/-- The new block found for the labels `ij`. -/
def newBlock (β : Blocks (Fin N)) (ij : ℕ × ℕ) : Finset (Fin N) × Finset (Fin N) :=
  let S := (pick G (classOf Res β ij.1) (classOf Res β ij.2) (ij.1 + 1))^[ij.1 + 1] ∅
  (S, (((commonIn G S (classOf Res β ij.1)).sort (· ≤ ·)).take L).toFinset)

/-- Remove the selected vertices from the former large sides and add the new block. -/
def update (β : Blocks (Fin N)) (ij : ℕ × ℕ) : Blocks (Fin N) :=
  let p := newBlock G Res L β ij
  insert p (β.image fun b => (b.1, b.2 \ (p.1 ∪ p.2)))

/-- Repeat the update while some pair passes the test, at most `f` times. -/
def run : ℕ → Blocks (Fin N) → Blocks (Fin N)
  | 0, β => β
  | f + 1, β =>
    match findPair G Res L T β with
    | none => β
    | some ij => run f (update G Res L β ij)

/-- The blocks produced from the empty state. -/
def finalBlocks : Blocks (Fin N) := run G Res L T (T * N + 1) ∅

/-! ### The sets of Section 3, without reference to their decidability instances -/

theorem classOf_eq_cls (β : Blocks (Fin N)) (i : ℕ) : classOf Res β i = cls Res β i := by
  classical
  unfold classOf cls unused roots used
  split
  · ext x; simp
  · ext x; simp

theorem mem_roots {β : Blocks (Fin N)} {x : Fin N} : x ∈ roots β ↔ ∃ b ∈ β, x ∈ b.1 := by
  simp only [roots, Finset.mem_biUnion]

theorem mem_used {β : Blocks (Fin N)} {x : Fin N} : x ∈ used β ↔ ∃ b ∈ β, x ∈ b.2 := by
  simp only [used, Finset.mem_biUnion]

theorem mem_elig {β : Blocks (Fin N)} {x : Fin N} : x ∈ elig Res β ↔ x ∉ Res ∧ x ∉ roots β := by
  simp only [elig, Finset.mem_sdiff, Finset.mem_union, mem_univ, true_and, not_or]

/-- A vertex of a class of positive label lies on the large side of a block with that many
roots; a vertex of the class of label zero is unused. -/
theorem mem_cls {β : Blocks (Fin N)} {i : ℕ} {x : Fin N} (hx : x ∈ cls Res β i) :
    i = 0 ∧ x ∉ used β ∨ ∃ b ∈ β, b.1.card = i ∧ x ∈ b.2 := by
  classical
  rw [← classOf_eq_cls] at hx
  unfold classOf at hx
  split_ifs at hx with hi
  · refine Or.inl ⟨hi, fun h => (Finset.mem_sdiff.1 hx).2 (mem_union_right _ ?_)⟩
    exact mem_biUnion.2 (mem_used.1 h)
  · obtain ⟨b, hb, hxb⟩ := mem_biUnion.1 hx
    rw [mem_filter] at hb
    exact Or.inr ⟨b, hb.1, hb.2, hxb⟩

omit [DecidableRel G.Adj] in
theorem card_roots_le {β : Blocks (Fin N)} (h : Packing G Res L T 1 β) :
    (roots β).card ≤ T * β.card := by
  unfold roots
  refine (@card_biUnion_le _ _ (Classical.decEq _) β Prod.fst).trans ?_
  rw [mul_comm]
  exact sum_le_card_nsmul _ _ _ fun b hb => h.high b hb

/-! ### The choice of the `t`-set -/

/-- Averaging identity behind the method of conditional expectations. -/
theorem sum_score {A B S : Finset (Fin N)} {t : ℕ} (hS : S.card < t) :
    ∑ w ∈ B \ S, score G A B t (insert w S) = (t - S.card) * score G A B t S := by
  have h1 : ∀ w ∈ B \ S, score G A B t (insert w S)
      = ∑ a ∈ commonIn G S A, if G.Adj a w then
          (((B \ S).filter (G.Adj a)).card - 1).choose (t - S.card - 1) else 0 := by
    intro w hw
    rw [Finset.mem_sdiff] at hw
    have e1 : commonIn G (insert w S) A = (commonIn G S A).filter fun a => G.Adj a w := by
      ext a
      simp only [commonIn, mem_filter, forall_mem_insert]
      tauto
    unfold score
    rw [e1, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · have e2 : (B \ insert w S).filter (G.Adj a) = ((B \ S).filter (G.Adj a)).erase w := by
        ext x
        simp only [mem_filter, Finset.mem_sdiff, mem_insert, mem_erase]
        tauto
      rw [e2, card_erase_of_mem (mem_filter.2 ⟨mem_sdiff.2 hw, ha⟩),
        card_insert_of_notMem hw.2, Nat.sub_add_eq]
    · rfl
  rw [sum_congr rfl h1, sum_comm]
  unfold score
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  set d := ((B \ S).filter (G.Adj a)).card
  obtain ⟨k, hk⟩ : ∃ k, t - S.card = k + 1 := ⟨t - S.card - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · simp [hd]
  obtain ⟨e, he⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [he, Nat.add_sub_cancel, Nat.add_one_mul_choose_eq, mul_comm]

/-- One greedy choice keeps the mean at least `L`. -/
theorem pick_spec {A B S : Finset (Fin N)} {t : ℕ} (hS : S ⊆ B) (hSt : S.card < t)
    (htB : t ≤ B.card) (hsc : L * (B.card - S.card).choose (t - S.card) ≤ score G A B t S) :
    pick G A B t S ⊆ B ∧ (pick G A B t S).card = S.card + 1 ∧
      L * (B.card - (S.card + 1)).choose (t - (S.card + 1))
        ≤ score G A B t (pick G A B t S) := by
  have hne : (B \ S).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset hS]; omega
  unfold pick
  split
  swap
  · rename_i h
    rw [List.argmax_eq_none] at h
    obtain ⟨x, hx⟩ := hne
    rw [← mem_sort (· ≤ ·), h] at hx
    exact absurd hx List.not_mem_nil
  rename_i w hw
  have hwm : w ∈ B \ S := (mem_sort (· ≤ ·)).1 (List.argmax_mem hw)
  rw [Finset.mem_sdiff] at hwm
  refine ⟨insert_subset hwm.1 hS, card_insert_of_notMem hwm.2, ?_⟩
  have h1 : (t - S.card) * score G A B t S
      ≤ (B.card - S.card) * score G A B t (insert w S) := by
    rw [← sum_score G hSt, ← card_sdiff_of_subset hS, ← smul_eq_mul (#(B \ S))]
    refine sum_le_card_nsmul _ _ _ fun x hx => ?_
    exact List.le_of_mem_argmax (f := fun w => score G A B t (insert w S))
      ((mem_sort (· ≤ ·)).2 hx) hw
  obtain ⟨a, ha⟩ : ∃ a, B.card - S.card = a + 1 := ⟨B.card - S.card - 1, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, t - S.card = k + 1 := ⟨t - S.card - 1, by omega⟩
  have e1 : B.card - (S.card + 1) = a := by omega
  have e2 : t - (S.card + 1) = k := by omega
  rw [e1, e2]
  rw [ha, hk] at h1
  rw [ha, hk] at hsc
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos a)
  have h2 := (Nat.mul_le_mul_left (k + 1) hsc).trans h1
  have e3 : (a + 1) * (L * a.choose k) = (k + 1) * (L * (a + 1).choose (k + 1)) := by
    have := Nat.add_one_mul_choose_eq a k
    calc (a + 1) * (L * a.choose k) = L * ((a + 1) * a.choose k) := by ring
      _ = L * ((a + 1).choose (k + 1) * (k + 1)) := by rw [this]
      _ = _ := by ring
  rw [Nat.succ_eq_add_one, e3]
  exact h2

/-- The greedy choices end in a `t`-set with at least `L` common neighbours. -/
theorem tset_spec {A B : Finset (Fin N)} {t : ℕ} (htB : t ≤ B.card)
    (hsc : L * B.card.choose t ≤ score G A B t ∅) :
    (pick G A B t)^[t] ∅ ⊆ B ∧ ((pick G A B t)^[t] ∅).card = t ∧
      L ≤ (commonIn G ((pick G A B t)^[t] ∅) A).card := by
  have key : ∀ k ≤ t, (pick G A B t)^[k] ∅ ⊆ B ∧ ((pick G A B t)^[k] ∅).card = k ∧
      L * (B.card - k).choose (t - k) ≤ score G A B t ((pick G A B t)^[k] ∅) := by
    intro k
    induction k with
    | zero => intro _; simpa using hsc
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      have := pick_spec G L (A := A) h1 (by omega) htB (by rwa [h2])
      rwa [h2] at this
  obtain ⟨h1, h2, h3⟩ := key t le_rfl
  refine ⟨h1, h2, ?_⟩
  unfold score at h3
  simp only [h2, Nat.sub_self, Nat.choose_zero_right, mul_one, sum_const, smul_eq_mul] at h3
  exact h3

/-! ### The invariant and termination -/

/-- The invariant of the procedure: a packing whose number of edges grows by at least
`L - T²` with every block. -/
def Inv (β : Blocks (Fin N)) : Prop :=
  Packing G Res L T 1 β ∧ (L - T ^ 2) * β.card ≤ total β

theorem update_spec (hTL : T ^ 2 < L) {β : Blocks (Fin N)} (h : Inv G Res L T β) {i j : ℕ}
    (ht : test G Res L T β (i, j) = true) :
    Inv G Res L T (update G Res L β (i, j)) ∧ total β < total (update G Res L β (i, j)) := by
  classical
  obtain ⟨h, hcnt⟩ := h
  unfold test at ht
  simp only [decide_eq_true_eq] at ht
  obtain ⟨hij, hiT, hBc, hsc⟩ := ht
  obtain ⟨hSB, hSc, hcom⟩ := tset_spec G L hBc hsc
  unfold update
  set p := newBlock G Res L β (i, j) with hp
  obtain ⟨S, M⟩ := p
  have hS : S = (pick G (classOf Res β i) (classOf Res β j) (i + 1))^[i + 1] ∅ :=
    congrArg Prod.fst hp
  have hM : M = (((commonIn G S (classOf Res β i)).sort (· ≤ ·)).take L).toFinset := by
    rw [hS]; exact congrArg Prod.snd hp
  rw [← hS] at hSB hSc hcom
  clear hp hS
  have hMc : M.card = L := by
    rw [hM, List.toFinset_card_of_nodup ((sort_nodup _ _).sublist (List.take_sublist _ _)),
      List.length_take, length_sort, min_eq_left hcom]
  have hMsub : M ⊆ commonIn G S (classOf Res β i) := by
    intro x hx
    rw [hM, List.mem_toFinset] at hx
    exact (mem_sort (· ≤ ·)).1 (List.mem_of_mem_take hx)
  have hMA : M ⊆ cls Res β i := by
    rw [← classOf_eq_cls]; exact hMsub.trans (filter_subset _ _)
  have hSA : S ⊆ cls Res β j := by rwa [← classOf_eq_cls]
  have hadj : ∀ u ∈ S, ∀ v ∈ M, G.Adj u v := fun u hu v hv =>
    ((mem_filter.1 (hMsub hv)).2 u hu).symm
  have hSM : Disjoint S M := Finset.disjoint_left.2 fun x hx hx' => G.irrefl (hadj x hx x hx')
  have hSel : S ⊆ elig Res β := hSA.trans (cls_subset_elig h j)
  have hMel : M ⊆ elig Res β := hMA.trans (cls_subset_elig h i)
  have hel : ∀ x ∈ elig Res β, x ∉ Res ∧ x ∉ roots β := fun x hx => (mem_elig Res).1 hx
  have hSroot : Disjoint S (roots β) := Finset.disjoint_left.2 fun x hx => (hel x (hSel hx)).2
  have hMroot : Disjoint M (roots β) := Finset.disjoint_left.2 fun x hx => (hel x (hMel hx)).2
  have hSres : Disjoint S Res := Finset.disjoint_left.2 fun x hx => (hel x (hSel hx)).1
  have hMres : Disjoint M Res := Finset.disjoint_left.2 fun x hx => (hel x (hMel hx)).1
  set X := S ∪ M with hX
  let f : Finset (Fin N) × Finset (Fin N) → Finset (Fin N) × Finset (Fin N) :=
    fun b => (b.1, b.2 \ X)
  change Inv G Res L T (insert (S, M) (β.image f)) ∧ total β < total (insert (S, M) (β.image f))
  set β' : Blocks (Fin N) := insert (S, M) (β.image f) with hβ'
  have hsub1 : ∀ b ∈ β, b.1 ⊆ roots β := fun b hb x hx => mem_roots.2 ⟨b, hb, hx⟩
  have hsub2 : ∀ b ∈ β, b.2 ⊆ used β := fun b hb x hx => mem_used.2 ⟨b, hb, hx⟩
  have hne : ∀ b ∈ β, b.1.Nonempty := fun b hb =>
    card_pos.1 (by have := h.low b hb; omega)
  have hinj : Set.InjOn f β := by
    intro b hb c hc hbc
    by_contra hcon
    have h1 := (h.disj b hb c hc hcon).1
    have h2 : b.1 = c.1 := (Prod.mk.injEq _ _ _ _ ▸ hbc : _ ∧ _).1
    rw [h2, disjoint_self_iff_empty] at h1
    exact (hne c hc).ne_empty h1
  have hnew : (S, M) ∉ β.image f := by
    intro hc
    obtain ⟨b, hb, hbc⟩ := mem_image.1 hc
    have h2 : b.1 = S := congrArg Prod.fst hbc
    obtain ⟨x, hx⟩ := hne b hb
    exact Finset.disjoint_left.1 hSroot (h2 ▸ hx) (hsub1 b hb hx)
  have hmem : ∀ c ∈ β', c = (S, M) ∨ ∃ b ∈ β, c = (b.1, b.2 \ X) := by
    intro c hc
    rcases mem_insert.1 hc with rfl | hc
    · exact Or.inl rfl
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 hc
      exact Or.inr ⟨b, hb, rfl⟩
  have hroots : ∀ x ∈ roots β', x ∈ S ∨ x ∈ roots β := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := mem_roots.1 hx
    rcases hmem c hc with rfl | ⟨b, hb, rfl⟩
    · exact Or.inl hxc
    · exact Or.inr (hsub1 b hb hxc)
  have hused : ∀ x ∈ used β', x ∈ M ∨ x ∈ used β ∧ x ∉ X := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := mem_used.1 hx
    rcases hmem c hc with rfl | ⟨b, hb, rfl⟩
    · exact Or.inl hxc
    · rw [Finset.mem_sdiff] at hxc
      exact Or.inr ⟨hsub2 b hb hxc.1, hxc.2⟩
  -- the edges lost from a class of label `k`
  have hloss : ∀ (k : ℕ) (Q : Finset (Fin N)), Q ⊆ cls Res β k →
      ∑ b ∈ β, b.1.card * (b.2 ∩ Q).card ≤ k * Q.card := by
    intro k Q hQ
    have h1 : ∀ b ∈ β, b.1.card * (b.2 ∩ Q).card ≤ k * (b.2 ∩ Q).card := by
      intro b hb
      rcases (b.2 ∩ Q).eq_empty_or_nonempty with he | ⟨x, hx⟩
      · simp [he]
      rw [mem_inter] at hx
      rcases mem_cls Res (hQ hx.2) with ⟨-, hu⟩ | ⟨c, hc, hck, hxc⟩
      · exact absurd (hsub2 b hb hx.1) hu
      have : b = c := by
        by_contra hbc
        exact Finset.disjoint_left.1 (h.disj b hb c hc hbc).2 hx.1 hxc
      rw [this, hck]
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    refine Nat.mul_le_mul_left _ ?_
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.2 fun _ _ => inter_subset_right)
    · intro b hb c hc hbc
      exact (h.disj b hb c hc hbc).2.mono inter_subset_left inter_subset_left
  have htot : total β' = S.card * M.card + ∑ b ∈ β, b.1.card * (b.2 \ X).card := by
    unfold total
    rw [hβ', sum_insert hnew, sum_image hinj]
  have hgain : total β + (L - T ^ 2) ≤ total β' := by
    have h1 : total β ≤ (∑ b ∈ β, b.1.card * (b.2 \ X).card)
        + (∑ b ∈ β, b.1.card * (b.2 ∩ M).card) + ∑ b ∈ β, b.1.card * (b.2 ∩ S).card := by
      unfold total
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun b _ => ?_
      rw [← mul_add, ← mul_add]
      refine Nat.mul_le_mul_left _ ?_
      rw [← card_sdiff_add_card_inter b.2 X, add_assoc]
      refine Nat.add_le_add_left ?_ _
      rw [hX, inter_union_distrib_left, Nat.add_comm (#(b.2 ∩ M))]
      exact card_union_le _ _
    have h2 := hloss i M hMA
    have h3 := hloss j S hSA
    rw [hMc] at h2
    rw [hSc] at h3
    have h4 : j * (i + 1) ≤ T ^ 2 := by
      have hjT : j ≤ T := by
        obtain ⟨x, hx⟩ : S.Nonempty := card_pos.1 (by omega)
        rcases mem_cls Res (hSA hx) with ⟨hj0, -⟩ | ⟨c, hc, hcj, -⟩
        · omega
        exact hcj ▸ h.high c hc
      rw [sq]; exact Nat.mul_le_mul hjT (by omega)
    have h5 : (i + 1) * L = i * L + L := by ring
    rw [htot, hSc, hMc]
    omega
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, by omega⟩
  · intro c hc
    rcases hmem c hc with rfl | ⟨b, hb, rfl⟩
    · change 1 ≤ S.card
      omega
    · exact h.low b hb
  · intro c hc
    rcases hmem c hc with rfl | ⟨b, hb, rfl⟩
    · change S.card ≤ T
      omega
    · exact h.high b hb
  · intro c hc
    rcases hmem c hc with rfl | ⟨b, hb, rfl⟩
    · exact hMc.le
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
    · exact hMres
    · exact (h.res2 b hb).mono_left sdiff_subset
  · intro c hc d hd hcd
    have hS' : ∀ b ∈ β, Disjoint S b.1 := fun b hb => hSroot.mono_right (hsub1 b hb)
    have hM' : ∀ b : Finset (Fin N) × Finset (Fin N), Disjoint M (b.2 \ X) := fun b =>
      Finset.disjoint_left.2 fun x hx hx' =>
        (Finset.mem_sdiff.1 hx').2 (mem_union_right _ hx)
    rcases hmem c hc with rfl | ⟨b, hb, rfl⟩ <;> rcases hmem d hd with rfl | ⟨b', hb', rfl⟩
    · exact absurd rfl hcd
    · exact ⟨hS' b' hb', hM' b'⟩
    · exact ⟨(hS' b hb).symm, (hM' b).symm⟩
    · have hbb : b ≠ b' := fun e => hcd (by rw [e])
      exact ⟨(h.disj b hb b' hb' hbb).1,
        (h.disj b hb b' hb' hbb).2.mono sdiff_subset sdiff_subset⟩
  · rw [Finset.disjoint_left]
    intro x hxr hxu
    rcases hroots x hxr with hxS | hxR <;> rcases hused x hxu with hxM | ⟨hxU, hxX⟩
    · exact Finset.disjoint_left.1 hSM hxS hxM
    · exact hxX (mem_union_left _ hxS)
    · exact Finset.disjoint_left.1 hMroot hxM hxR
    · exact Finset.disjoint_left.1 h.sep hxR hxU
  · have hc : β'.card = β.card + 1 := by
      rw [hβ', card_insert_of_notMem hnew, card_image_of_injOn hinj]
    rw [hc, mul_add, mul_one]
    omega

omit [DecidableRel G.Adj] in
theorem total_le (β : Blocks (Fin N)) (h : Packing G Res L T 1 β) : total β ≤ T * N := by
  have h4 : ∑ i ∈ range (T + 1), (cls Res β i).card ≤ N := by
    rw [← card_biUnion (fun i _ j _ hij => disjoint_cls h hij)]
    exact (card_le_univ _).trans_eq (Fintype.card_fin N)
  rw [total_eq_sum_cls h le_rfl]
  refine le_trans (sum_le_sum fun i hi => Nat.mul_le_mul_right _
    (Nat.lt_succ_iff.1 (mem_range.1 hi))) ?_
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ h4

theorem run_spec (hTL : T ^ 2 < L) (f : ℕ) (β : Blocks (Fin N)) (h : Inv G Res L T β)
    (hf : T * N < total β + f) :
    Inv G Res L T (run G Res L T f β) ∧ findPair G Res L T (run G Res L T f β) = none := by
  induction f generalizing β with
  | zero =>
    have := total_le G Res L T β h.1
    omega
  | succ f ih =>
    rw [run]
    split
    · rename_i hn
      exact ⟨h, hn⟩
    · rename_i ij hs
      obtain ⟨i, j⟩ := ij
      have ht := List.find?_some hs
      obtain ⟨h1, h2⟩ := update_spec G Res L T hTL h ht
      exact ih _ h1 (by omega)

/-- The procedure terminates within its fuel: the final blocks form a packing, there are at
most `T N / (L - T²)` of them (one per update), and no pair passes the test. -/
theorem finalBlocks_spec (hTL : T ^ 2 < L) :
    Packing G Res L T 1 (finalBlocks G Res L T) ∧
      (L - T ^ 2) * (finalBlocks G Res L T).card ≤ T * N ∧
      ∀ i j, i ≤ j → i < T → i + 1 ≤ (cls Res (finalBlocks G Res L T) j).card →
        score G (cls Res (finalBlocks G Res L T) i) (cls Res (finalBlocks G Res L T) j) (i + 1) ∅
          < L * (cls Res (finalBlocks G Res L T) j).card.choose (i + 1) := by
  have h0 : Inv G Res L T ∅ := by
    refine ⟨⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp [roots, used]⟩, by simp [total]⟩
  obtain ⟨h1, h2⟩ := run_spec G Res L T hTL (T * N + 1) ∅ h0 (by omega)
  change Inv G Res L T (finalBlocks G Res L T) at h1
  change findPair G Res L T (finalBlocks G Res L T) = none at h2
  refine ⟨h1.1, h1.2.trans (total_le G Res L T _ h1.1), fun i j hij hiT hc => ?_⟩
  by_contra hcon
  push Not at hcon
  unfold findPair at h2
  rw [List.find?_eq_none] at h2
  have hjT : j ≤ T := by
    obtain ⟨x, hx⟩ := card_pos.1 (lt_of_lt_of_le (Nat.succ_pos i) hc)
    rcases mem_cls Res hx with ⟨hj0, -⟩ | ⟨c, hc', hcj, -⟩
    · omega
    exact hcj ▸ h1.1.high c hc'
  refine h2 (i, j) (List.mem_product.2 ⟨List.mem_range.2 (by omega),
    List.mem_range.2 (by omega)⟩) ?_
  unfold test
  rw [decide_eq_true_eq, classOf_eq_cls, classOf_eq_cls]
  exact ⟨hij, hiT, hc, hcon⟩

/-- At termination the density bound (2) holds for every relevant pair of classes. -/
theorem adjCount_le_finalBlocks (hTL : T ^ 2 < L) (i j : ℕ) (hij : i ≤ j) (hiT : i < T)
    (hne : (cls Res (finalBlocks G Res L T) i).Nonempty)
    (hc : i + 1 ≤ (cls Res (finalBlocks G Res L T) j).card) :
    (adjCount G (cls Res (finalBlocks G Res L T) i) (cls Res (finalBlocks G Res L T) j) : ℝ) ≤
      (((L : ℝ) / (cls Res (finalBlocks G Res L T) i).card) ^ (((i : ℝ) + 1)⁻¹)
          + (i : ℝ) / (cls Res (finalBlocks G Res L T) j).card)
        * ((cls Res (finalBlocks G Res L T) i).card
          * (cls Res (finalBlocks G Res L T) j).card) := by
  classical
  have h := (finalBlocks_spec G Res L T hTL).2.2 i j hij hiT hc
  set A := cls Res (finalBlocks G Res L T) i
  set B := cls Res (finalBlocks G Res L T) j
  have hsc : score G A B (i + 1) ∅ = ∑ a ∈ A, ((B.filter (G.Adj a)).card).choose (i + 1) := by
    simp [score, commonIn]
  rw [hsc] at h
  have := adjCount_le_sampling_mean G A B (i + 1) L (by omega) hc hne (by
    have h' : ∑ a ∈ A, ((B.filter (G.Adj a)).card).choose (i + 1)
        ≤ B.card.choose (i + 1) * L := by rw [mul_comm (B.card.choose (i + 1))]; exact h.le
    convert (Nat.cast_le (α := ℝ)).2 h' using 1
    · push_cast
      exact sum_congr rfl fun a _ => by congr
    · push_cast; rfl)
  push_cast at this
  simpa using this

/-! ### The parameters and the reserve -/

/-- `⌈√m⌉`, computably. -/
def ceilSqrt (m : ℕ) : ℕ := if m.sqrt * m.sqrt = m then m.sqrt else m.sqrt + 1

/-- The harmonic number `b = ⌈H_k⌉` of the choice of parameters. -/
def harmonicCeil (k : ℕ) : ℕ := ⌈harmonic k⌉₊

/-- A vertex with `q` neighbours, taken with `q` of them, when there is one. -/
def reserveStar (q : ℕ) : Finset (Fin N) :=
  match (List.finRange N).find? fun x => decide (q ≤ (univ.filter (G.Adj x)).card) with
  | some x => insert x (((univ.filter (G.Adj x)).sort (· ≤ ·)).take q).toFinset
  | none => ∅

theorem reserveStar_spec {q : ℕ} (h : ∃ x : Fin N, q ≤ (univ.filter (G.Adj x)).card) :
    ∃ (x : Fin N) (Y : Finset (Fin N)), reserveStar G q = insert x Y ∧ Y.card = q ∧
      ∀ y ∈ Y, G.Adj x y := by
  unfold reserveStar
  split
  swap
  · rename_i hn
    rw [List.find?_eq_none] at hn
    obtain ⟨x, hx⟩ := h
    exact absurd (by simpa using hx) (hn x (List.mem_finRange x))
  rename_i x hx
  have hq := List.find?_some hx
  rw [decide_eq_true_eq] at hq
  refine ⟨x, _, rfl, ?_, fun y hy => ?_⟩
  · rw [List.toFinset_card_of_nodup ((sort_nodup _ _).sublist (List.take_sublist _ _)),
      List.length_take, length_sort, min_eq_left hq]
  · rw [List.mem_toFinset] at hy
    have := (mem_sort (· ≤ ·)).1 (List.mem_of_mem_take hy)
    exact (mem_filter.1 this).2

theorem log_le_harmonicCeil {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : x ≤ k) :
    log x ≤ harmonicCeil k := by
  have h1 := log_add_one_le_harmonic k
  have h2 : (harmonic k : ℝ) ≤ harmonicCeil k := by
    have := Nat.le_ceil (harmonic k)
    exact_mod_cast this
  refine le_trans (log_le_log hx ?_) (h1.trans h2)
  push_cast
  linarith

theorem harmonicCeil_le {x : ℝ} (hx : 1 ≤ x) {k : ℕ} (hk0 : 1 ≤ k) (hk : (k : ℝ) ≤ x + 1) :
    (harmonicCeil k : ℝ) ≤ log x + 3 := by
  have h1 := harmonic_le_one_add_log k
  have h2 : log k ≤ log x + 1 := by
    have h3 : (k : ℝ) ≤ exp 1 * x := by
      have := mul_le_mul_of_nonneg_right (le_of_lt (lt_trans (by norm_num : (2 : ℝ) < 2.7)
        (lt_trans (by norm_num) exp_one_gt_d9))) (show (0 : ℝ) ≤ x by linarith)
      linarith
    have h4 := log_le_log (show (0 : ℝ) < k by exact_mod_cast hk0) h3
    rw [log_mul (exp_pos 1).ne' (by linarith), log_exp] at h4
    linarith
  have h5 : (harmonicCeil k : ℝ) < harmonic k + 1 := by
    have h6 : (0 : ℚ) ≤ harmonic k := by
      unfold harmonic
      exact sum_nonneg fun _ _ => by positivity
    have := Nat.ceil_lt_add_one h6
    unfold harmonicCeil
    exact_mod_cast this
  linarith

/-! ### The guarantee in the sparse regime -/

/-- The procedure with the parameters of the first regime: `b = ⌈H_⌈√m⌉⌉`, `T = 2b`,
`L = b⁶`, and a reserved star of `T L` edges.  `m` is the number of edges of `G`. -/
def sparseAlgorithm (m : ℕ) : Finset (Fin N) × Blocks (Fin N) :=
  let b := harmonicCeil (ceilSqrt m)
  let Res := reserveStar G (2 * b * b ^ 6)
  (Res, finalBlocks G Res (b ^ 6) (2 * b))

/-- The procedure with the parameters of the fixed-density regime: `b = ⌈H_N⌉`, `T = b²`,
`L = b⁶`. -/
def denseAlgorithm : Finset (Fin N) × Blocks (Fin N) :=
  let b := harmonicCeil N
  let Res := reserveStar G (b ^ 2 * b ^ 6)
  (Res, finalBlocks G Res (b ^ 6) (b ^ 2))

end ErdosMoserBilevelSubgraphs
