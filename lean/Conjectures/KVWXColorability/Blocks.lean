import Conjectures.KVWXColorability.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Hypergraph forests and two-connected blocks

`HForest P s`: every nonempty subfamily `R` of the pieces `P i` covers at least
`1 + ∑ (|P i| - 1)` vertices. `IsBlock E`: the edge set `E` is connected and stays connected after
deleting any vertex.
-/

open Finset SimpleGraph

namespace KVWXColorability

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

/-! ### Hypergraphs -/

/-- Every nonempty subfamily satisfies the forest inequality. -/
def HForest (P : ι → Finset V) (s : Finset ι) : Prop :=
  ∀ R ⊆ s, R.Nonempty → ∑ i ∈ R, ((P i).card - 1) + 1 ≤ (R.biUnion P).card

/-- The family is connected: a vertex set closed under the pieces and meeting their union
contains it. -/
def HConn (P : ι → Finset V) (s : Finset ι) : Prop :=
  ∀ S : Finset V, (∀ i ∈ s, (P i ∩ S).Nonempty → P i ⊆ S) →
    (s.biUnion P ∩ S).Nonempty → s.biUnion P ⊆ S

lemma HConn.card_le {P : ι → Finset V} {s R : Finset ι} (h : HConn P s) (hR : R ⊆ s)
    (hne : (R.biUnion P).Nonempty) :
    (s.biUnion P).card ≤ (R.biUnion P).card + ∑ i ∈ s \ R, ((P i).card - 1) := by
  induction hk : (s \ R).card using Nat.strong_induction_on generalizing R with
  | _ k ih =>
    by_cases hsub : s.biUnion P ⊆ R.biUnion P
    · exact (card_le_card hsub).trans (Nat.le_add_right _ _)
    have : ∃ i ∈ s, (P i ∩ R.biUnion P).Nonempty ∧ ¬ P i ⊆ R.biUnion P := by
      by_contra hc
      push Not at hc
      refine hsub (h _ hc ?_)
      obtain ⟨v, hv⟩ := hne
      obtain ⟨i, hi, hvi⟩ := mem_biUnion.1 hv
      exact ⟨v, mem_inter.2 ⟨mem_biUnion.2 ⟨i, hR hi, hvi⟩, hv⟩⟩
    obtain ⟨j, hj, hmeet, hnot⟩ := this
    have hjR : j ∉ R := fun hjR => hnot (subset_biUnion_of_mem P hjR)
    have hjsd : j ∈ s \ R := mem_sdiff.2 ⟨hj, hjR⟩
    have hsd : s \ insert j R = (s \ R).erase j := by
      rw [sdiff_insert]
    have hlt : (s \ insert j R).card < k := by
      rw [hsd, ← hk]; exact card_erase_lt_of_mem hjsd
    have h1 := ih _ hlt (R := insert j R) (insert_subset hj hR)
      (hne.mono (biUnion_subset_biUnion_of_subset_left _ (subset_insert _ _))) rfl
    have h2 : ((insert j R).biUnion P).card ≤ (R.biUnion P).card + ((P j).card - 1) := by
      rw [biUnion_insert]
      have h3 := card_union_add_card_inter (P j) (R.biUnion P)
      have h4 := hmeet.card_pos
      omega
    have h5 : ∑ i ∈ s \ R, ((P i).card - 1)
        = ((P j).card - 1) + ∑ i ∈ s \ insert j R, ((P i).card - 1) := by
      rw [hsd, add_sum_erase _ (fun i => (P i).card - 1) hjsd]
    omega

/-- A connected family attaining `∑ (|P i| - 1) = |⋃ P| - 1` is a forest. -/
lemma HForest.of_conn {P : ι → Finset V} {s : Finset ι} (h : HConn P s)
    (hne : ∀ i ∈ s, (P i).Nonempty) (heq : ∑ i ∈ s, ((P i).card - 1) + 1 ≤ (s.biUnion P).card) :
    HForest P s := by
  intro R hR hRne
  have hU : (R.biUnion P).Nonempty := by
    obtain ⟨i, hi⟩ := hRne
    exact (hne i (hR hi)).mono (subset_biUnion_of_mem P hi)
  have h1 := h.card_le hR hU
  have h2 := sum_sdiff (f := fun i => (P i).card - 1) hR
  omega

omit [DecidableEq ι] in
lemma HForest.mono {P : ι → Finset V} {s t : Finset ι} (h : HForest P s) (hts : t ⊆ s) :
    HForest P t := fun R hR hne => h R (hR.trans hts) hne

omit [DecidableEq ι] in
lemma HForest.shrink {P P' : ι → Finset V} {s : Finset ι} (h : HForest P s)
    (hsub : ∀ i ∈ s, P' i ⊆ P i) (hne : ∀ i ∈ s, (P' i).Nonempty) : HForest P' s := by
  intro R hR hRne
  have h1 := h R hR hRne
  have h2 : (R.biUnion P).card ≤ (R.biUnion P').card + ∑ i ∈ R, ((P i).card - (P' i).card) := by
    have h3 : R.biUnion P ⊆ R.biUnion P' ∪ R.biUnion (fun i => P i \ P' i) := by
      intro v hv
      obtain ⟨i, hi, hvi⟩ := mem_biUnion.1 hv
      by_cases h : v ∈ P' i
      · exact mem_union_left _ (mem_biUnion.2 ⟨i, hi, h⟩)
      · exact mem_union_right _ (mem_biUnion.2 ⟨i, hi, mem_sdiff.2 ⟨hvi, h⟩⟩)
    refine (card_le_card h3).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    refine card_biUnion_le.trans (sum_le_sum fun i hi => ?_)
    rw [card_sdiff_of_subset (hsub i (hR hi))]
  have h4 : ∑ i ∈ R, ((P' i).card - 1) + ∑ i ∈ R, ((P i).card - (P' i).card)
      = ∑ i ∈ R, ((P i).card - 1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := (hne i (hR hi)).card_pos
    have := card_le_card (hsub i (hR hi))
    omega
  omega

lemma HForest.card_inter_le {P : ι → Finset V} {s : Finset ι} (h : HForest P s) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (hPi : (P i).Nonempty) (hPj : (P j).Nonempty) :
    (P i ∩ P j).card ≤ 1 := by
  have h1 := h {i, j} (insert_subset hi (singleton_subset_iff.2 hj)) (insert_nonempty _ _)
  rw [sum_pair hij, biUnion_insert, singleton_biUnion] at h1
  have h2 := card_union_add_card_inter (P i) (P j)
  have := hPi.card_pos
  have := hPj.card_pos
  omega

omit [DecidableEq ι] in
/-- In a forest, pieces of size at least two cannot cover every vertex twice. -/
lemma HForest.not_twice {P : ι → Finset V} {s : Finset ι} (h : HForest P s) (hne : s.Nonempty)
    (h2 : ∀ i ∈ s, 2 ≤ (P i).card)
    (htw : ∀ v ∈ s.biUnion P, 1 < (s.filter (fun i => v ∈ P i)).card) : False := by
  have h1 := h s (Subset.refl _) hne
  have hsum : ∑ i ∈ s, (P i).card
      = ∑ v ∈ s.biUnion P, (s.filter (fun i => v ∈ P i)).card := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := s) (t := s.biUnion P) (fun i v => v ∈ P i)
    refine Eq.trans (sum_congr rfl fun i hi => ?_) h
    congr 1
    ext v
    simp only [bipartiteAbove, mem_filter]
    exact ⟨fun hv => ⟨mem_biUnion.2 ⟨i, hi, hv⟩, hv⟩, fun hv => hv.2⟩
  have h3 : 2 * (s.biUnion P).card ≤ ∑ i ∈ s, (P i).card := by
    rw [hsum, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun v hv => htw v hv
  have h4 : 2 * s.card ≤ ∑ i ∈ s, (P i).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum h2
  have h5 : ∑ i ∈ s, ((P i).card - 1) + s.card = ∑ i ∈ s, (P i).card := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := h2 i hi
    omega
  omega

lemma HForest.exists_leaf {P : ι → Finset V} {s : Finset ι} (h : HForest P s)
    (hne : s.Nonempty) : ∃ i ∈ s, (P i ∩ (s.erase i).biUnion P).card ≤ 1 := by
  by_contra hc
  push Not at hc
  set Q : ι → Finset V := fun i => P i ∩ (s.erase i).biUnion P with hQ
  have hQf : HForest Q s := h.shrink (fun i _ => inter_subset_left)
    (fun i hi => card_pos.1 (Nat.zero_lt_one.trans (hc i hi)))
  refine hQf.not_twice hne (fun i hi => hc i hi) (fun v hv => ?_)
  obtain ⟨i, hi, hvi⟩ := mem_biUnion.1 hv
  obtain ⟨hvP, hvr⟩ := mem_inter.1 hvi
  obtain ⟨j, hj, hvj⟩ := mem_biUnion.1 hvr
  obtain ⟨hji, hjs⟩ := mem_erase.1 hj
  refine one_lt_card.2 ⟨i, mem_filter.2 ⟨hi, hvi⟩, j, mem_filter.2 ⟨hjs, ?_⟩, hji.symm⟩
  exact mem_inter.2 ⟨hvj, mem_biUnion.2 ⟨i, mem_erase.2 ⟨hji.symm, hi⟩, hvP⟩⟩

/-- Functions constant on the pieces of a forest have `|⋃ P| - ∑ (|P i| - 1)` free values:
there is a set `D` of `∑ (|P i| - 1)` vertices determined by, and unconstraining, the others. -/
lemma HForest.exists_determined {α : Type*} {P : ι → Finset V} {s : Finset ι} (h : HForest P s)
    (hne : ∀ i ∈ s, (P i).Nonempty) :
    ∃ D ⊆ s.biUnion P, D.card = ∑ i ∈ s, ((P i).card - 1) ∧
      (∀ f g : V → α, (∀ i ∈ s, ∀ x ∈ P i, ∀ y ∈ P i, f x = f y) →
        (∀ i ∈ s, ∀ x ∈ P i, ∀ y ∈ P i, g x = g y) →
        (∀ v ∉ D, f v = g v) → f = g) ∧
      (∀ g : V → α, ∃ f : V → α, (∀ i ∈ s, ∀ x ∈ P i, ∀ y ∈ P i, f x = f y) ∧
        ∀ v ∉ D, f v = g v) := by
  induction hk : s.card using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · refine ⟨∅, empty_subset _, by simp, fun f g _ _ hfg => ?_, fun g => ⟨g, by simp, by simp⟩⟩
      exact funext fun v => hfg v (notMem_empty _)
    obtain ⟨i, hi, hleaf⟩ := h.exists_leaf hsne
    set s' := s.erase i with hs'
    have hs's : s' ⊆ s := erase_subset _ _
    have hw : ∃ w ∈ P i, P i ∩ s'.biUnion P ⊆ {w} := by
      rcases (P i ∩ s'.biUnion P).eq_empty_or_nonempty with he | ⟨w, hw⟩
      · obtain ⟨w, hw⟩ := hne i hi
        exact ⟨w, hw, by rw [he]; exact empty_subset _⟩
      · refine ⟨w, (mem_inter.1 hw).1, fun x hx => mem_singleton.2 ?_⟩
        exact card_le_one.1 hleaf x hx w hw
    obtain ⟨w, hwP, hwsub⟩ := hw
    obtain ⟨D', hD'sub, hD'card, huniq, hex⟩ :=
      ih s'.card (hk ▸ card_erase_lt_of_mem hi) (h.mono hs's)
        (fun j hj => hne j (hs's hj)) rfl
    set D := D' ∪ (P i).erase w with hD
    have hdisj : ∀ v ∈ (P i).erase w, v ∉ s'.biUnion P := by
      intro v hv hv'
      obtain ⟨h1, h2⟩ := mem_erase.1 hv
      exact h1 (mem_singleton.1 (hwsub (mem_inter.2 ⟨h2, hv'⟩)))
    refine ⟨D, ?_, ?_, ?_, ?_⟩
    · refine union_subset (hD'sub.trans (biUnion_subset_biUnion_of_subset_left _ hs's)) ?_
      exact (erase_subset _ _).trans (subset_biUnion_of_mem P hi)
    · rw [hD, card_union_of_disjoint, hD'card, card_erase_of_mem hwP,
        ← add_sum_erase s (fun j => (P j).card - 1) hi, add_comm]
      exact disjoint_left.2 fun v hv hv' => hdisj v hv' (hD'sub hv)
    · intro f g hf hg hfg
      set f' : V → α := fun v => if v ∈ (P i).erase w then g v else f v with hf'
      have h1 : f' = g := by
        refine huniq f' g (fun j hj x hx y hy => ?_) (fun j hj => hg j (hs's hj)) (fun v hv => ?_)
        · have hn : ∀ z ∈ P j, z ∉ (P i).erase w := fun z hz hz' =>
            hdisj z hz' (mem_biUnion.2 ⟨j, hj, hz⟩)
          simp only [hf', ite_eq_right (hn x hx), ite_eq_right (hn y hy)]
          exact hf j (hs's hj) x hx y hy
        · simp only [hf']
          split
          · rfl
          · next h => exact hfg v (by rw [hD, mem_union, not_or]; exact ⟨hv, h⟩)
      have h2 : ∀ v ∉ (P i).erase w, f v = g v := fun v hv => by
        have := congr_fun h1 v
        simpa only [hf', ite_eq_right hv] using this
      funext v
      by_cases hv : v ∈ (P i).erase w
      · rw [hf i hi v (mem_erase.1 hv).2 w hwP, hg i hi v (mem_erase.1 hv).2 w hwP]
        exact h2 w (fun h => (mem_erase.1 h).1 rfl)
      · exact h2 v hv
    · intro g
      obtain ⟨f', hf'c, hf'g⟩ := hex g
      refine ⟨fun v => if v ∈ (P i).erase w then f' w else f' v, fun j hj => ?_, fun v hv => ?_⟩
      · by_cases hji : j = i
        · subst hji
          have : ∀ x ∈ P j, (if x ∈ (P j).erase w then f' w else f' x) = f' w := by
            intro x hx
            split
            · rfl
            · next h =>
              have : x = w := not_not.1 fun hxw => h (mem_erase.2 ⟨hxw, hx⟩)
              rw [this]
          intro x hx y hy
          dsimp only
          rw [this x hx, this y hy]
        · have hj' : j ∈ s' := mem_erase.2 ⟨hji, hj⟩
          intro x hx y hy
          have hn : ∀ z ∈ P j, z ∉ (P i).erase w := fun z hz hz' =>
            hdisj z hz' (mem_biUnion.2 ⟨j, hj', hz⟩)
          simp only [ite_eq_right (hn x hx), ite_eq_right (hn y hy)]
          exact hf'c j hj' x hx y hy
      · rw [hD, mem_union, not_or] at hv
        simp only [ite_eq_right hv.2]
        exact hf'g v hv.1

/-! ### Blocks -/

/-- Any two vertices of `S` are joined by a path using edges of `E`. -/
def ConnOn (E : Finset (Sym2 V)) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (fromEdgeSet (E : Set (Sym2 V))).Reachable x y

/-- A block: a single edge, or a two-connected edge set. -/
structure IsBlock (E : Finset (Sym2 V)) : Prop where
  nonempty : E.Nonempty
  not_diag : ∀ e ∈ E, ¬ e.IsDiag
  conn : ConnOn E (verts E)
  conn_del : ∀ w : V, ConnOn (E.filter (fun e => w ∉ e)) ((verts E).erase w)

lemma IsBlock.two_le {E : Finset (Sym2 V)} (h : IsBlock E) : 2 ≤ (verts E).card :=
  two_le_card_verts h.nonempty h.not_diag

omit [DecidableEq V] in
lemma ConnOn.mono {E F : Finset (Sym2 V)} {S : Finset V} (h : ConnOn E S) (hEF : E ⊆ F) :
    ConnOn F S := fun x hx y hy => (h x hx y hy).mono (fromEdgeSet_mono (coe_subset.2 hEF))

omit [DecidableEq V] in
/-- To prove connectivity it suffices to join every vertex to a connected part. -/
lemma ConnOn.of_reach {E : Finset (Sym2 V)} {S T : Finset V} (h : ConnOn E T)
    (hS : ∀ x ∈ S, ∃ t ∈ T, (fromEdgeSet (E : Set (Sym2 V))).Reachable x t) : ConnOn E S := by
  intro x hx y hy
  obtain ⟨t, ht, h1⟩ := hS x hx
  obtain ⟨u, hu, h2⟩ := hS y hy
  exact h1.trans ((h t ht u hu).trans h2.symm)

lemma IsBlock.union {A B : Finset (Sym2 V)} (hA : IsBlock A) (hB : IsBlock B)
    (h : 2 ≤ (verts A ∩ verts B).card) : IsBlock (A ∪ B) := by
  have hv : verts (A ∪ B) = verts A ∪ verts B := by
    ext v
    simp only [mem_union, mem_verts, or_and_right, exists_or]
  have key : ∀ (A' B' : Finset (Sym2 V)) (SA SB : Finset V), ConnOn A' SA → ConnOn B' SB →
      (∃ z, z ∈ SA ∧ z ∈ SB) → ConnOn (A' ∪ B') (SA ∪ SB) := by
    intro A' B' SA SB h1 h2 ⟨z, hzA, hzB⟩
    refine ConnOn.of_reach (T := {z}) (fun x hx y hy => ?_)
      (fun x hx => ⟨z, mem_singleton_self _, ?_⟩)
    · rw [mem_singleton] at hx hy; rw [hx, hy]
    rcases mem_union.1 hx with hx | hx
    · exact (h1 x hx z hzA).mono (fromEdgeSet_mono (coe_subset.2 subset_union_left))
    · exact (h2 x hx z hzB).mono (fromEdgeSet_mono (coe_subset.2 subset_union_right))
  refine ⟨hA.nonempty.mono subset_union_left, fun e he => ?_, ?_, fun w => ?_⟩
  · rcases mem_union.1 he with he | he
    exacts [hA.not_diag e he, hB.not_diag e he]
  · rw [hv]
    obtain ⟨z, hz⟩ := card_pos.1 (Nat.zero_lt_two.trans_le h)
    exact key _ _ _ _ hA.conn hB.conn ⟨z, mem_inter.1 hz⟩
  · rw [hv, filter_union, erase_union_distrib]
    obtain ⟨z, hz, hzw⟩ := exists_mem_ne (Nat.lt_of_succ_le h) w
    exact key _ _ _ _ (hA.conn_del w) (hB.conn_del w)
      ⟨z, mem_erase.2 ⟨hzw, (mem_inter.1 hz).1⟩, mem_erase.2 ⟨hzw, (mem_inter.1 hz).2⟩⟩

lemma isBlock_singleton {a b : V} (hab : a ≠ b) : IsBlock ({s(a, b)} : Finset (Sym2 V)) := by
  have hv : ∀ x ∈ verts ({s(a, b)} : Finset (Sym2 V)), x = a ∨ x = b := by
    intro x hx
    simpa using hx
  have hadj : (fromEdgeSet (({s(a, b)} : Finset (Sym2 V)) : Set (Sym2 V))).Adj a b := by
    simp [hab]
  have hc : ConnOn ({s(a, b)} : Finset (Sym2 V)) (verts {s(a, b)}) := by
    intro x hx y hy
    rcases hv x hx with rfl | rfl <;> rcases hv y hy with rfl | rfl
    exacts [.refl _, hadj.reachable, hadj.symm.reachable, .refl _]
  refine ⟨singleton_nonempty _, fun e he => ?_, hc, fun w x hx y hy => ?_⟩
  · rw [mem_singleton] at he; rw [he, Sym2.mk_isDiag_iff]; exact hab
  obtain ⟨hxw, hx⟩ := mem_erase.1 hx
  obtain ⟨hyw, hy⟩ := mem_erase.1 hy
  by_cases hxy : x = y
  · rw [hxy]
  have hw : w ∉ (s(a, b) : Sym2 V) := by
    rw [Sym2.mem_iff, not_or]
    rcases hv x hx with rfl | rfl <;> rcases hv y hy with rfl | rfl
    · exact absurd rfl hxy
    · exact ⟨hxw.symm, hyw.symm⟩
    · exact ⟨hyw.symm, hxw.symm⟩
    · exact absurd rfl hxy
  rw [filter_singleton, ite_eq_left hw]
  exact hc x hx y hy

/-- The maximal blocks of `F`. -/
noncomputable def maxBlocks (F : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) := by
  classical
  exact F.powerset.filter (fun M => IsBlock M ∧ ∀ N ⊆ F, IsBlock N → M ⊆ N → N = M)

lemma mem_maxBlocks {F M : Finset (Sym2 V)} :
    M ∈ maxBlocks F ↔ M ⊆ F ∧ IsBlock M ∧ ∀ N ⊆ F, IsBlock N → M ⊆ N → N = M := by
  classical
  simp [maxBlocks]

lemma exists_maxBlock {F B : Finset (Sym2 V)} (hBF : B ⊆ F) (hB : IsBlock B) :
    ∃ M ∈ maxBlocks F, B ⊆ M := by
  classical
  set S := F.powerset.filter (fun M => IsBlock M ∧ B ⊆ M) with hS
  have hSne : S.Nonempty := ⟨B, mem_filter.2 ⟨mem_powerset.2 hBF, hB, Subset.refl _⟩⟩
  obtain ⟨M, hM, hmax⟩ := exists_max_image S card hSne
  obtain ⟨hMF, hMb, hBM⟩ := mem_filter.1 hM
  refine ⟨M, mem_maxBlocks.2 ⟨mem_powerset.1 hMF, hMb, fun N hNF hN hMN => ?_⟩, hBM⟩
  have : N ∈ S := mem_filter.2 ⟨mem_powerset.2 hNF, hN, hBM.trans hMN⟩
  exact (eq_of_subset_of_card_le hMN (hmax N this)).symm

lemma maxBlocks_eq_of_two_le {F M N : Finset (Sym2 V)} (hM : M ∈ maxBlocks F)
    (hN : N ∈ maxBlocks F) (h : 2 ≤ (verts M ∩ verts N).card) : M = N := by
  obtain ⟨hMF, hMb, hMm⟩ := mem_maxBlocks.1 hM
  obtain ⟨hNF, hNb, hNm⟩ := mem_maxBlocks.1 hN
  have hU := hMb.union hNb h
  have hUF := union_subset hMF hNF
  exact (hMm _ hUF hU subset_union_left).symm.trans (hNm _ hUF hU subset_union_right)

/-- A walk leaving `x` towards `y ∈ W` first meets `W ∖ {x}` in some vertex. -/
lemma exists_first_hit {G : SimpleGraph V} (W : Finset V) (x : V) :
    ∀ {a y : V} (p : G.Walk a y), p.IsPath → y ∈ W → y ≠ x → x ∉ p.support.tail →
      ∃ z ∈ W, z ≠ x ∧ ∃ q : G.Walk a z, q.IsPath ∧ q.support ⊆ p.support ∧
        ∀ v ∈ q.support, v ∈ W → v = x ∨ v = z := by
  intro a y p
  induction p with
  | nil =>
    intro _ hy hyx _
    exact ⟨_, hy, hyx, .nil, .nil, List.Subset.refl _, fun v hv _ => Or.inr (by simpa using hv)⟩
  | @cons a b c hadj p ih =>
    intro hp hy hyx hx
    by_cases ha : a ∈ W ∧ a ≠ x
    · exact ⟨a, ha.1, ha.2, .nil, .nil, by simp, fun v hv _ => Or.inr (by simpa using hv)⟩
    rw [Walk.cons_isPath_iff] at hp
    have hx' : x ∉ p.support := by simpa using hx
    obtain ⟨z, hz, hzx, q, hq, hsub, hW⟩ :=
      ih hp.1 hy hyx (fun h => hx' (List.mem_of_mem_tail h))
    refine ⟨z, hz, hzx, .cons hadj q, ?_, ?_, ?_⟩
    · rw [Walk.cons_isPath_iff]
      exact ⟨hq, fun h => hp.2 (hsub h)⟩
    · simp only [Walk.support_cons]
      exact List.cons_subset_cons _ hsub
    · intro v hv hvW
      rw [Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact Or.inl (not_not.1 fun h => ha ⟨hvW, h⟩)
      · exact hW v hv hvW

/-- **Ear lemma.** Two vertices of a maximal block are not joined outside it. -/
lemma not_reachable_sdiff {F M : Finset (Sym2 V)} (hM : M ∈ maxBlocks F) {x y : V}
    (hx : x ∈ verts M) (hy : y ∈ verts M) (hxy : x ≠ y) :
    ¬ (fromEdgeSet ((F \ M : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x y := by
  intro hr
  obtain ⟨hMF, hMb, hMm⟩ := mem_maxBlocks.1 hM
  obtain ⟨p₀, hp₀⟩ := hr.exists_isPath
  have hxt : x ∉ p₀.support.tail := by
    have := hp₀.support_nodup
    rw [← p₀.cons_tail_support, List.nodup_cons] at this
    exact this.1
  obtain ⟨z, hz, hzx, p, hp, _, hW⟩ := exists_first_hit (verts M) x p₀ hp₀ hy hxy.symm hxt
  set Q := p.edges.toFinset with hQ
  have hQsub : ∀ e ∈ Q, e ∈ F ∧ e ∉ M ∧ ¬ e.IsDiag := by
    intro e he
    have h1 := p.edges_subset_edgeSet (List.mem_toFinset.1 he)
    rw [edgeSet_fromEdgeSet, Set.mem_sdiff, mem_coe, mem_sdiff, Sym2.mem_diagSet] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  have hQne : Q.Nonempty := by
    cases p with
    | nil => exact absurd rfl hzx
    | cons h q => exact ⟨_, List.mem_toFinset.2 (List.mem_cons_self)⟩
  have hwalk : ∀ {a b : V} (q : (fromEdgeSet ((F \ M : Finset (Sym2 V)) : Set (Sym2 V))).Walk a b)
      (E : Finset (Sym2 V)), (∀ e ∈ q.edges, e ∈ E) →
      (fromEdgeSet (E : Set (Sym2 V))).Reachable a b := by
    intro a b q E hq
    refine ⟨q.transfer _ fun e he => ?_⟩
    rw [edgeSet_fromEdgeSet]
    refine ⟨mem_coe.2 (hq e he), ?_⟩
    have h1 := q.edges_subset_edgeSet he
    rw [edgeSet_fromEdgeSet] at h1
    exact h1.2
  have hverts : ∀ v ∈ verts (M ∪ Q), v ∈ verts M ∨ v ∈ p.support := by
    intro v hv
    obtain ⟨e, he, hve⟩ := mem_verts.1 hv
    rcases mem_union.1 he with he | he
    · exact Or.inl (mem_verts.2 ⟨e, he, hve⟩)
    · exact Or.inr (p.mem_support_of_mem_edges (List.mem_toFinset.1 he) hve)
  -- every vertex of the path reaches an end of the path, avoiding any other vertex
  have hsplit : ∀ v ∈ p.support, ∀ w, v ≠ w → ∀ E : Finset (Sym2 V),
      (∀ e ∈ Q, w ∉ e → e ∈ E) →
      ∃ t ∈ verts M, t ≠ w ∧ (fromEdgeSet (E : Set (Sym2 V))).Reachable v t := by
    intro v hv w hvw E hE
    have key : ∀ {a b : V} (q : (fromEdgeSet ((F \ M : Finset (Sym2 V)) : Set (Sym2 V))).Walk a b),
        w ∉ q.support → (∀ e ∈ q.edges, e ∈ p.edges) →
        (fromEdgeSet (E : Set (Sym2 V))).Reachable a b := by
      intro a b q hw hq
      refine hwalk q E fun e he => hE e (List.mem_toFinset.2 (hq e he)) fun hwe => ?_
      exact hw (q.mem_support_of_mem_edges he hwe)
    obtain ⟨q, r, hqr⟩ := Walk.mem_support_iff_exists_append.1 hv
    have hnd := hp.support_nodup
    rw [hqr, Walk.support_append] at hnd
    have hwq : w ∉ q.support ∨ w ∉ r.support := by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      have hwr : w ∈ r.support.tail := by
        have := hc.2
        rw [← r.cons_tail_support, List.mem_cons] at this
        exact this.resolve_left hvw.symm
      exact List.disjoint_of_nodup_append hnd hc.1 hwr
    rcases hwq with h | h
    · refine ⟨x, hx, fun e => h (e ▸ q.start_mem_support), ?_⟩
      refine (key q h fun e he => ?_).symm
      rw [hqr, Walk.edges_append]; exact List.mem_append_left _ he
    · refine ⟨z, hz, fun e => h (e ▸ r.end_mem_support), ?_⟩
      refine key r h fun e he => ?_
      rw [hqr, Walk.edges_append]; exact List.mem_append_right _ he
  have hblock : IsBlock (M ∪ Q) := by
    refine ⟨hMb.nonempty.mono subset_union_left, fun e he => ?_, ?_, fun w => ?_⟩
    · rcases mem_union.1 he with he | he
      exacts [hMb.not_diag e he, (hQsub e he).2.2]
    · refine (hMb.conn.mono subset_union_left).of_reach fun v hv => ?_
      rcases hverts v hv with h | h
      · exact ⟨v, h, .refl _⟩
      by_cases hvM : v ∈ verts M
      · exact ⟨v, hvM, .refl _⟩
      -- split the path at `v`
      obtain ⟨q, r, hqr⟩ := Walk.mem_support_iff_exists_append.1 h
      refine ⟨x, hx, (hwalk q _ fun e he => mem_union_right _ ?_).symm⟩
      rw [hQ, List.mem_toFinset, hqr, Walk.edges_append]
      exact List.mem_append_left _ he
    · have h1 : ConnOn ((M ∪ Q).filter (fun e => w ∉ e)) ((verts M).erase w) :=
        (hMb.conn_del w).mono (filter_subset_filter _ subset_union_left)
      refine h1.of_reach fun v hv => ?_
      obtain ⟨hvw, hv⟩ := mem_erase.1 hv
      by_cases hvM : v ∈ verts M
      · exact ⟨v, mem_erase.2 ⟨hvw, hvM⟩, .refl _⟩
      have hvp : v ∈ p.support := (hverts v hv).resolve_left hvM
      obtain ⟨t, ht, htw, hr⟩ := hsplit v hvp w hvw ((M ∪ Q).filter (fun e => w ∉ e))
        (fun e he hwe => mem_filter.2 ⟨mem_union_right _ he, hwe⟩)
      exact ⟨t, mem_erase.2 ⟨htw, ht⟩, hr⟩
  have hQF : M ∪ Q ⊆ F := union_subset hMF fun e he => (hQsub e he).1
  have := hMm _ hQF hblock subset_union_left
  obtain ⟨e, he⟩ := hQne
  exact (hQsub e he).2.1 (this ▸ mem_union_right _ he)

/-- The maximal blocks of any edge set form a forest. -/
lemma maxBlocks_forest (F : Finset (Sym2 V)) : HForest verts (maxBlocks F) := by
  classical
  intro R hR hRne
  have hne : ∀ M ∈ maxBlocks F, (verts M).Nonempty := fun M hM =>
    card_pos.1 (Nat.zero_lt_two.trans_le (mem_maxBlocks.1 hM).2.1.two_le)
  induction hk : R.card using Nat.strong_induction_on generalizing R with
  | _ k ih =>
    -- it suffices to find a leaf
    have hleaf : ∃ M ∈ R, (verts M ∩ (R.erase M).biUnion verts).card ≤ 1 := by
      by_contra hc
      push Not at hc
      set reach : Finset (Sym2 V) → V → Finset V := fun M x =>
        (verts F).filter (fun v =>
          (fromEdgeSet ((F \ M : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x v) with hreach
      set T := R.sigma (fun M => verts M ∩ (R.erase M).biUnion verts) with hT
      have hTne : T.Nonempty := by
        obtain ⟨M, hM⟩ := hRne
        obtain ⟨x, hx⟩ := card_pos.1 (Nat.zero_lt_one.trans (hc M hM))
        exact ⟨⟨M, x⟩, mem_sigma.2 ⟨hM, hx⟩⟩
      obtain ⟨⟨M, x⟩, hMx, hmin⟩ := exists_min_image T (fun p => (reach p.1 p.2).card) hTne
      obtain ⟨hM, hx⟩ := mem_sigma.1 hMx
      obtain ⟨hxM, hxo⟩ := mem_inter.1 hx
      obtain ⟨N, hN, hxN⟩ := mem_biUnion.1 hxo
      obtain ⟨hNM, hNR⟩ := mem_erase.1 hN
      obtain ⟨y, hy, hyx⟩ := exists_mem_ne (hc N hNR) x
      obtain ⟨hyN, hyo⟩ := mem_inter.1 hy
      have hMm := hR hM
      have hNm := hR hNR
      have hNsub : N ⊆ F \ M := by
        intro e he
        refine mem_sdiff.2 ⟨(mem_maxBlocks.1 hNm).1 he, fun heM => hNM ?_⟩
        refine maxBlocks_eq_of_two_le hNm hMm ?_
        have h1 : verts {e} ⊆ verts N ∩ verts M :=
          subset_inter (verts_mono (singleton_subset_iff.2 he))
            (verts_mono (singleton_subset_iff.2 heM))
        exact (two_le_card_verts (singleton_nonempty e) (fun e' he' => by
          rw [mem_singleton] at he'; rw [he']
          exact (mem_maxBlocks.1 hMm).2.1.not_diag e heM)).trans (card_le_card h1)
      have hxy : (fromEdgeSet ((F \ M : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x y :=
        ((mem_maxBlocks.1 hNm).2.1.conn x hxN y hyN).mono (fromEdgeSet_mono (coe_subset.2 hNsub))
      have hsub : reach N y ⊆ (reach M x).erase x := by
        intro v hv
        obtain ⟨hvF, hyv⟩ := mem_filter.1 hv
        obtain ⟨p, hp⟩ := hyv.exists_isPath
        have hxp : x ∉ p.support := by
          intro h
          exact not_reachable_sdiff hNm hyN hxN hyx ⟨p.takeUntil x h⟩
        refine mem_erase.2 ⟨fun h => hxp (h ▸ p.end_mem_support), mem_filter.2 ⟨hvF, ?_⟩⟩
        -- the path from `y` avoiding `N` cannot use an edge of `M`
        have hM' : ∀ e ∈ p.edges, e ∉ M := by
          intro e he heM
          obtain ⟨u, hup, huM, q, hqp, hq⟩ : ∃ u ∈ p.support, u ∈ verts M ∧
              ∃ q : (fromEdgeSet ((F \ N : Finset (Sym2 V)) : Set (Sym2 V))).Walk y u,
                (∀ e ∈ q.edges, e ∈ p.edges) ∧ (∀ e ∈ q.edges, e ∉ M) := by
            have first : ∀ {a b : V}
                (p : (fromEdgeSet ((F \ N : Finset (Sym2 V)) : Set (Sym2 V))).Walk a b),
                (∃ e ∈ p.edges, e ∈ M) → ∃ u ∈ p.support, u ∈ verts M ∧
                  ∃ q : (fromEdgeSet ((F \ N : Finset (Sym2 V)) : Set (Sym2 V))).Walk a u,
                    (∀ e ∈ q.edges, e ∈ p.edges) ∧ (∀ e ∈ q.edges, e ∉ M) := by
              intro a b p
              induction p with
              | nil => simp
              | @cons a b c hadj p ih' =>
                intro h
                by_cases ha : a ∈ verts M
                · exact ⟨a, Walk.start_mem_support _, ha, .nil, by simp, by simp⟩
                have hfirst : s(a, b) ∉ M := fun h' =>
                  ha (mem_verts.2 ⟨_, h', Sym2.mem_mk_left a b⟩)
                have h' : ∃ e ∈ p.edges, e ∈ M := by
                  obtain ⟨e, he, heM⟩ := h
                  rw [Walk.edges_cons, List.mem_cons] at he
                  rcases he with rfl | he
                  · exact absurd heM hfirst
                  · exact ⟨e, he, heM⟩
                obtain ⟨u, hu, huM, q, hq1, hq2⟩ := ih' h'
                refine ⟨u, List.mem_cons_of_mem _ hu, huM, .cons hadj q, ?_, ?_⟩
                · intro e he
                  rw [Walk.edges_cons, List.mem_cons] at he ⊢
                  exact he.imp_right (hq1 e)
                · intro e he
                  rw [Walk.edges_cons, List.mem_cons] at he
                  rcases he with rfl | he
                  exacts [hfirst, hq2 e he]
            exact first p ⟨e, he, heM⟩
          have hxu : (fromEdgeSet ((F \ M : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x u := by
            refine hxy.trans ⟨q.transfer _ fun e he => ?_⟩
            have h1 := q.edges_subset_edgeSet he
            rw [edgeSet_fromEdgeSet] at h1 ⊢
            exact ⟨mem_coe.2 (mem_sdiff.2 ⟨(mem_sdiff.1 (mem_coe.1 h1.1)).1, hq e he⟩), h1.2⟩
          have hux : u = x := by
            by_contra hux
            exact not_reachable_sdiff hMm hxM huM (Ne.symm hux) hxu
          exact hxp (hux ▸ hup)
        refine hxy.trans ⟨p.transfer _ fun e he => ?_⟩
        have h1 := p.edges_subset_edgeSet he
        rw [edgeSet_fromEdgeSet] at h1 ⊢
        exact ⟨mem_coe.2 (mem_sdiff.2 ⟨(mem_sdiff.1 (mem_coe.1 h1.1)).1, hM' e he⟩), h1.2⟩
      have hxr : x ∈ reach M x := by
        refine mem_filter.2 ⟨?_, .refl _⟩
        exact verts_mono (mem_maxBlocks.1 hMm).1 hxM
      have h1 := hmin ⟨N, y⟩ (mem_sigma.2 ⟨hNR, hy⟩)
      have h2 := (card_le_card hsub).trans_lt (card_erase_lt_of_mem hxr)
      exact absurd h1 (not_le.2 h2)
    obtain ⟨M, hM, hl⟩ := hleaf
    have hMb := (mem_maxBlocks.1 (hR hM)).2.1.two_le
    rcases (R.erase M).eq_empty_or_nonempty with he | he
    · have : R = {M} := by
        rw [← insert_erase hM, he, insert_empty_eq]
      rw [this, sum_singleton, singleton_biUnion]
      omega
    have h1 := ih (R.erase M).card (hk ▸ card_erase_lt_of_mem hM) (R.erase M)
      ((erase_subset _ _).trans hR) he rfl
    have h2 : (R.biUnion verts) = verts M ∪ (R.erase M).biUnion verts := by
      conv_lhs => rw [← insert_erase hM]
      rw [biUnion_insert]
    have h3 := card_union_add_card_inter (verts M) ((R.erase M).biUnion verts)
    rw [← h2] at h3
    rw [← add_sum_erase R _ hM]
    omega

/-- A block covered edge by edge by the pieces of a forest lies in a single piece. -/
lemma block_in_piece {P : ι → Finset V} {s : Finset ι} (h : HForest P s) {M : Finset (Sym2 V)}
    (hM : IsBlock M) (f : Sym2 V → ι) (hf : ∀ e ∈ M, f e ∈ s ∧ ∀ v ∈ e, v ∈ P (f e)) :
    ∀ e ∈ M, ∀ e' ∈ M, f e = f e' := by
  classical
  set R := M.image f with hR
  set Q : ι → Finset V := fun i => verts (M.filter (fun e => f e = i)) with hQ
  have hRs : R ⊆ s := image_subset_iff.2 fun e he => (hf e he).1
  have hQP : ∀ i ∈ R, Q i ⊆ P i := by
    intro i _ v hv
    obtain ⟨e, he, hve⟩ := mem_verts.1 hv
    obtain ⟨heM, rfl⟩ := mem_filter.1 he
    exact (hf e heM).2 v hve
  have hQ2 : ∀ i ∈ R, 2 ≤ (Q i).card := by
    intro i hi
    obtain ⟨e, he, hei⟩ := mem_image.1 hi
    exact two_le_card_verts ⟨e, mem_filter.2 ⟨he, hei⟩⟩
      (fun e' he' => hM.not_diag e' (mem_filter.1 he').1)
  have hQf : HForest Q R := (h.mono hRs).shrink hQP
    (fun i hi => card_pos.1 (Nat.zero_lt_two.trans_le (hQ2 i hi)))
  suffices R.card ≤ 1 from fun e he e' he' =>
    card_le_one.1 this _ (mem_image_of_mem _ he) _ (mem_image_of_mem _ he')
  by_contra hR2
  replace hR2 : 1 < R.card := by omega
  set T : ι → Finset V := fun i => Q i ∩ (R.erase i).biUnion Q with hT
  have hT2 : ∀ i ∈ R, 2 ≤ (T i).card := by
    intro i hi
    by_contra hc
    obtain ⟨j, hj, hji⟩ := exists_mem_ne hR2 i
    have hQi := hQ2 i hi
    have hQij : (Q i ∩ Q j).card ≤ 1 := hQf.card_inter_le hi hj hji.symm
      (card_pos.1 (by omega)) (card_pos.1 (Nat.zero_lt_two.trans_le (hQ2 j hj)))
    have hQiv : Q i ⊆ verts M := verts_mono (filter_subset _ _)
    have hQjv : Q j ⊆ verts M := verts_mono (filter_subset _ _)
    have hsharedT : ∀ v ∈ Q i, ∀ e ∈ M, v ∈ e → f e ≠ i → v ∈ T i := by
      intro v hv e he hve hfe
      refine mem_inter.2 ⟨hv, mem_biUnion.2 ⟨f e, mem_erase.2 ⟨hfe, mem_image_of_mem _ he⟩, ?_⟩⟩
      exact mem_verts.2 ⟨e, mem_filter.2 ⟨he, rfl⟩, hve⟩
    -- a walk avoiding the shared vertices cannot leave the piece
    have stay : ∀ (E : Finset (Sym2 V)), E ⊆ M → (∀ e ∈ E, ∀ v ∈ e, v ∈ Q i → v ∈ T i → False) →
        ∀ a b : V, (fromEdgeSet (E : Set (Sym2 V))).Reachable a b → a ∈ Q i → a ∉ T i →
        b ∈ Q i := by
      intro E hEM hE a b ⟨p⟩
      induction p with
      | nil => exact fun ha _ => ha
      | @cons a c b hadj p ih =>
        intro ha haT
        rw [fromEdgeSet_adj] at hadj
        have he := mem_coe.1 hadj.1
        have hfe : f s(a, c) = i := by
          by_contra hfe
          exact haT (hsharedT a ha _ (hEM he) (Sym2.mem_mk_left _ _) hfe)
        have hc : c ∈ Q i := mem_verts.2 ⟨_, mem_filter.2 ⟨hEM he, hfe⟩, Sym2.mem_mk_right _ _⟩
        exact ih hc (fun h => hE _ he c (Sym2.mem_mk_right _ _) hc h)
    obtain ⟨b, hbj, hbi⟩ : ∃ b ∈ Q j, b ∉ Q i := by
      by_contra hcon
      push Not at hcon
      have h1 : Q j ⊆ Q i ∩ Q j := fun v hv => mem_inter.2 ⟨hcon v hv, hv⟩
      have h2 := card_le_card h1
      have := hQ2 j hj
      omega
    have hTsub : T i ⊆ Q i := inter_subset_left
    rcases (T i).eq_empty_or_nonempty with hTe | ⟨w, hw⟩
    · obtain ⟨a, ha⟩ := card_pos.1 (Nat.zero_lt_two.trans_le hQi)
      refine hbi (stay M (Subset.refl _) (fun e _ v _ _ hv => ?_) a b
        (hM.conn a (hQiv ha) b (hQjv hbj)) ha (by rw [hTe]; exact notMem_empty _))
      rw [hTe] at hv
      exact notMem_empty _ hv
    · have hTw : ∀ v ∈ T i, v = w := fun v hv =>
        card_le_one.1 (Nat.le_of_lt_succ (Nat.not_le.1 hc)) v hv w hw
      obtain ⟨a, ha, haw⟩ := exists_mem_ne (Nat.lt_of_succ_le hQi) w
      have hbw : b ≠ w := fun h => hbi (h ▸ hTsub hw)
      refine hbi (stay (M.filter (fun e => w ∉ e)) (filter_subset _ _) (fun e he v hve _ hv => ?_)
        a b (hM.conn_del w a (mem_erase.2 ⟨haw, hQiv ha⟩) b (mem_erase.2 ⟨hbw, hQjv hbj⟩)) ha
        (fun h => haw (hTw a h)))
      exact (mem_filter.1 he).2 (hTw v hv ▸ hve)
  have hTf : HForest T R := hQf.shrink (fun i _ => inter_subset_left)
    (fun i hi => card_pos.1 (Nat.zero_lt_two.trans_le (hT2 i hi)))
  refine hTf.not_twice (card_pos.1 (by omega)) hT2 (fun v hv => ?_)
  obtain ⟨i, hi, hvi⟩ := mem_biUnion.1 hv
  obtain ⟨hvQ, hvr⟩ := mem_inter.1 hvi
  obtain ⟨j, hj, hvj⟩ := mem_biUnion.1 hvr
  obtain ⟨hji, hjR⟩ := mem_erase.1 hj
  refine one_lt_card.2 ⟨i, mem_filter.2 ⟨hi, hvi⟩, j, mem_filter.2 ⟨hjR, ?_⟩, hji.symm⟩
  exact mem_inter.2 ⟨hvj, mem_biUnion.2 ⟨i, mem_erase.2 ⟨hji.symm, hi⟩, hvQ⟩⟩

end KVWXColorability
