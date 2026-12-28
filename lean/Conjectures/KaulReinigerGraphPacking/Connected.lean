import Conjectures.KaulReinigerGraphPacking.Criterion
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The connected form of the logarithmic counterexample

`k` cliques of order `k² + 1` joined in a chain, against a clique of order `k + 1` joined by a
path to the centre of a star with `k²` leaves.
-/

open Finset Filter Topology

namespace KaulReinigerGraphPacking

open SimpleGraph
open scoped Classical

noncomputable section

/-- The number of vertices `k (k² + 1)`. -/
abbrev order (k : ℕ) : ℕ := k * (k ^ 2 + 1)

/-- `k` cliques of order `k² + 1`; successive cliques are joined from vertex `1` to vertex `0`. -/
def chain (k : ℕ) : SimpleGraph (Fin k × Fin (k ^ 2 + 1)) :=
  SimpleGraph.fromRel fun p q =>
    p.1 = q.1 ∨ (p.2.val = 1 ∧ q.2.val = 0 ∧ q.1.val = p.1.val + 1)

/-- The position of the centre of the star. -/
abbrev centre (k : ℕ) : ℕ := order k - 1 - k ^ 2

/-- Vertices `0, …, k` form a clique, `k, …, centre` a path, and the vertices after the centre
are its leaves. -/
def lollipop (k : ℕ) : SimpleGraph (Fin (order k)) :=
  SimpleGraph.fromRel fun i j =>
    (i.val ≤ k ∧ j.val ≤ k) ∨ (j.val = i.val + 1 ∧ k ≤ i.val ∧ j.val ≤ centre k) ∨
      (i.val = centre k ∧ centre k < j.val)

lemma chain_adj {k : ℕ} {p q : Fin k × Fin (k ^ 2 + 1)} :
    (chain k).Adj p q ↔ p ≠ q ∧ (p.1 = q.1 ∨ (p.2.val = 1 ∧ q.2.val = 0 ∧ q.1.val = p.1.val + 1)
      ∨ (q.2.val = 1 ∧ p.2.val = 0 ∧ p.1.val = q.1.val + 1)) := by
  simp only [chain, fromRel_adj]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ((h | h) | (h | h))
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inl h.symm, Or.inr (Or.inr h)]
  · rintro (h | h | h)
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr (Or.inr h)]

lemma lollipop_adj {k : ℕ} {i j : Fin (order k)} :
    (lollipop k).Adj i j ↔ i.val ≠ j.val ∧ ((i.val ≤ k ∧ j.val ≤ k) ∨
      (j.val = i.val + 1 ∧ k ≤ i.val ∧ j.val ≤ centre k) ∨
      (i.val = j.val + 1 ∧ k ≤ j.val ∧ i.val ≤ centre k) ∨
      (i.val = centre k ∧ centre k < j.val) ∨ (j.val = centre k ∧ centre k < i.val)) := by
  simp only [lollipop, fromRel_adj, ne_eq, Fin.ext_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ((h | h | h) | (h | h | h))
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr (Or.inl h))),
      Or.inl h.symm, Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inr h)))]
  · rintro (h | h | h | h | h)
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inl h)),
      Or.inl (Or.inr (Or.inr h)), Or.inr (Or.inr (Or.inr h))]

lemma order_facts {k : ℕ} (hk : 3 ≤ k) :
    order k = k * k ^ 2 + k ∧ k + 1 < centre k ∧ centre k + k ^ 2 + 1 = order k := by
  have h1 : order k = k * k ^ 2 + k := by unfold order; ring
  have h2 : 3 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right _ hk
  have h3 : 3 * k ≤ k ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hk
  unfold centre
  omega

lemma chain_connected {k : ℕ} (hk : 1 ≤ k) : (chain k).Connected := by
  have : NeZero k := ⟨by omega⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨(0, 0), fun q => ?_⟩
  have within : ∀ (i : Fin k) (x y : Fin (k ^ 2 + 1)), (chain k).Reachable (i, x) (i, y) := by
    intro i x y
    by_cases h : x = y
    · rw [h]
    · exact (chain_adj.mpr ⟨fun e => h (Prod.mk.inj e).2, Or.inl rfl⟩).reachable
  have start : ∀ (m : ℕ) (hm : m < k), (chain k).Reachable (0, 0) (⟨m, hm⟩, 0) := by
    intro m
    induction m with
    | zero => intro _; exact Reachable.refl _
    | succ m ih =>
      intro hm
      have hk2 : 1 < k ^ 2 + 1 := by
        have : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk
        omega
      refine ((ih (by omega)).trans (within _ 0 ⟨1, hk2⟩)).trans (Adj.reachable ?_)
      refine chain_adj.mpr ⟨fun e => ?_, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
      have := congrArg (fun p => p.1.val) e
      simp at this
  exact (start q.1.val q.1.isLt).trans (within _ _ _)

lemma lollipop_connected {k : ℕ} (hk : 3 ≤ k) : (lollipop k).Connected := by
  obtain ⟨h1, h2, h3⟩ := order_facts hk
  have hkn : k < order k := by omega
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨k, hkn⟩, fun q => ?_⟩
  have path : ∀ (m : ℕ) (hm : m < order k), k ≤ m → m ≤ centre k →
      (lollipop k).Reachable ⟨k, hkn⟩ ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro _ h _; omega
    | succ m ih =>
      intro hm h h'
      rcases Nat.eq_or_lt_of_le h with e | e
      · exact (Fin.ext e : (⟨k, hkn⟩ : Fin (order k)) = ⟨m + 1, hm⟩) ▸ Reachable.refl _
      · refine (ih (by omega) (by omega) (by omega)).trans (Adj.reachable ?_)
        exact lollipop_adj.mpr ⟨by simp, Or.inr (Or.inl ⟨rfl, show k ≤ m by omega, h'⟩)⟩
  by_cases hq : q.val ≤ k
  · by_cases e : q.val = k
    · exact (Fin.ext e.symm : (⟨k, hkn⟩ : Fin (order k)) = q) ▸ Reachable.refl _
    · exact Adj.reachable (lollipop_adj.mpr ⟨Ne.symm e, Or.inl ⟨le_rfl, hq⟩⟩)
  by_cases hc : q.val ≤ centre k
  · exact path q.val q.isLt (by omega) hc
  · refine (path (centre k) (by omega) (by omega) le_rfl).trans (Adj.reachable ?_)
    exact lollipop_adj.mpr ⟨show centre k ≠ q.val by omega,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, not_le.mp hc⟩)))⟩

lemma lollipop_degree_le {k : ℕ} (hk : 3 ≤ k) (i : Fin (order k)) :
    (lollipop k).degree i ≤ if i.val = centre k then k ^ 2 + 1
      else if i.val ≤ k then k + 1 else 2 := by
  obtain ⟨h1, h2, h3⟩ := order_facts hk
  have key : ∀ t : Finset ℕ, (∀ j, (lollipop k).Adj i j → j.val ∈ t) →
      (lollipop k).degree i ≤ t.card := by
    intro t ht
    rw [← card_neighborFinset_eq_degree]
    exact card_le_card_of_injOn (fun j => j.val)
      (fun j hj => ht j ((mem_neighborFinset _ _ _).mp hj)) Fin.val_injective.injOn
  split
  · rename_i hi
    refine (key (insert (centre k - 1) (Ico (centre k + 1) (order k))) fun j hj => ?_).trans ?_
    · obtain ⟨_, h⟩ := lollipop_adj.mp hj
      have := j.isLt
      rw [mem_insert, mem_Ico]
      omega
    · refine (card_insert_le _ _).trans ?_
      rw [Nat.card_Ico]
      omega
  split
  · rename_i hi hik
    refine (key ((insert (k + 1) (range (k + 1))).erase i.val) fun j hj => ?_).trans ?_
    · obtain ⟨hne, h⟩ := lollipop_adj.mp hj
      rw [mem_erase, mem_insert, mem_range]
      omega
    · rw [card_erase_of_mem (by rw [mem_insert, mem_range]; omega)]
      have := card_insert_le (k + 1) (range (k + 1))
      rw [card_range] at this
      omega
  · rename_i hi hik
    by_cases hc : i.val < centre k
    · refine (key {i.val - 1, i.val + 1} fun j hj => ?_).trans card_le_two
      obtain ⟨_, h⟩ := lollipop_adj.mp hj
      rw [mem_insert, mem_singleton]
      omega
    · refine (key {centre k} fun j hj => ?_).trans (by simp)
      obtain ⟨_, h⟩ := lollipop_adj.mp hj
      rw [mem_singleton]
      omega

lemma lollipop_maxDegree {k : ℕ} (hk : 3 ≤ k) : (lollipop k).maxDegree = k ^ 2 + 1 := by
  obtain ⟨h1, h2, h3⟩ := order_facts hk
  have hk2 : k + 1 ≤ k ^ 2 + 1 := by
    have := Nat.le_self_pow (n := 2) (by omega) k
    omega
  apply le_antisymm
  · refine maxDegree_le_of_forall_degree_le _ _ fun i => (lollipop_degree_le hk i).trans ?_
    split
    · exact le_rfl
    split
    · exact hk2
    · omega
  · have hc : centre k < order k := by omega
    refine le_trans ?_ ((lollipop k).degree_le_maxDegree ⟨centre k, hc⟩)
    rw [← card_neighborFinset_eq_degree]
    have : (Ico (centre k - 1) (order k)).erase (centre k)
        ⊆ ((lollipop k).neighborFinset ⟨centre k, hc⟩).image (fun j => j.val) := by
      intro m hm
      rw [mem_erase, mem_Ico] at hm
      refine mem_image.mpr ⟨⟨m, hm.2.2⟩, ?_, rfl⟩
      rw [mem_neighborFinset, lollipop_adj]
      refine ⟨Ne.symm hm.1, ?_⟩
      change (centre k ≤ k ∧ m ≤ k) ∨ (m = centre k + 1 ∧ k ≤ centre k ∧ m ≤ centre k) ∨
        (centre k = m + 1 ∧ k ≤ m ∧ centre k ≤ centre k) ∨
        (centre k = centre k ∧ centre k < m) ∨ (m = centre k ∧ centre k < centre k)
      omega
    have h4 := (card_le_card this).trans card_image_le
    rw [card_erase_of_mem (by rw [mem_Ico]; omega), Nat.card_Ico] at h4
    omega

lemma chain_degree_bounds {k : ℕ} (p : Fin k × Fin (k ^ 2 + 1)) :
    k ^ 2 ≤ (chain k).degree p ∧ (chain k).degree p ≤ k ^ 2 + 1 := by
  set C : Finset (Fin k × Fin (k ^ 2 + 1)) := (univ.erase p.2).map
    ⟨fun i => (p.1, i), fun i j h => (Prod.mk.inj h).2⟩ with hC
  have hCc : C.card = k ^ 2 := by
    rw [hC, card_map, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
  have hCn : C ⊆ (chain k).neighborFinset p := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hq
    rw [mem_neighborFinset, chain_adj]
    exact ⟨fun e => (mem_erase.mp hi).1 (congrArg Prod.snd e).symm, Or.inl rfl⟩
  have hrest : ((chain k).neighborFinset p \ C).card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    have key : ∀ a ∈ (chain k).neighborFinset p \ C,
        (p.2.val = 1 ∧ a.2.val = 0 ∧ a.1.val = p.1.val + 1)
          ∨ (a.2.val = 1 ∧ p.2.val = 0 ∧ p.1.val = a.1.val + 1) := by
      intro a ha
      obtain ⟨han, haC⟩ := mem_sdiff.mp ha
      rw [mem_neighborFinset, chain_adj] at han
      refine han.2.resolve_left fun e => haC (Finset.mem_map.mpr ⟨a.2, ?_, ?_⟩)
      · exact mem_erase.mpr ⟨fun h => han.1 (Prod.ext e h.symm), mem_univ _⟩
      · exact Prod.ext e rfl
    have h1 := key a ha
    have h2 := key b hb
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> omega
  rw [← card_neighborFinset_eq_degree]
  have := card_sdiff_add_card_eq_card hCn
  omega

lemma chain_maxDegree {k : ℕ} (hk : 3 ≤ k) : (chain k).maxDegree = k ^ 2 + 1 := by
  apply le_antisymm
  · exact maxDegree_le_of_forall_degree_le _ _ fun p => (chain_degree_bounds p).2
  have hk2 : 1 < k ^ 2 + 1 := by
    have : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  set p : Fin k × Fin (k ^ 2 + 1) := (⟨0, by omega⟩, ⟨1, hk2⟩) with hp
  set q : Fin k × Fin (k ^ 2 + 1) := (⟨1, by omega⟩, 0) with hq
  refine le_trans ?_ ((chain k).degree_le_maxDegree p)
  have : insert q ((univ.erase p.2).map
      ⟨fun i => (p.1, i), fun i j h => (Prod.mk.inj h).2⟩) ⊆ (chain k).neighborFinset p := by
    intro a ha
    rw [mem_neighborFinset, chain_adj]
    rcases mem_insert.mp ha with rfl | ha
    · refine ⟨fun e => ?_, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
      have := congrArg (fun x => x.1.val) e
      simp [hp, hq] at this
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
      exact ⟨fun e => (mem_erase.mp hi).1 (congrArg Prod.snd e).symm, Or.inl rfl⟩
  have h2 := card_le_card this
  rwa [card_insert_of_notMem, card_map, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin, Nat.add_sub_cancel, card_neighborFinset_eq_degree] at h2
  intro h
  obtain ⟨i, _, e⟩ := Finset.mem_map.mp h
  have := congrArg (fun x => x.1.val) e
  simp [hp, hq] at this

lemma chain_degeneracy {k : ℕ} (hk : 3 ≤ k) : degeneracy (chain k) = k ^ 2 := by
  have hk2 : 3 ≤ k ^ 2 := by
    have := Nat.le_self_pow (n := 2) (by omega) k
    omega
  apply le_antisymm
  · refine degeneracy_le fun s hs => ?_
    by_cases h : ∃ x ∈ s, 2 ≤ x.2.val
    · obtain ⟨x, hx, h2⟩ := h
      refine ⟨x, hx, ?_⟩
      set C : Finset (Fin k × Fin (k ^ 2 + 1)) := (univ.erase x.2).map
        ⟨fun i => (x.1, i), fun i j h => (Prod.mk.inj h).2⟩ with hC
      have hsub : s.filter ((chain k).Adj x) ⊆ C := by
        intro a ha
        obtain ⟨_, hxa⟩ := mem_filter.mp ha
        obtain ⟨hne, h⟩ := chain_adj.mp hxa
        have e : x.1 = a.1 := h.resolve_right (by omega)
        exact Finset.mem_map.mpr ⟨a.2, mem_erase.mpr ⟨fun h => hne (Prod.ext e h.symm),
          mem_univ _⟩, Prod.ext e rfl⟩
      refine (card_le_card hsub).trans_eq ?_
      rw [hC, card_map, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
        Nat.add_sub_cancel]
    · push Not at h
      obtain ⟨x, hx⟩ := hs
      refine ⟨x, hx, le_trans ?_ (show 2 ≤ k ^ 2 by omega)⟩
      -- only the two ends of bridges are left: one clique neighbour and one bridge
      refine card_le_two.trans' (card_le_card
        (t := {(x.1, ⟨1 - x.2.val, by omega⟩),
          (if hx0 : x.2.val = 1 then
            (if hk' : x.1.val + 1 < k then (⟨x.1.val + 1, hk'⟩, 0) else x)
          else (⟨x.1.val - 1, by omega⟩, ⟨1, by omega⟩))}) fun a ha => ?_)
      obtain ⟨has, hxa⟩ := mem_filter.mp ha
      obtain ⟨hne, hc⟩ := chain_adj.mp hxa
      have hx2 := h x hx
      have ha2 := h a has
      rw [mem_insert, mem_singleton]
      rcases hc with e | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · refine Or.inl (Prod.ext e.symm (Fin.ext ?_))
        have : x.2.val ≠ a.2.val := fun h => hne (Prod.ext e (Fin.ext h))
        change a.2.val = 1 - x.2.val
        omega
      · right
        have hk' : x.1.val + 1 < k := h3 ▸ a.1.isLt
        rw [dite_eq_left h1, dite_eq_left hk']
        exact Prod.ext (Fin.ext h3) (Fin.ext h2)
      · right
        rw [dite_eq_right (by omega)]
        exact Prod.ext (Fin.ext (show a.1.val = x.1.val - 1 by omega)) (Fin.ext h1)
  · have : NeZero k := ⟨by omega⟩
    have : Nonempty (Fin k × Fin (k ^ 2 + 1)) := ⟨(0, 0)⟩
    obtain ⟨x, _, hx⟩ := isDegenerate_degeneracy (chain k) univ univ_nonempty
    rw [← neighborFinset_eq_filter, card_neighborFinset_eq_degree] at hx
    exact (chain_degree_bounds x).1.trans hx

lemma not_packs_chain {k : ℕ} (hk : 3 ≤ k) : ¬ Packs (lollipop k) (chain k) := by
  obtain ⟨h1, h2, h3⟩ := order_facts hk
  refine not_packs_of_clique (K := univ.filter (fun i : Fin (order k) => i.val < k + 1))
    (fun p hp q hq h => ?_) (fun x => x.1)
    (fun x y h e => chain_adj.mpr ⟨h, Or.inl e⟩) ?_
  · simp only [mem_filter, mem_univ, true_and] at hp hq
    exact lollipop_adj.mpr ⟨Fin.val_ne_of_ne h, Or.inl ⟨by omega, by omega⟩⟩
  · rw [Fin.card_filter_val_lt]
    omega

/-- **The connected counterexample**, for every `k ≥ 3`. -/
theorem connected_counterexample {k : ℕ} (hk : 3 ≤ k) :
    Fintype.card (Fin k × Fin (k ^ 2 + 1)) = Fintype.card (Fin (order k)) ∧
    (chain k).Connected ∧ (lollipop k).Connected ∧
    (chain k).maxDegree = k ^ 2 + 1 ∧ (lollipop k).maxDegree = k ^ 2 + 1 ∧
    degeneracy (chain k) = k ^ 2 ∧ ¬ Packs (lollipop k) (chain k) :=
  ⟨by simp [order], chain_connected (by omega), lollipop_connected hk, chain_maxDegree hk,
    lollipop_maxDegree hk, chain_degeneracy hk, not_packs_chain hk⟩

lemma lollipop_topSum {k : ℕ} (hk : 3 ≤ k) :
    topSum (lollipop k) (k ^ 2) ≤ 2 * k ^ 2 + (k + 1) * (k + 1) + (k ^ 2 + 1) := by
  obtain ⟨h1, h2, h3⟩ := order_facts hk
  have hc : centre k < order k := by omega
  refine topSum_le _ fun s hs => ?_
  set f : Fin (order k) → ℕ := fun i =>
    (if i.val < k + 1 then k + 1 else 0) + (if i = ⟨centre k, hc⟩ then k ^ 2 + 1 else 0) with hf
  have h4 : ∀ i, (lollipop k).degree i ≤ 2 + f i := by
    intro i
    refine (lollipop_degree_le hk i).trans ?_
    simp only [hf, Fin.ext_iff]
    split_ifs <;> omega
  refine (sum_le_sum fun i _ => h4 i).trans ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul]
  have h5 : ∑ i ∈ s, f i ≤ (k + 1) * (k + 1) + (k ^ 2 + 1) := by
    refine (sum_le_sum_of_subset (subset_univ s)).trans (le_of_eq ?_)
    simp only [hf]
    rw [sum_add_distrib, sum_ite_eq' univ, ite_eq_left (mem_univ _), ← sum_filter, sum_const,
      Fin.card_filter_val_lt, smul_eq_mul, min_eq_right (by omega)]
  omega

lemma tendsto_log_div_nat : Tendsto (fun k : ℕ => Real.log k / k) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

/-- **Both ratios of the logarithmic test tend to zero** on the connected examples, for a
logarithm of any fixed base greater than one. -/
theorem connected_ratios_tendsto_zero {base : ℝ} (hbase : 1 < base) :
    Tendsto (fun k : ℕ => (topSum (chain k) ⌈Real.logb base (lollipop k).maxDegree⌉₊ : ℝ)
        / order k) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ => (topSum (lollipop k) (degeneracy (chain k)) : ℝ) / order k)
      atTop (𝓝 0) := by
  have hb : 0 < Real.log base := Real.log_pos hbase
  have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / k) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  constructor
  · have hbound : Tendsto (fun k : ℕ => Real.log 2 / Real.log base * (1 / k)
        + 2 / Real.log base * (Real.log k / k) + 1 / k) atTop (𝓝 0) := by
      have := ((hinv.const_mul (Real.log 2 / Real.log base)).add
        (tendsto_log_div_nat.const_mul (2 / Real.log base))).add hinv
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun k => by positivity) ?_
    filter_upwards [eventually_ge_atTop 3] with k hk
    have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := by linarith
    rw [lollipop_maxDegree hk]
    set r := ⌈Real.logb base ((k ^ 2 + 1 : ℕ) : ℝ)⌉₊ with hr
    have h1 : topSum (chain k) r ≤ r * (k ^ 2 + 1) := by
      refine topSum_le _ fun s hs => (sum_le_card_nsmul _ _ (k ^ 2 + 1)
        fun x _ => (chain_degree_bounds x).2).trans ?_
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ hs
    have h2 : (r : ℝ) ≤ Real.log 2 / Real.log base + 2 / Real.log base * Real.log k + 1 := by
      have h3 : 0 ≤ Real.logb base ((k ^ 2 + 1 : ℕ) : ℝ) :=
        Real.logb_nonneg hbase (by exact_mod_cast Nat.le_add_left 1 (k ^ 2))
      refine (Nat.ceil_lt_add_one h3).le.trans (add_le_add_left ?_ _)
      have h4 : Real.log ((k ^ 2 + 1 : ℕ) : ℝ) ≤ Real.log 2 + 2 * Real.log k := by
        have h5 : ((k ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by
          push_cast
          nlinarith
        refine (Real.log_le_log (by positivity) h5).trans_eq ?_
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        norm_num
      rw [Real.logb]
      refine (div_le_div_of_nonneg_right h4 hb.le).trans_eq ?_
      ring
    have h6 : (topSum (chain k) r : ℝ) / order k ≤ r / k := by
      rw [div_le_div_iff₀ (by unfold order; positivity) hk0]
      have h7 : topSum (chain k) r * k ≤ r * order k := by
        refine (Nat.mul_le_mul_right k h1).trans_eq ?_
        unfold order; ring
      exact_mod_cast h7
    refine h6.trans ((div_le_div_of_nonneg_right h2 hk0.le).trans_eq ?_)
    ring
  · have hbound : Tendsto (fun k : ℕ => (9 : ℝ) * (1 / k)) atTop (𝓝 0) := by
      simpa using hinv.const_mul (9 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun k => by positivity) ?_
    filter_upwards [eventually_ge_atTop 3] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    rw [chain_degeneracy hk]
    have h1 := lollipop_topSum hk
    have h2 : topSum (lollipop k) (k ^ 2) * k ≤ 9 * order k := by
      have h3 : 2 * k ^ 2 + (k + 1) * (k + 1) + (k ^ 2 + 1) ≤ 9 * k ^ 2 := by
        have h4 : 3 * k ≤ k ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hk
        nlinarith
      have h5 := Nat.mul_le_mul_right k (h1.trans h3)
      unfold order
      nlinarith
    rw [mul_one_div, div_le_div_iff₀ (by unfold order; positivity) hk0]
    exact_mod_cast h2

/-- **The logarithmic test fails**: no constants make it sufficient. -/
theorem not_testSufficient_log {base : ℝ} (hbase : 1 < base) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) : ¬ TestSufficient (fun b => ⌈Real.logb base b⌉₊) c₁ c₂ := by
  intro htest
  obtain ⟨h1, h2⟩ := connected_ratios_tendsto_zero hbase
  have e1 := h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / c₁ by positivity))
  have e2 := h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / c₂ by positivity))
  obtain ⟨k, ⟨k1, k2⟩, hk⟩ := ((e1.and e2).and (eventually_ge_atTop 3)).exists
  set e : Fin k × Fin (k ^ 2 + 1) ≃ Fin (order k) := finProdFinEquiv with he
  obtain ⟨G, hG⟩ : ∃ G : SimpleGraph (Fin k × Fin (k ^ 2 + 1)), G = (lollipop k).comap e :=
    ⟨_, rfl⟩
  have hdeg : ∀ x, G.degree x = (lollipop k).degree (e x) := by
    intro x
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine card_equiv e fun y => ?_
    simp [hG]
  have hΔ : G.maxDegree = (lollipop k).maxDegree := by
    apply le_antisymm
    · refine maxDegree_le_of_forall_degree_le _ _ fun x => ?_
      rw [hdeg]; exact degree_le_maxDegree _ _
    · refine maxDegree_le_of_forall_degree_le _ _ fun y => ?_
      have := G.degree_le_maxDegree (e.symm y)
      rwa [hdeg, e.apply_symm_apply] at this
  have hS : ∀ j, topSum G j ≤ topSum (lollipop k) j := by
    intro j
    refine topSum_le _ fun s hs => ?_
    have := le_topSum (lollipop k) (s := s.map e.toEmbedding) (k := j) (by rwa [card_map])
    rw [sum_map] at this
    simpa only [hdeg, Equiv.coe_toEmbedding] using this
  have hn : Fintype.card (Fin k × Fin (k ^ 2 + 1)) = order k := by simp [order]
  have hn0 : (0 : ℝ) < order k := by
    have : 0 < order k := Nat.mul_pos (by omega) (Nat.succ_pos _)
    exact_mod_cast this
  have hpack : Packs G (chain k) := by
    refine htest _ G (chain k) ?_ ?_ ?_
    · rw [hΔ, lollipop_maxDegree hk]
      have : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    · rw [hΔ, hn]
      have h3 := (div_lt_iff₀ hn0).mp k1
      have h4 := mul_lt_mul_of_pos_left h3 hc₁
      rwa [← mul_assoc, mul_one_div_cancel hc₁.ne', one_mul] at h4
    · rw [hn]
      have h3 := (div_lt_iff₀ hn0).mp k2
      have h4 := mul_lt_mul_of_pos_left h3 hc₂
      rw [← mul_assoc, mul_one_div_cancel hc₂.ne', one_mul] at h4
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hc₂.le) h4
      exact_mod_cast hS _
  obtain ⟨f, hf⟩ := hpack
  refine not_packs_chain hk ⟨f.trans e, fun x y hxy h => hf x y hxy ?_⟩
  rw [hG]; exact h

end

end KaulReinigerGraphPacking
