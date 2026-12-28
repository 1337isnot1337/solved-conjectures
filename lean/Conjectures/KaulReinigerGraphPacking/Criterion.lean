import Conjectures.KaulReinigerGraphPacking.Truncation
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The corrected numerical condition and the truncation criterion

The corollary of the extension theorem, the characterisation of the admissible numbers of
terms, and the two families of graphs without a packing.
-/

open Finset Filter Topology

namespace KaulReinigerGraphPacking

open SimpleGraph
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-! ## The corollary -/

/-- The degeneracy of the subgraph of `G` induced by the set `T`. -/
def degeneracyOn (G : SimpleGraph β) (T : Finset β) : ℕ := degeneracy (G.induce (T : Set β))

lemma degeneracyOn_spec (G : SimpleGraph β) (T : Finset β) {r : Finset β} (hr : r ⊆ T)
    (hne : r.Nonempty) : ∃ x ∈ r, (r.filter (G.Adj x)).card ≤ degeneracyOn G T := by
  set r' : Finset (T : Set β) := r.subtype (fun x => x ∈ (T : Set β)) with hr'
  have hne' : r'.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, hr hx⟩, by simpa [hr'] using hx⟩
  obtain ⟨x, hx, hc⟩ := isDegenerate_degeneracy (G.induce (T : Set β)) r' hne'
  refine ⟨x.1, by simpa [hr'] using hx, le_trans ?_ hc⟩
  refine le_trans ?_ (card_map (Function.Embedding.subtype (fun x => x ∈ (T : Set β)))).le
  refine card_le_card fun y hy => ?_
  obtain ⟨hyr, hxy⟩ := mem_filter.mp hy
  refine Finset.mem_map.mpr ⟨⟨y, hr hyr⟩, mem_filter.mpr ⟨by simpa [hr'] using hyr, ?_⟩, rfl⟩
  simpa using hxy

lemma degeneracyOn_le_card (G : SimpleGraph β) (T : Finset β) : degeneracyOn G T ≤ T.card := by
  refine degeneracy_le fun s ⟨x, hx⟩ => ⟨x, hx, ?_⟩
  refine (card_filter_le _ _).trans ((card_le_univ s).trans ?_)
  simp

lemma degeneracyOn_le_maxDegree (G : SimpleGraph β) (T : Finset β) :
    degeneracyOn G T ≤ G.maxDegree := by
  refine degeneracy_le fun s ⟨x, hx⟩ => ⟨x, hx, ?_⟩
  refine le_trans ?_ (G.degree_le_maxDegree x.1)
  refine le_trans ?_ (card_le_card_of_injOn (s := s.filter ((G.induce (T : Set β)).Adj x))
    (t := G.neighborFinset x.1) (fun y => y.1) (fun y hy => ?_) Subtype.val_injective.injOn)
  · exact le_rfl
  · rw [mem_coe, mem_neighborFinset]
    simpa using (mem_filter.mp hy).2

/-- **Corollary.** With `τ` the degeneracy of `G[T]` and `a = Δ(H)`, either `dτ ≤ n/10` or
`aτ + |T| ≤ n` suffices for a packing, under the hypotheses `A, B ≤ n/128`. -/
theorem packs_of_short_sums (G : SimpleGraph β) (H : SimpleGraph α)
    (hcard : Fintype.card α = Fintype.card β) (hb : 2 ≤ G.maxDegree)
    (hd1 : 1 ≤ degeneracy H)
    (hA : 128 * topSum H ⌈Real.log G.maxDegree⌉₊ ≤ Fintype.card α)
    (hB : 128 * topSum G (degeneracy H) ≤ Fintype.card α)
    (h : 10 * (degeneracy H * degeneracyOn G (bigSet G (degeneracy H))) ≤ Fintype.card α ∨
      H.maxDegree * degeneracyOn G (bigSet G (degeneracy H))
        + (bigSet G (degeneracy H)).card ≤ Fintype.card α) :
    Packs G H := by
  set n := Fintype.card α with hn
  set d := degeneracy H with hd
  set T := bigSet G d with hT
  set τ := degeneracyOn G T with hτ
  set B := topSum G d with hBdef
  obtain ⟨e1, e2, he⟩ := exists_adj_of_degeneracy_pos hd1
  have : Nonempty α := ⟨e1⟩
  have hTd : T.card ≤ d := card_bigSet_le G hd1
  have hdeg : IsDegenerate H d := isDegenerate_degeneracy H
  have hdA : d ≤ topSum H ⌈Real.log G.maxDegree⌉₊ := by
    have h2 : d ≤ H.maxDegree := degeneracy_le (isDegenerate_maxDegree H)
    obtain ⟨z, hz⟩ := H.exists_maximal_degree_vertex
    have hℓ : 1 ≤ ⌈Real.log G.maxDegree⌉₊ := by
      refine Nat.one_le_ceil_iff.mpr (Real.log_pos ?_)
      exact_mod_cast (show 1 < G.maxDegree by omega)
    have h3 := le_topSum H (s := {z}) (k := ⌈Real.log G.maxDegree⌉₊)
      (by rw [card_singleton]; exact hℓ)
    rw [sum_singleton, ← hz] at h3
    exact h2.trans h3
  set b0 := (Tᶜ).sup (fun y => G.degree y) with hb0
  have hb0le : ∀ y ∉ T, G.degree y ≤ b0 := fun y hy =>
    Finset.le_sup (f := fun y => G.degree y) (mem_compl.mpr hy)
  have hdb0 : d * b0 ≤ B := by
    rcases (Tᶜ).eq_empty_or_nonempty with h | h
    · simp [hb0, h]
    obtain ⟨y, hy, hyb⟩ := exists_mem_eq_sup _ h (fun y => G.degree y)
    have : ¬ B < d * G.degree y := fun c =>
      mem_compl.mp hy (mem_filter.mpr ⟨mem_univ _, c⟩)
    rw [hb0, hyb]
    omega
  have key : ∀ P : Finset α, ∀ a : ℕ, (∀ x ∈ P, H.degree x ≤ a) → T.card + τ * a ≤ P.card →
      4 * (a * b0) ≤ n → Packs G H := by
    intro P a hP hroom h4
    obtain ⟨ψ, h1, _, h3⟩ := greedy H G P ∅ (fun _ => e1) (PartialPack.empty _ _ _) T
      (disjoint_empty_left _) (by
        intro r hr hne
        obtain ⟨x, hx, hc⟩ := degeneracyOn_spec G T hr hne
        refine ⟨x, hx, fun g' _ _ hg'P => ?_⟩
        rw [empty_union]
        refine exists_free H G P _ g' x ?_
        have h2 : (r.erase x).card < T.card :=
          (card_lt_card (erase_ssubset hx)).trans_le (card_le_card hr)
        have h5 : ∑ y ∈ (r.erase x).filter (G.Adj x), H.degree (g' y) ≤ τ * a := by
          have h6 : ((r.erase x).filter (G.Adj x)).card ≤ τ :=
            (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans hc
          refine le_trans (sum_le_card_nsmul _ _ a fun y hy => ?_) ?_
          · exact hP _ (hg'P y (mem_filter.mp hy).1)
          · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ h6
        omega)
    rw [empty_union] at h1
    obtain ⟨f, hf, _⟩ := extends_of_short_sums G H hcard hb hd1 hA hB ψ h1 (by
      intro y hy
      have h5 : ∑ v ∈ T.filter (G.Adj y), H.degree (ψ v) ≤ b0 * a := by
        refine le_trans (sum_le_card_nsmul _ _ a fun v hv => hP _ (h3 v (mem_filter.mp hv).1)) ?_
        rw [smul_eq_mul]
        refine Nat.mul_le_mul_right _ (le_trans (card_le_card fun v hv => ?_) (hb0le y hy))
        rw [mem_neighborFinset]
        exact (mem_filter.mp hv).2
      rw [mul_comm b0] at h5
      change 4 * ∑ v ∈ T.filter (G.Adj y), H.degree (ψ v) ≤ n
      omega)
    exact ⟨f, hf⟩
  have hτd : τ ≤ d := (degeneracyOn_le_card G T).trans hTd
  have case1 : 10 * (d * τ) ≤ n → Packs G H := by
    intro h10
    refine key (univ.filter (fun x => H.degree x ≤ 4 * d)) (4 * d)
      (fun x hx => (mem_filter.mp hx).2) ?_ ?_
    · have h2 : n ≤ 2 * (univ.filter (fun x => H.degree x ≤ 4 * d)).card := by
        have h3 := card_filter_add_card_filter_not (s := (univ : Finset α))
          (fun x => H.degree x ≤ 4 * d)
        have h4 : (univ.filter (fun x => ¬ H.degree x ≤ 4 * d)).card * (4 * d + 1)
            ≤ 2 * d * n := by
          rw [← smul_eq_mul, ← sum_const]
          refine le_trans (le_trans (sum_le_sum fun x hx => ?_)
            (sum_le_sum_of_subset (filter_subset _ _))) hdeg.sum_degree_le
          exact Nat.lt_of_not_le (mem_filter.mp hx).2
        rw [card_univ, ← hn] at h3
        have h5 : 2 * (univ.filter (fun x => ¬ H.degree x ≤ 4 * d)).card ≤ n := by
          refine Nat.le_of_mul_le_mul_right (c := 2 * d) ?_ (by omega)
          nlinarith
        omega
      have h6 : τ * (4 * d) = 4 * (d * τ) := by ring
      have : 0 < n := Fintype.card_pos
      omega
    · have : 4 * d * b0 = 4 * (d * b0) := by ring
      omega
  rcases h with h | h
  · exact case1 h
  by_cases ha : 32 * d < H.maxDegree
  · refine case1 ?_
    have h2 : 32 * d * τ ≤ H.maxDegree * τ := Nat.mul_le_mul_right _ ha.le
    have h3 : 32 * (d * τ) = 32 * d * τ := by ring
    omega
  · refine key univ H.maxDegree (fun x _ => H.degree_le_maxDegree x) ?_ ?_
    · rw [card_univ, mul_comm τ]
      omega
    · have h2 : H.maxDegree * b0 ≤ 32 * d * b0 := Nat.mul_le_mul_right _ (not_lt.mp ha)
      have h3 : 32 * d * b0 = 32 * (d * b0) := by ring
      omega

/-- For example `d² ≤ n/10` suffices. -/
theorem packs_of_short_sums_sq (G : SimpleGraph β) (H : SimpleGraph α)
    (hcard : Fintype.card α = Fintype.card β) (hb : 2 ≤ G.maxDegree)
    (hd1 : 1 ≤ degeneracy H)
    (hA : 128 * topSum H ⌈Real.log G.maxDegree⌉₊ ≤ Fintype.card α)
    (hB : 128 * topSum G (degeneracy H) ≤ Fintype.card α)
    (h : 10 * degeneracy H ^ 2 ≤ Fintype.card α) : Packs G H := by
  refine packs_of_short_sums G H hcard hb hd1 hA hB (Or.inl (le_trans ?_ h))
  rw [pow_two]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    ((degeneracyOn_le_card G _).trans (card_bigSet_le G hd1)))

/-- The degree-product bound `(a+1)(b+1) ≤ n+1` implies the second condition. -/
theorem second_condition_of_degree_product (G : SimpleGraph β) (H : SimpleGraph α)
    (hd1 : 1 ≤ degeneracy H)
    (h : (H.maxDegree + 1) * (G.maxDegree + 1) ≤ Fintype.card α + 1) :
    H.maxDegree * degeneracyOn G (bigSet G (degeneracy H))
      + (bigSet G (degeneracy H)).card ≤ Fintype.card α := by
  have h1 := degeneracyOn_le_maxDegree G (bigSet G (degeneracy H))
  have h2 : (bigSet G (degeneracy H)).card ≤ H.maxDegree :=
    (card_bigSet_le G hd1).trans (degeneracy_le (isDegenerate_maxDegree H))
  have h3 := Nat.mul_le_mul_left H.maxDegree h1
  nlinarith

/-! ## Averaging the degree sum -/

lemma mul_topSum_le (J : SimpleGraph α) {r b : ℕ} (hrb : r ≤ b) :
    r * topSum J b ≤ b * topSum J r := by
  obtain ⟨s, hs, hsum⟩ := exists_topSum J b
  rcases le_total s.card r with h | h
  · rw [← hsum]
    exact Nat.mul_le_mul hrb (le_topSum J h)
  obtain ⟨t, ht, hmax⟩ := (s.powersetCard r).exists_max_image (fun t => ∑ x ∈ t, J.degree x)
    (powersetCard_nonempty.mpr h)
  obtain ⟨hts, htc⟩ := mem_powersetCard.mp ht
  have hex : ∀ x ∈ s \ t, ∀ y ∈ t, J.degree x ≤ J.degree y := by
    intro x hx y hy
    obtain ⟨hxs, hxt⟩ := mem_sdiff.mp hx
    have hxe : x ∉ t.erase y := fun h => hxt (mem_of_mem_erase h)
    have h2 := hmax (insert x (t.erase y)) (mem_powersetCard.mpr ⟨by
      refine insert_subset hxs ((erase_subset _ _).trans hts), by
      rw [card_insert_of_notMem hxe, card_erase_add_one hy, htc]⟩)
    rw [sum_insert hxe] at h2
    have h3 := sum_erase_add t (fun x => J.degree x) hy
    omega
  have h2 : r * ∑ x ∈ s \ t, J.degree x ≤ (s \ t).card * ∑ y ∈ t, J.degree y := by
    have h3 : ∑ x ∈ s \ t, ∑ _y ∈ t, J.degree x ≤ ∑ _x ∈ s \ t, ∑ y ∈ t, J.degree y :=
      sum_le_sum fun x hx => sum_le_sum fun y hy => hex x hx y hy
    simpa only [sum_const, smul_eq_mul, htc, ← mul_sum] using h3
  have h4 := sum_sdiff (f := fun x => J.degree x) hts
  have h5 := card_sdiff_add_card_eq_card hts
  have h6 := le_topSum J htc.le
  rw [← hsum, ← h4]
  calc r * (∑ x ∈ s \ t, J.degree x + ∑ x ∈ t, J.degree x)
      ≤ (s \ t).card * (∑ y ∈ t, J.degree y) + r * ∑ x ∈ t, J.degree x := by
        rw [mul_add]; exact Nat.add_le_add_right h2 _
    _ = s.card * ∑ y ∈ t, J.degree y := by rw [← add_mul, ← h5, htc]
    _ ≤ b * topSum J r := Nat.mul_le_mul hs h6

/-! ## The disjoint cliques -/

/-- `b` disjoint cliques of order `D + 1`. -/
def cliques (b D : ℕ) : SimpleGraph (Fin b × Fin (D + 1)) :=
  SimpleGraph.fromRel fun p q => p.1 = q.1

/-- A clique on the set `K`, all other vertices isolated. -/
def cliqueOn (K : Finset β) : SimpleGraph β := SimpleGraph.fromRel fun p q => p ∈ K ∧ q ∈ K

lemma cliques_adj {b D : ℕ} {p q : Fin b × Fin (D + 1)} :
    (cliques b D).Adj p q ↔ p ≠ q ∧ p.1 = q.1 := by
  simp only [cliques, fromRel_adj]
  exact and_congr_right fun _ => ⟨fun h => h.elim id Eq.symm, Or.inl⟩

lemma cliqueOn_adj {K : Finset β} {p q : β} : (cliqueOn K).Adj p q ↔ p ≠ q ∧ p ∈ K ∧ q ∈ K := by
  simp only [cliqueOn, fromRel_adj]
  exact and_congr_right fun _ => ⟨fun h => h.elim id And.symm, Or.inl⟩

/-- A clique of order larger than `k` cannot be packed with a graph whose vertex set is
covered by `k` cliques. -/
lemma not_packs_of_clique {G : SimpleGraph β} {H : SimpleGraph α} {K : Finset β}
    (hK : ∀ p ∈ K, ∀ q ∈ K, p ≠ q → G.Adj p q) {k : ℕ} (c : α → Fin k)
    (hc : ∀ x y, x ≠ y → c x = c y → H.Adj x y) (hk : k < K.card) : ¬ Packs G H := by
  rintro ⟨f, hf⟩
  obtain ⟨p, hp, q, hq, hpq, h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := K) (t := univ) (f := fun p => c (f.symm p)) (by simpa using hk) (by simp)
  have h2 := hc _ _ (fun e => hpq (f.symm.injective e)) h
  refine hf _ _ h2 ?_
  simpa using hK p hp q hq hpq

lemma cliques_degree (b D : ℕ) (p : Fin b × Fin (D + 1)) : (cliques b D).degree p = D := by
  have h : (cliques b D).neighborFinset p
      = (univ.erase p.2).map ⟨fun i => (p.1, i), fun i j h => (Prod.mk.inj h).2⟩ := by
    ext q
    simp only [mem_neighborFinset, cliques_adj, Finset.mem_map, mem_erase, mem_univ, and_true,
      ]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨q.2, fun h => h1 (Prod.ext h2 h.symm), Prod.ext h2 rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨fun h => hi (congrArg Prod.snd h).symm, rfl⟩
  rw [← card_neighborFinset_eq_degree, h, card_map, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin, Nat.add_sub_cancel]

lemma cliqueOn_degree (K : Finset β) (p : β) :
    (cliqueOn K).degree p = if p ∈ K then K.card - 1 else 0 := by
  rw [← card_neighborFinset_eq_degree]
  split
  · rename_i hp
    rw [← card_erase_of_mem hp]
    congr 1
    ext q
    rw [mem_neighborFinset, cliqueOn_adj, mem_erase, ne_comm]
    tauto
  · rename_i hp
    rw [card_eq_zero]
    ext q
    simp [cliqueOn_adj, hp]

lemma cliqueOn_maxDegree {K : Finset β} {b : ℕ} (hK : K.card = b + 1) :
    (cliqueOn K).maxDegree = b := by
  apply le_antisymm
  · refine maxDegree_le_of_forall_degree_le _ _ fun p => ?_
    rw [cliqueOn_degree]
    split <;> omega
  · obtain ⟨p, hp⟩ := card_pos.mp (show 0 < K.card by omega)
    refine le_trans ?_ ((cliqueOn K).degree_le_maxDegree p)
    rw [cliqueOn_degree, ite_eq_left hp]
    omega

lemma cliqueOn_sum_degree {K : Finset β} {b : ℕ} (hK : K.card = b + 1) (s : Finset β) :
    ∑ p ∈ s, (cliqueOn K).degree p = (s ∩ K).card * b := by
  simp only [cliqueOn_degree, hK, Nat.add_sub_cancel]
  rw [sum_ite_mem, sum_const, smul_eq_mul]

lemma exists_cliqueSet (b D : ℕ) (hb : 1 ≤ b) (hD : b ≤ D) :
    ∃ K : Finset (Fin b × Fin (D + 1)), K.card = b + 1 := by
  obtain ⟨K, _, hK⟩ := exists_subset_card_eq (s := (univ : Finset (Fin b × Fin (D + 1))))
    (n := b + 1) (by
      rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      calc b + 1 ≤ D + 1 := by omega
        _ ≤ b * (D + 1) := Nat.le_mul_of_pos_left _ hb)
  exact ⟨K, hK⟩

lemma cliques_not_packs {b D : ℕ} {K : Finset (Fin b × Fin (D + 1))} (hK : K.card = b + 1) :
    ¬ Packs (cliqueOn K) (cliques b D) := by
  refine not_packs_of_clique (K := K) (fun p hp q hq h => cliqueOn_adj.mpr ⟨h, hp, hq⟩)
    (fun x => x.1) (fun x y h e => cliques_adj.mpr ⟨h, e⟩) ?_
  omega

lemma cliques_topSum (b D r : ℕ) : topSum (cliques b D) r ≤ r * D := by
  refine topSum_le _ fun s hs => ?_
  simp only [cliques_degree, sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hs

lemma cliqueOn_topSum {K : Finset β} {b k : ℕ} (hK : K.card = b + 1) :
    topSum (cliqueOn K) k ≤ (b + 1) * b := by
  refine topSum_le _ fun s _ => ?_
  rw [cliqueOn_sum_degree hK, ← hK]
  exact Nat.mul_le_mul_right _ (card_le_card inter_subset_right)

/-! ## The criterion for the number of terms -/

/-- The truncated test with `r(b)` terms and constants `c₁, c₂` is sufficient for packing. -/
def TestSufficient (r : ℕ → ℕ) (c₁ c₂ : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G H : SimpleGraph V), 2 ≤ G.maxDegree →
    c₁ * topSum H (r G.maxDegree) < Fintype.card V →
    c₂ * topSum G (degeneracy H) < Fintype.card V → Packs G H

/-- **Proposition.** Some positive constants make the test with `r(b)` terms sufficient if and
only if `r(b)/b` is bounded below on `b ≥ 2`. -/
theorem exists_testSufficient_iff (r : ℕ → ℕ) (hr : ∀ b, 2 ≤ b → 1 ≤ r b ∧ r b ≤ b) :
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ TestSufficient r c₁ c₂) ↔
      ∃ η : ℝ, 0 < η ∧ ∀ b, 2 ≤ b → η ≤ (r b : ℝ) / b := by
  constructor
  swap
  · rintro ⟨η, hη, h⟩
    refine ⟨2 / η, 2, by positivity, by norm_num, fun V _ _ G H hb h1 h2 => ?_⟩
    refine packs_of_topSum_lt G H rfl (degeneracy H) (isDegenerate_degeneracy H) ?_
    set b := G.maxDegree with hbdef
    have hbR : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have h3 := mul_topSum_le H (hr b hb).2
    have h4 : η * topSum H b ≤ topSum H (r b) := by
      have h5 := (le_div_iff₀ hbR).mp (h b hb)
      have h6 : (r b : ℝ) * topSum H b ≤ b * topSum H (r b) := by exact_mod_cast h3
      have h7 := mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α := ℝ) (topSum H b))
      refine le_of_mul_le_mul_left ?_ hbR
      nlinarith
    have h8 : 2 * (topSum H b : ℝ) ≤ 2 / η * topSum H (r b) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη]
      nlinarith
    have h9 : (topSum H b : ℝ) + topSum G (degeneracy H) < Fintype.card V := by linarith
    exact_mod_cast h9
  · rintro ⟨c₁, c₂, hc₁, hc₂, htest⟩
    by_contra hη
    push Not at hη
    obtain ⟨N, hN⟩ := exists_nat_gt (c₂ + 1)
    -- a positive lower bound for `r b / b` over the finitely many small `b`
    have hsmall : ∃ η : ℝ, 0 < η ∧ ∀ b, 2 ≤ b → b ≤ N + 1 → η ≤ (r b : ℝ) / b := by
      refine ⟨1 / (N + 1), by positivity, fun b hb hbN => ?_⟩
      have h1 : (1 : ℝ) ≤ r b := by exact_mod_cast (hr b hb).1
      have h2 : (b : ℝ) ≤ N + 1 := by exact_mod_cast hbN
      have h3 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
      exact div_le_div₀ (by positivity) h1 h3 h2
    obtain ⟨η₀, hη₀, hs⟩ := hsmall
    obtain ⟨b, hb, hrb⟩ := hη (min η₀ (1 / c₁)) (lt_min hη₀ (by positivity))
    have hbN : N + 1 < b := by
      by_contra h
      exact absurd (hs b hb (not_lt.mp h)) (not_le.mpr (hrb.trans_le (min_le_left _ _)))
    have hbR : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hbb : b ≤ b ^ 2 := by rw [pow_two]; exact Nat.le_mul_self b
    obtain ⟨K, hK⟩ := exists_cliqueSet b (b ^ 2) (by omega) hbb
    have hn : Fintype.card (Fin b × Fin (b ^ 2 + 1)) = b * (b ^ 2 + 1) := by simp
    refine cliques_not_packs hK (htest _ (cliqueOn K) (cliques b (b ^ 2))
      (by rw [cliqueOn_maxDegree hK]; exact hb) ?_ ?_)
    · rw [cliqueOn_maxDegree hK, hn]
      have h1 : (topSum (cliques b (b ^ 2)) (r b) : ℝ) ≤ r b * (b : ℝ) ^ 2 := by
        exact_mod_cast cliques_topSum b (b ^ 2) (r b)
      have h2 : c₁ * r b < b := by
        have h3 := (div_lt_iff₀ hbR).mp (hrb.trans_le (min_le_right _ _))
        have h4 := mul_lt_mul_of_pos_left h3 hc₁
        rwa [← mul_assoc, mul_one_div_cancel hc₁.ne', one_mul] at h4
      have h5 := mul_le_mul_of_nonneg_left h1 hc₁.le
      have h6 := mul_le_mul_of_nonneg_right h2.le (sq_nonneg (b : ℝ))
      push_cast
      nlinarith
    · rw [hn]
      have h1 : (topSum (cliqueOn K) (degeneracy (cliques b (b ^ 2))) : ℝ) ≤ ((b : ℝ) + 1) * b := by
        exact_mod_cast cliqueOn_topSum (k := degeneracy (cliques b (b ^ 2))) hK
      have h2 : c₂ + 1 < b := by
        have : (N : ℝ) + 1 < b := by exact_mod_cast hbN
        linarith
      have h3 := mul_le_mul_of_nonneg_left h1 hc₂.le
      have h4 : c₂ * ((b : ℝ) + 1) < (b : ℝ) ^ 2 + 1 := by
        have h5 := mul_le_mul_of_nonneg_right (show c₂ ≤ (b : ℝ) - 1 by linarith)
          (show (0 : ℝ) ≤ b + 1 by positivity)
        nlinarith
      have h6 := mul_lt_mul_of_pos_right h4 hbR
      push_cast
      nlinarith

/-- In the disjoint cliques the degeneracy is `D`. -/
lemma degeneracy_cliques {b D : ℕ} (hb : 1 ≤ b) : degeneracy (cliques b D) = D := by
  apply le_antisymm
  · refine degeneracy_le fun s ⟨x, hx⟩ => ⟨x, hx, ?_⟩
    exact (filter_adj_card_le_degree _ _ _).trans_eq (cliques_degree b D x)
  · have : NeZero b := ⟨by omega⟩
    have : Nonempty (Fin b × Fin (D + 1)) := ⟨(0, 0)⟩
    obtain ⟨x, _, hx⟩ := isDegenerate_degeneracy (cliques b D) univ univ_nonempty
    rwa [← neighborFinset_eq_filter, card_neighborFinset_eq_degree, cliques_degree] at hx

/-- In the disjoint-clique example `d τ / n = bD / (b(D+1))`: here `τ` is exactly `b`. -/
lemma degeneracyOn_bigSet_cliques {b D : ℕ} (hb : 1 ≤ b) (hD : b + 1 < D)
    {K : Finset (Fin b × Fin (D + 1))} (hK : K.card = b + 1) :
    degeneracyOn (cliqueOn K) (bigSet (cliqueOn K) (degeneracy (cliques b D))) = b := by
  rw [degeneracy_cliques hb]
  have hB : topSum (cliqueOn K) D = (b + 1) * b := by
    refine le_antisymm (cliqueOn_topSum hK) ?_
    have := le_topSum (cliqueOn K) (s := K) (k := D) (by omega)
    rwa [cliqueOn_sum_degree hK, inter_self, hK] at this
  have hT : bigSet (cliqueOn K) D = K := by
    ext p
    simp only [bigSet, mem_filter, mem_univ, true_and, hB, cliqueOn_degree, hK,
      Nat.add_sub_cancel]
    split
    · rename_i hp
      exact iff_of_true (Nat.mul_lt_mul_of_pos_right hD (by omega)) hp
    · rename_i hp
      exact iff_of_false (by simp) hp
  rw [hT]
  apply le_antisymm
  · exact (degeneracyOn_le_maxDegree _ _).trans_eq (cliqueOn_maxDegree hK)
  · obtain ⟨x, hx, h⟩ := degeneracyOn_spec (cliqueOn K) K Subset.rfl
      (card_pos.mp (by omega))
    have : K.filter ((cliqueOn K).Adj x) = K.erase x := by
      ext y
      rw [mem_filter, mem_erase, cliqueOn_adj, ne_comm]
      tauto
    rw [this, card_erase_of_mem hx, hK, Nat.add_sub_cancel] at h
    exact h

/-- **Even adding `u(dτ) = o(n)` to the test leaves these counterexamples**: along `D = b²`,
where `d = D` and `τ = b`, one has `u(bD)/n → 0` for every `u(t) = o(t)`. -/
theorem tendsto_o_cliques (u : ℕ → ℝ) (hu : u =o[atTop] fun t => (t : ℝ)) :
    Tendsto (fun b : ℕ => u (b * b ^ 2) / (b * (b ^ 2 + 1) : ℕ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun b : ℕ => b * b ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun b => by
      rcases Nat.eq_zero_or_pos b with h | h
      · simp [h]
      · exact Nat.le_mul_of_pos_right _ (pow_pos h 2)) tendsto_id
  have h2 := (hu.comp_tendsto h1).trans_isBigO
    (show (fun b : ℕ => ((b * b ^ 2 : ℕ) : ℝ)) =O[atTop]
      fun b : ℕ => ((b * (b ^ 2 + 1) : ℕ) : ℝ) from
      Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun b => by
        simp only [Real.norm_natCast, one_mul]
        exact_mod_cast Nat.mul_le_mul_left b (Nat.le_succ _)))
  exact h2.tendsto_div_nhds_zero

end

end KaulReinigerGraphPacking
