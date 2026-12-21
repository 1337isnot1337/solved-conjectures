module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/GraphMatching.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66GraphBasic

/-! The matching and star obstructions in the edge tests of §6. -/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace Erdos66

variable {V Ω : Type*}

/-- Distinct edges are distinct two-element subsets. -/
structure TwoGraph (G : Finset (Finset V)) (U : Finset V) : Prop where
  contained : ∀ e ∈ G, e ⊆ U
  pair : ∀ e ∈ G, e.card = 2

def presentEdges (G : Finset (Finset V)) (C : Finset V) : Finset (Finset V) :=
  G.filter (· ⊆ C)

def incidentEdges (G : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  G.filter (v ∈ ·)

def graphMean (G : Finset (Finset V)) (p : V → ℝ) : ℝ :=
  ∑ e ∈ G, ∏ v ∈ e, p v

def neighborMass (G : Finset (Finset V)) (p : V → ℝ) (v : V) : ℝ :=
  ∑ e ∈ incidentEdges G v, ∏ u ∈ e.erase v, p u

def HasMatching (G : Finset (Finset V)) (t : ℕ) : Prop :=
  ∃ M ∈ G.powersetCard t, Set.PairwiseDisjoint (M : Set (Finset V)) id

def HasStar (G : Finset (Finset V)) (U : Finset V) (t : ℕ) : Prop :=
  ∃ v ∈ U, t ≤ (incidentEdges G v).card

variable {s : Finset Ω} {w : Ω → ℝ} {chosen : Ω → Finset V}
    {U : Finset V} {p : V → ℝ} {G : Finset (Finset V)}

theorem SelectionLaw.mass_subset (law : SelectionLaw s w chosen U p) {T : Finset V}
    (ht : T ⊆ U) :
    eventMass s w (fun ω ↦ T ⊆ chosen ω) = ∏ v ∈ T, p v := by
  unfold eventMass
  rw [← law.joint _ ht]
  exact sum_congr (filter_congr_decidable s (fun ω ↦ T ⊆ chosen ω) _) (fun _ _ ↦ rfl)

theorem TwoGraph.subgraph (h : TwoGraph G U) {G' : Finset (Finset V)} (h' : G' ⊆ G) :
    TwoGraph G' U :=
  ⟨fun e he ↦ h.contained e (h' he), fun e he ↦ h.pair e (h' he)⟩

theorem TwoGraph.present (h : TwoGraph G U) (C : Finset V) : TwoGraph (presentEdges G C) U :=
  h.subgraph (filter_subset _ _)

theorem TwoGraph.incident_disjoint (h : TwoGraph G U) {v : V} {e f : Finset V}
    (he : e ∈ incidentEdges G v) (hf : f ∈ incidentEdges G v) (hne : e ≠ f) :
    Disjoint (e.erase v) (f.erase v) := by
  obtain ⟨heG, hve⟩ := mem_filter.mp he
  obtain ⟨hfG, hvf⟩ := mem_filter.mp hf
  obtain ⟨x, hx⟩ := card_eq_one.mp
    (show (e.erase v).card = 1 by rw [card_erase_of_mem hve, h.pair e heG])
  obtain ⟨y, hy⟩ := card_eq_one.mp
    (show (f.erase v).card = 1 by rw [card_erase_of_mem hvf, h.pair f hfG])
  have hxy : x ≠ y := by
    intro eq
    apply hne
    rw [← insert_erase hve, ← insert_erase hvf, hx, hy, eq]
  rw [hx, hy]
  simpa using hxy

theorem TwoGraph.incidence_identity (h : TwoGraph G U) (p : V → ℝ) :
    (∑ v ∈ U, p v * neighborMass G p v) = 2 * graphMean G p := by
  calc
    _ = ∑ v ∈ U, ∑ e ∈ G with v ∈ e, ∏ x ∈ e, p x := by
      refine sum_congr rfl fun v _ ↦ ?_
      unfold neighborMass incidentEdges
      rw [mul_sum]
      exact sum_congr rfl fun e he ↦ mul_prod_erase e p (mem_filter.mp he).2
    _ = _ := by
      rw [incidence_sum h.contained, graphMean, mul_sum]
      refine sum_congr rfl fun e he ↦ ?_
      rw [h.pair e he, Nat.cast_ofNat]

/-- Endpoints of a maximum matching meet every edge. -/
theorem TwoGraph.matching_cover (h : TwoGraph G U) :
    ∃ M ⊆ G, Set.PairwiseDisjoint (M : Set (Finset V)) id ∧
      G ⊆ (M.biUnion id).biUnion (incidentEdges G) := by
  let A := G.powerset.filter (fun M : Finset (Finset V) ↦ Set.PairwiseDisjoint (M : Set (Finset V)) id)
  have h0 : ∅ ∈ A := by simp [A]
  obtain ⟨M, hM, hmax⟩ := exists_max_image A card ⟨∅, h0⟩
  obtain ⟨hsub, hdis⟩ := mem_filter.mp hM
  have hMG := mem_powerset.mp hsub
  refine ⟨M, hMG, hdis, ?_⟩
  intro e he
  have hc : ¬Disjoint e (M.biUnion id) := by
    intro hd
    have hem : e ∉ M := by
      intro hem'
      have hpos : 0 < e.card := by rw [h.pair e he]; decide
      obtain ⟨v, hv⟩ := card_pos.mp hpos
      exact disjoint_left.mp hd hv (mem_biUnion.mpr ⟨e, hem', hv⟩)
    have hin : insert e M ∈ A := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he hMG), ?_⟩
      rw [coe_insert]
      exact hdis.insert_of_notMem hem ((disjoint_biUnion_right _ _ _).mp hd)
    have hle := hmax (insert e M) hin
    rw [card_insert_of_notMem hem] at hle
    exact Nat.not_succ_le_self _ hle
  obtain ⟨v, hv, hvM⟩ := not_disjoint_iff.mp hc
  exact mem_biUnion.mpr ⟨v, hvM, mem_filter.mpr ⟨he, hv⟩⟩

theorem TwoGraph.few_edges (h : TwoGraph G U) {t : ℕ} (ht : 0 < t)
    (hm : ¬HasMatching G t) (hs : ¬HasStar G U t) :
    G.card < 2 * t ^ 2 := by
  obtain ⟨M, hMG, hdis, hcov⟩ := h.matching_cover
  have hmt : M.card < t := by
    by_contra! hle
    obtain ⟨N, hN⟩ := powersetCard_nonempty.mpr hle
    obtain ⟨hn, hc⟩ := mem_powersetCard.mp hN
    exact hm ⟨N, mem_powersetCard.mpr ⟨hn.trans hMG, hc⟩,
      fun _ he _ hf ↦ hdis (hn he) (hn hf)⟩
  have hc : (M.biUnion id).card = 2 * M.card := by
    rw [card_biUnion hdis]
    simp only [id_eq]
    rw [sum_const_nat (m := 2) (fun e he ↦ h.pair e (hMG he)), Nat.mul_comm]
  have hU : M.biUnion id ⊆ U := biUnion_subset.mpr fun e he ↦ h.contained e (hMG he)
  calc
    G.card ≤ _ := card_le_card hcov
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _v ∈ M.biUnion id, t := sum_le_sum fun v hv ↦
      (lt_of_not_ge (fun hge ↦ hs ⟨v, hU hv, hge⟩)).le
    _ = 2 * M.card * t := by rw [sum_const, smul_eq_mul, hc]
    _ < 2 * t ^ 2 := by
      rw [sq, ← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hmt (by decide)) ht

/-- Bound the probability of any t disjoint selected edges, including the factorial. -/
theorem SelectionLaw.matching_le (law : SelectionLaw s w chosen U p)
    (h : TwoGraph G U) (t : ℕ) :
    eventMass s w (fun ω ↦ HasMatching (presentEdges G (chosen ω)) t) ≤
      graphMean G p ^ t / (t.factorial : ℝ) := by
  let A := (G.powersetCard t).filter (fun M : Finset (Finset V) ↦ Set.PairwiseDisjoint (M : Set (Finset V)) id)
  let B := fun (M : Finset (Finset V)) (ω : Ω) ↦ M.biUnion id ⊆ chosen ω
  have h0 : ∀ e ∈ G, 0 ≤ ∏ v ∈ e, p v := fun e he ↦
    prod_nonneg fun v hv ↦ law.prob_nonneg v (h.contained e he hv)
  calc
    _ ≤ eventMass s w (fun ω ↦ ∃ M ∈ A, B M ω) := by
      apply eventMass_mono law.nonneg
      rintro ω _ ⟨M, hM, hd⟩
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hM
      refine ⟨M, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs.trans (filter_subset _ _), hc⟩, hd⟩,
        biUnion_subset.mpr (fun e he ↦ (mem_filter.mp (hs he)).2)⟩
    _ ≤ _ := eventMass_union_bound law.nonneg A B
    _ = ∑ M ∈ A, ∏ e ∈ M, ∏ v ∈ e, p v := by
      refine sum_congr rfl fun M hM ↦ ?_
      obtain ⟨hc, hd⟩ := mem_filter.mp hM
      have hs := (mem_powersetCard.mp hc).1
      have hu : M.biUnion id ⊆ U := biUnion_subset.mpr fun e he ↦ h.contained e (hs he)
      exact (law.mass_subset hu).trans (prod_biUnion hd)
    _ ≤ ∑ M ∈ G.powersetCard t, ∏ e ∈ M, ∏ v ∈ e, p v :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun M hM _ ↦
        prod_nonneg fun e he ↦ h0 e ((mem_powersetCard.mp hM).1 he)
    _ ≤ _ := sum_prod_powersetCard_le G (fun e ↦ ∏ v ∈ e, p v) h0 t

end Erdos66
