module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/GraphBlocks.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66GraphTruncate

/-! Independence of disjoint columns survives truncation. We count the
multi-hit columns on the full probability space, without conditioning. -/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace Erdos66

variable {V Ω I : Type*} {s : Finset Ω} {w : Ω → ℝ} {chosen : Ω → Finset V}
    {U : Finset V} {p : V → ℝ} {J : Finset I} {S : I → Finset V}

/-- Used also for the smallest earlier summands in §7. -/
theorem SelectionLaw.many_selected (law : SelectionLaw s w chosen U p)
    {T : Finset V} (hT : T ⊆ U) (t : ℕ) :
    eventMass s w (fun ω ↦ t ≤ (T ∩ chosen ω).card) ≤
      (∑ i ∈ T, p i) ^ t / (t.factorial : ℝ) := by
  let E := fun (A : Finset V) ω ↦ A ⊆ chosen ω
  calc
    _ ≤ eventMass s w (fun ω ↦ ∃ A ∈ T.powersetCard t, E A ω) := by
      refine eventMass_mono law.nonneg fun ω _ h ↦ ?_
      obtain ⟨A, hA⟩ := powersetCard_nonempty.mpr h
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hA
      exact ⟨A, mem_powersetCard.mpr ⟨hs.trans inter_subset_left, hc⟩, hs.trans inter_subset_right⟩
    _ ≤ _ := eventMass_union_bound law.nonneg _ E
    _ = ∑ A ∈ T.powersetCard t, ∏ i ∈ A, p i :=
      sum_congr rfl fun _ hA ↦ law.mass_subset ((mem_powersetCard.mp hA).1.trans hT)
    _ ≤ _ := sum_prod_powersetCard_le _ _ (fun i hi ↦ law.prob_nonneg i (hT hi)) t

/-- A family of binary local functions on disjoint coordinates is again an
independent selection, with one Bernoulli parameter for each function. -/
theorem bernoulli_binary_law (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1)
    (hs : ∀ i ∈ J, S i ⊆ U)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
    {F : I → Finset V → ℝ} (hl : ∀ i ∈ J, usesOnly (S i) (F i))
    (hb : ∀ i ∈ J, ∀ X ∈ U.powerset, F i X = 0 ∨ F i X = 1) :
    SelectionLaw U.powerset (bernoulliWeight U p) (fun X ↦ J.filter (fun i ↦ F i X = 1))
      J (fun i ↦ bernoulliMean U p (F i)) where
  nonneg := (bernoulli_law U p hp).nonneg
  prob_nonneg i hi := by
    refine sum_nonneg fun X hX ↦ mul_nonneg ((bernoulli_law U p hp).nonneg X hX) ?_
    rcases hb i hi X hX with h | h <;> simp [h]
  joint T ht := by
    rw [← bernoulli_product p T S F (fun i hi ↦ hs i (ht hi))
      (fun i hi j hj ↦ hd i (ht hi) j (ht hj)) (fun i hi ↦ hl i (ht hi))]
    rw [sum_filter, bernoulliMean]
    refine sum_congr rfl fun X hX ↦ ?_
    split_ifs with h
    · have he : (∏ i ∈ T, F i X) = 1 :=
        prod_eq_one fun i hi ↦ (mem_filter.mp (h hi)).2
      rw [he, mul_one]
    · obtain ⟨i, hi, hn⟩ := not_subset.mp h
      have hn' : F i X ≠ 1 := fun h1 ↦ hn (mem_filter.mpr ⟨ht hi, h1⟩)
      rw [prod_eq_zero hi ((hb i (ht hi) X hX).resolve_right hn'), mul_zero]

theorem TwoGraph.enlarge {G : Finset (Finset V)} (h : TwoGraph G U)
    {T : Finset V} (ht : U ⊆ T) : TwoGraph G T :=
  ⟨fun e he ↦ (h.contained e he).trans ht, h.pair⟩

/-- Column pairs are indexed by J, and S i is the set of variables read by i. -/
theorem many_multiple_columns_le (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1)
    (hs : ∀ i ∈ J, S i ⊆ U)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j))
    {G : I → Finset (Finset V)} (hg : ∀ i ∈ J, TwoGraph (G i) (S i))
    {Δ : I → ℝ} (hΔ : ∀ i ∈ J, ∀ v ∈ U, neighborMass (G i) p v ≤ Δ i)
    (t : ℕ) :
    eventMass U.powerset (bernoulliWeight U p)
      (fun X ↦ t ≤ (J.filter (fun i ↦ 2 ≤ (presentEdges (G i) X).card)).card) ≤
      (∑ i ∈ J, graphMean (G i) p * (graphMean (G i) p + 2 * Δ i)) ^ t /
        (t.factorial : ℝ) := by
  have law := bernoulli_law U p hp
  let F := fun i ↦ multipleHit (G i)
  have hl : ∀ i ∈ J, usesOnly (S i) (F i) := fun i hi ↦ (hg i hi).multipleHit_local
  have hb : ∀ i ∈ J, ∀ X ∈ U.powerset, F i X = 0 ∨ F i X = 1 := by
    intro i _ X _
    unfold F multipleHit
    split_ifs <;> simp
  have law' := bernoulli_binary_law hp hs hd hl hb
  calc
    _ ≤ eventMass U.powerset (bernoulliWeight U p)
        (fun X ↦ t ≤ (J ∩ J.filter (fun i ↦ F i X = 1)).card) := by
      refine eventMass_mono law.nonneg fun X _ h ↦ h.trans (card_le_card ?_)
      intro i hi
      obtain ⟨hij, h2⟩ := mem_filter.mp hi
      exact mem_inter.mpr ⟨hij, mem_filter.mpr ⟨hij, by simp [F, multipleHit, h2]⟩⟩
    _ ≤ _ := law'.many_selected (Subset.refl J) t
    _ ≤ _ := by
      refine div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sum_nonneg law'.prob_nonneg) (sum_le_sum ?_) _) (Nat.cast_nonneg _)
      exact fun i hi ↦ law.expected_multipleHit_le ((hg i hi).enlarge (hs i hi)) (hΔ i hi)

/-- Deterministic error when no column has too many hits and few have multiple hits. -/
theorem column_truncation_cost {G : I → Finset (Finset V)} {b : I → Finset V → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i ∈ J, ∀ e ∈ G i, b i e ≤ B)
    (C : Finset V) {k t : ℕ}
    (hk : (J.filter (fun i ↦ 2 ≤ (presentEdges (G i) C).card)).card ≤ k)
    (ht : ∀ i ∈ J, (presentEdges (G i) C).card ≤ t) :
    (∑ i ∈ J, graphWeight (G i) C (b i)) - (∑ i ∈ J, singleHit (G i) (b i) C)
      ≤ (k : ℝ) * (t * B) := by
  rw [← sum_sub_distrib]
  let M := J.filter (fun i ↦ 2 ≤ (presentEdges (G i) C).card)
  calc
    _ = ∑ i ∈ M, graphWeight (G i) C (b i) := by
      simp only [weight_sub_singleHit, multipleHit, M, sum_filter, ite_mul, one_mul, zero_mul]
    _ ≤ ∑ _i ∈ M, (t : ℝ) * B := by
      refine sum_le_sum fun i hi ↦ ?_
      have h' := (mem_filter.mp hi).1
      exact (graphWeight_le_card (hb i h') C).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ht i h')) hB)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (mul_nonneg (Nat.cast_nonneg t) hB)

end Erdos66
