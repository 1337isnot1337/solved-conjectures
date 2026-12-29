import Conjectures.EdgeCriticalTreeTriples.Shadow

/-!
# The repeated forest lemma and the shadow bound, stated for trees

These are the two general steps of the stability proof, with hypotheses on the tree only.
-/

namespace EdgeCriticalTreeTriples

open Finset

universe u

variable {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α} {t : ℕ}

/-- `i` is the largest size of an independent set attaining the crosscut number. -/
def IsLargestOptimal (T : SimpleGraph α) (i : ℕ) : Prop :=
  IsGreatest {m : ℕ | ∃ I : Finset α, T.IsIndepSet (I : Set α) ∧ #I = m ∧
    (I : Set α).encard + (T.induce (I : Set α)ᶜ).edgeSet.encard = crosscutNum T} i

/-- **The repeated forest lemma.** Let `H` be a `T³`-free triple system and `D₀` a graph of
maximum degree at most `K` on its vertices.  For every `y` in `J` let `B y` be a subgraph of `D₀`
with edges inside `Z`, every edge `xz` of which satisfies `{x, z, y} ∈ H`.  If `Z` and `J` are
large, then the sum over `J` of the positive parts of `e(B y) - i s_y / 2` is at most
`δ |Z| |J|`, where `s_y` is the number of nonisolated vertices of `B y`. -/
theorem repeated_forest (hT : T.IsTree) (ht : 1 ≤ t) (hτ : T.vertexCoverNum = (t + 1 : ℕ))
    (hσ : crosscutNum T = (t + 1 : ℕ)) {i : ℕ} (hi : IsLargestOptimal T i) (K : ℕ) (δ : ℝ)
    (hδ : 0 < δ) :
    ∃ s₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
      ExpansionFree T H → ∀ (D₀ : SimpleGraph V) [DecidableRel D₀.Adj], (∀ x, D₀.degree x ≤ K) →
      ∀ Z J : Finset V, s₀ ≤ #Z → s₀ ≤ #J →
      ∀ (B : V → SimpleGraph V) [∀ y, DecidableRel (B y).Adj], (∀ y ∈ J, B y ≤ D₀) →
      (∀ y ∈ J, ∀ x z, (B y).Adj x z → x ∈ Z ∧ {x, z, y} ∈ H) →
      ∑ y ∈ J, max 0 ((#(B y).edgeFinset : ℝ) - i * #{x | 0 < (B y).degree x} / 2) ≤
        δ * #Z * #J := by
  classical
  obtain ⟨D, hD, hmax⟩ := exists_treeData_max hT ht hτ hσ
  have hDi : #D.I = i := by
    have hval : ∀ I : Finset α, (I : Set α).encard + (T.induce (I : Set α)ᶜ).edgeSet.encard =
        crosscutNum T ↔ #I + #(outEdges T I) = t + 1 := by
      intro I
      rw [hσ, encard_induce_edgeSet, Set.encard_coe_eq_coe_finsetCard]
      norm_cast
    obtain ⟨⟨I, h1, h2, h3⟩, h4⟩ := hi
    refine le_antisymm (h4 ⟨D.I, fun a ha b hb _ => D.indep a ha b hb, rfl, (hval _).2 hD⟩) ?_
    rw [← h2]; exact hmax I h1 ((hval I).1 h3)
  obtain ⟨q, s₀, hmain⟩ := D.card_large_gexcess_le.{u} (M := Fintype.card α +
    Fintype.card α * Fintype.card α) le_rfl K δ hδ
  obtain ⟨p, hp⟩ := exists_nat_ge (q * K / δ)
  refine ⟨s₀ + p, fun V _ _ H hfree D₀ _ hK Z J hZ hJ B _ hB hBH => ?_⟩
  let G : V → V → Finset V := fun y x => if y ∈ J then (B y).neighborFinset x else ∅
  let N : V → Finset V := fun x => D₀.neighborFinset x
  have hmem : ∀ {y x z}, z ∈ G y x ↔ y ∈ J ∧ (B y).Adj x z := by
    intro y x z; simp only [G]; split_ifs with h <;> simp [h]
  have hG : TreeData.LinkFam H N G := by
    refine ⟨fun x y h => ?_, fun y x z h => ?_, fun y x z h => ?_⟩
    · exact (D₀.mem_neighborFinset _ _).2 ((D₀.mem_neighborFinset _ _).1 h).symm
    · exact hmem.2 ⟨(hmem.1 h).1, (hmem.1 h).2.symm⟩
    · have h' := hmem.1 h
      exact ⟨(D₀.mem_neighborFinset _ _).2 (hB y h'.1 h'.2), (hBH y h'.1 x z h'.2).2⟩
  let L : V → Finset V := fun y => {x | y ∈ J ∧ 0 < (B y).degree x}
  have hLZ : ∀ y, L y ⊆ Z := by
    intro y x hx
    obtain ⟨-, hy, h⟩ := mem_filter.1 hx
    obtain ⟨z, hz⟩ := ((B y).degree_pos_iff_exists_adj x).1 h
    exact (hBH y hy x z hz).1
  have hq := hmain V H hfree N G hG (fun x => hK x) Z (by omega) L hLZ
  set Y₀ : Finset V := {y | δ * #Z ≤ (D.gexcess (G y) (L y) : ℝ)}
  -- the excess in ordered pairs
  have hexc : ∀ y ∈ J, 2 * max 0 ((#(B y).edgeFinset : ℝ) -
      i * #{x | 0 < (B y).degree x} / 2) ≤ D.gexcess (G y) (L y) := by
    intro y hy
    have hL : L y = ({x | 0 < (B y).degree x} : Finset V) := by simp [L, hy]
    have h1 : ∑ x ∈ L y, #(G y x ∩ L y) = 2 * #(B y).edgeFinset := by
      rw [← (B y).sum_degrees_eq_twice_card_edges]
      refine (sum_congr rfl fun x _ => ?_).trans (sum_subset (subset_univ _) fun x _ hx => ?_)
      · rw [inter_eq_left.2, ← SimpleGraph.card_neighborFinset_eq_degree]
        · simp only [G, hy, ite_true]
        · intro z hz
          rw [hL]
          exact mem_filter.2 ⟨mem_univ _, ((B y).degree_pos_iff_exists_adj z).2
            ⟨x, (hmem.1 hz).2.symm⟩⟩
      · rw [hL] at hx
        by_contra h
        exact hx (mem_filter.2 ⟨mem_univ _, Nat.pos_of_ne_zero h⟩)
    have h2 : 2 * #(B y).edgeFinset ≤ D.gexcess (G y) (L y) + i * #(L y) := by
      rw [TreeData.gexcess, h1, hDi]; omega
    have h3 : (2 * #(B y).edgeFinset : ℝ) ≤ D.gexcess (G y) (L y) + i * #(L y) := by
      exact_mod_cast h2
    rw [hL] at h3 ⊢
    rcases max_cases (0 : ℝ) ((#(B y).edgeFinset : ℝ) - i * #{x | 0 < (B y).degree x} / 2) with
      ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · rw [mul_zero]; positivity
    · linarith
  have h1 : ∑ y ∈ J, 2 * max 0 ((#(B y).edgeFinset : ℝ) - i * #{x | 0 < (B y).degree x} / 2) ≤
      ∑ y ∈ J, ((if y ∈ Y₀ then (K * #Z : ℝ) else 0) + δ * #Z) := by
    refine sum_le_sum fun y hy => (hexc y hy).trans ?_
    by_cases hY : y ∈ Y₀
    · rw [ite_eq_left hY]
      have : (D.gexcess (G y) (L y) : ℝ) ≤ K * #Z := by
        exact_mod_cast D.gexcess_le hG (fun x => hK x) (hLZ y) y
      have : 0 ≤ δ * #Z := by positivity
      linarith
    · rw [ite_eq_right hY]
      simp only [Y₀, mem_filter, mem_univ, true_and, not_le] at hY
      linarith
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_mem, sum_const,
    nsmul_eq_mul] at h1
  have h2 : (#(J ∩ Y₀) : ℝ) * (K * #Z) ≤ q * (K * #Z) := by
    gcongr; exact (card_le_card inter_subset_right).trans hq
  have h3 : (q * K : ℝ) ≤ δ * #J := by
    have h4 := (div_le_iff₀ hδ).1 hp
    have h5 : (p : ℝ) ≤ #J := by exact_mod_cast (by omega : p ≤ #J)
    nlinarith
  have h4 : (q * K : ℝ) * #Z ≤ δ * #J * #Z := by gcongr
  linarith

open scoped Classical in
/-- **The shadow bound.** Let `T` be a tree with `τ = σ = t + 1` and `t ≥ 1`.  A `T³`-free triple
system has at most `t |∂H| + o(n²)` triples; here `oShadow H` consists of ordered pairs, so it has
`2 |∂H|` members.  If equality nearly holds, all but `o(n²)` pairs of the shadow are labelled by
`t`-sets: every member of the label completes the pair to a triple.  The labels are attached to
the vertices, so pairs with different labels are disjoint. -/
theorem shadow_bound (hT : T.IsTree) (ht : 1 ≤ t) (hτ : T.vertexCoverNum = (t + 1 : ℕ))
    (hσ : crosscutNum T = (t + 1 : ℕ)) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ H : Finset (Finset V), ExpansionFree T H →
      (2 * #H : ℝ) ≤ t * #(oShadow H) + η * (Fintype.card V : ℝ) ^ 2 ∧
      (t * #(oShadow H) - δ * (Fintype.card V : ℝ) ^ 2 ≤ 2 * #H → ∃ Λ : V → Finset V,
        (#{q ∈ oShadow H | ¬ Labelled H t Λ q} : ℝ) ≤ η * (Fintype.card V : ℝ) ^ 2) := by
  obtain ⟨D⟩ := exists_treeData hT ht hτ hσ
  exact D.shadow_structure hT η hη

end EdgeCriticalTreeTriples
