import Conjectures.WidthSurfaceRandom

/-!
# The deletion argument
-/

namespace WidthSurface

open Finset SimpleGraph

theorem geometric {d : ℕ} (hd : 80 ≤ d) (r : ℕ) (h3 : 3 ≤ r) :
    50 * ∑ m ∈ Ico 3 r, (d : ℝ) ^ m ≤ 51 * (d : ℝ) ^ (r - 1) := by
  have hd' : (80 : ℝ) ≤ d := by exact_mod_cast hd
  induction r, h3 using Nat.le_induction with
  | base => rw [Ico_self, sum_empty, mul_zero]; positivity
  | succ r h3 ih =>
    rw [sum_Ico_succ_top h3, Nat.add_sub_cancel]
    have : (d : ℝ) ^ r = d ^ (r - 1) * d := by rw [← pow_succ]; congr 1; omega
    have h0 : (0 : ℝ) ≤ (d : ℝ) ^ (r - 1) := by positivity
    rw [this]
    nlinarith

open Classical in
/-- The graph used in the construction. -/
theorem exists_graph {k r d : ℕ} (hk : 5 ≤ k) (h3 : 3 ≤ r)
    (hd : 16 * (k : ℝ) * Real.log (2 * Real.exp 1 * k) ≤ d) :
    ∃ G : SimpleGraph (Fin (4 * d ^ (r - 1))), NoShort G.Adj r ∧ G.chromaticNumber = k ∧
      ∀ a, (univ.filter fun b => G.Adj a b).card ≤ 4 * d := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hl := log_base hk
  have hdk' : 16 * (k : ℝ) ≤ d := by nlinarith
  have hdk : 16 * k ≤ d := by exact_mod_cast hdk'
  have h80 : 80 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = d ^ (r - 1) := ⟨_, rfl⟩
  have hdQ : d ≤ Q := by rw [hQ]; exact Nat.le_self_pow (by omega) d
  rw [← hQ]
  obtain ⟨N, hN⟩ : ∃ N, N = 4 * Q := ⟨_, rfl⟩
  rw [← hN]
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNQ : (N : ℝ) = 4 * Q := by exact_mod_cast hN
  obtain ⟨s, hs⟩ : ∃ s, s = (N - 1) / (2 * k) + 1 := ⟨_, rfl⟩
  have s1 : N ≤ 2 * k * s := by
    have := Nat.lt_div_mul_add (a := N - 1) (b := 2 * k) (by omega)
    rw [hs, Nat.mul_add, Nat.mul_comm (2 * k)]
    omega
  have s2 : 2 * k * (s - 1) < N := by
    have := Nat.div_mul_le_self (N - 1) (2 * k)
    rw [hs, Nat.add_sub_cancel, Nat.mul_comm]
    omega
  let p : ℝ := d / N
  have p0 : 0 ≤ p := by positivity
  have p1 : p ≤ 1 := (div_le_one hN0).2 (by exact_mod_cast (by omega : d ≤ N))
  let F := (⊤ : SimpleGraph (Fin N)).edgeFinset
  let I : Finset (Sym2 (Fin N)) → Finset (Finset (Fin N)) := fun A =>
    {S ∈ (univ : Finset (Fin N)).powersetCard s | (edgeSampleGraph A).IsIndepSet (S : Set (Fin N))}
  let φ : Finset (Sym2 (Fin N)) → ℝ := fun A =>
    (4 * (Q : ℝ))⁻¹ * ((∑ m ∈ Ico 3 r, #(cyc m N A) : ℕ) : ℝ) + (4 * (Q : ℝ) * d)⁻¹ * #A + #(I A)
  -- the expectation
  have hφ : ∑ A ∈ F.powerset, bernoulliWeight p F A * φ A < 1 := by
    have e1 : ∑ A ∈ F.powerset, bernoulliWeight p F A * φ A =
        (4 * (Q : ℝ))⁻¹ * (∑ A ∈ F.powerset, bernoulliWeight p F A *
          ((∑ m ∈ Ico 3 r, #(cyc m N A) : ℕ) : ℝ)) +
        (4 * (Q : ℝ) * d)⁻¹ * (∑ A ∈ F.powerset, bernoulliWeight p F A * (#A : ℝ)) +
        ∑ A ∈ F.powerset, bernoulliWeight p F A * (#(I A) : ℝ) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun A _ => ?_
      simp only [φ]; ring
    have b1 : ∑ A ∈ F.powerset, bernoulliWeight p F A *
        ((∑ m ∈ Ico 3 r, #(cyc m N A) : ℕ) : ℝ) ≤ 51 / 50 * Q := by
      have := sum_bernoulliWeight_shortCycleCopies_le (n := N) (g := r) p0
      have g := geometric h80 r h3
      have e : (N : ℝ) * p = d := by simp only [p]; field_simp
      rw [e] at this
      have hq : ((d : ℝ) ^ (r - 1)) = Q := by rw [hQ]; push_cast; rfl
      rw [hq] at g
      refine le_trans (le_of_eq ?_) (this.trans (by linarith))
      refine sum_congr rfl fun A _ => ?_
      push_cast
      rfl
    have b2 : ∑ A ∈ F.powerset, bernoulliWeight p F A * (#A : ℝ) ≤ 2 * Q * d := by
      rw [sum_bernoulliWeight_card, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
        Nat.cast_choose_two]
      have : p * ((N : ℝ) * (N - 1) / 2) = d * (N - 1) / 2 := by simp only [p]; field_simp
      rw [this, hNQ]
      nlinarith
    have b3 : ∑ A ∈ F.powerset, bernoulliWeight p F A * (#(I A) : ℝ) ≤ 1 / 10 := by
      have := sum_bernoulliWeight_indepSets_eq N s p
      refine le_trans (le_of_eq ?_) (indep_small hk hd (by omega) (by omega) s1)
      convert this using 1
    rw [e1]
    have c1 : (4 * (Q : ℝ))⁻¹ * (51 / 50 * Q) = 51 / 200 := by field_simp; norm_num
    have c2 : (4 * (Q : ℝ) * d)⁻¹ * (2 * Q * d) = 1 / 2 := by field_simp; norm_num
    have d1 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ (4 * (Q : ℝ))⁻¹ by positivity)
    have d2 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ (4 * (Q : ℝ) * d)⁻¹ by positivity)
    linarith
  obtain ⟨A, _, hA⟩ := exists_mem_powerset_lt_of_sum_bernoulliWeight_lt p0 p1 F hφ
  let G := edgeSampleGraph A
  have t1 : 0 ≤ (4 * (Q : ℝ))⁻¹ * ((∑ m ∈ Ico 3 r, #(cyc m N A) : ℕ) : ℝ) := by positivity
  have t2 : 0 ≤ (4 * (Q : ℝ) * d)⁻¹ * #A := by positivity
  have t3 : (0 : ℝ) ≤ #(I A) := by positivity
  have hI : I A = ∅ := by
    rw [← card_eq_zero]
    have : (#(I A) : ℝ) < 1 := by simp only [φ] at hA; linarith
    have : #(I A) < 1 := by exact_mod_cast this
    omega
  have hcount : d * (∑ m ∈ Ico 3 r, #(cyc m N A)) + #A < 4 * Q * d := by
    have h1 : (4 * (Q : ℝ))⁻¹ * ((∑ m ∈ Ico 3 r, #(cyc m N A) : ℕ) : ℝ) +
        (4 * (Q : ℝ) * d)⁻¹ * #A < 1 := by simp only [φ] at hA; linarith
    have h2 : (d : ℝ) * ((∑ m ∈ Ico 3 r, #(cyc m N A) : ℕ) : ℝ) + #A < 4 * Q * d := by
      have h3 := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < 4 * Q * d by positivity)
      have h4 : 4 * (Q : ℝ) * d * ((4 * (Q : ℝ))⁻¹ * ((∑ m ∈ Ico 3 r, #(cyc m N A) : ℕ) : ℝ) +
          (4 * (Q : ℝ) * d)⁻¹ * #A) = d * ((∑ m ∈ Ico 3 r, #(cyc m N A) : ℕ) : ℝ) + #A := by
        field_simp
      rw [h4, mul_one] at h3
      exact h3
    exact_mod_cast h2
  -- vertices to delete
  have tr : ∀ m, ∃ U : Finset (Fin N), 3 ≤ m → 2 * #U ≤ #(cyc m N A) ∧ ∀ q : ℕ → Fin N,
      q m = q 0 → (∀ i < m, G.Adj (q i) (q (i + 1))) →
      (∀ i < m, ∀ j < m, q i = q j → i = j) → q 0 ∈ U := by
    intro m
    by_cases hm : 3 ≤ m
    · obtain ⟨U, h⟩ := transversal hm A; exact ⟨U, fun _ => h⟩
    · exact ⟨∅, fun h => absurd h hm⟩
  choose T hT using tr
  let U₁ := (Ico 3 r).biUnion T
  let U₂ := univ.filter fun v => 4 * d < G.degree v
  have u1 : 2 * #U₁ ≤ ∑ m ∈ Ico 3 r, #(cyc m N A) := by
    have : #U₁ ≤ ∑ m ∈ Ico 3 r, #(T m) := card_biUnion_le
    refine (Nat.mul_le_mul_left 2 this).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun m hm => (hT m (mem_Ico.1 hm).1).1
  have u2 : 2 * d * #U₂ ≤ #A := by
    have h1 : #U₂ * (4 * d) ≤ ∑ v, G.degree v := by
      rw [← smul_eq_mul, ← sum_const]
      refine (sum_le_sum fun v hv => (mem_filter.1 hv).2.le).trans ?_
      exact sum_le_sum_of_subset (subset_univ _)
    rw [G.sum_degrees_eq_twice_card_edges] at h1
    have h2 : #G.edgeFinset ≤ #A := by
      refine card_le_card ?_
      rintro ⟨a, b⟩ h
      rw [mem_edgeFinset] at h
      exact (edgeSampleGraph_adj.1 h).1
    nlinarith
  have hU : #(U₁ ∪ U₂) < 2 * Q := by
    have h1 : 2 * (d * (#U₁ + #U₂)) < 2 * (d * (2 * Q)) := by nlinarith
    have h2 : #U₁ + #U₂ < 2 * Q :=
      Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left h1)
    exact (card_union_le _ _).trans_lt h2
  let G₁ : SimpleGraph (Fin N) :=
    { Adj := fun a b => G.Adj a b ∧ a ∉ U₁ ∪ U₂ ∧ b ∉ U₁ ∪ U₂
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hG₁ : ¬ G₁.Colorable k := by
    rintro ⟨c⟩
    have hR : 2 * Q < #(univ \ (U₁ ∪ U₂)) := by
      have := card_sdiff_add_card_eq_card (subset_univ (U₁ ∪ U₂))
      rw [card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨y, _, hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := univ \ (U₁ ∪ U₂)) (t := (univ : Finset (Fin k))) (f := c) (n := s - 1)
      (fun _ _ => mem_univ _) (by
        rw [card_univ, Fintype.card_fin]
        refine lt_trans (Nat.lt_of_mul_lt_mul_left (a := 2) ?_) hR
        rw [← Nat.mul_assoc]; omega)
    have hy' := Nat.lt_iff_add_one_le.1 hy
    rw [Nat.sub_add_cancel (show 1 ≤ s by rw [hs]; exact Nat.le_add_left _ _)] at hy'
    obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq hy'
    have : S ∈ I A := by
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hSc⟩, ?_⟩
      intro a ha b hb _ hab
      have ha := mem_filter.1 (hS ha)
      have hb := mem_filter.1 (hS hb)
      exact c.valid (show G₁.Adj a b from
        ⟨hab, (mem_sdiff.1 ha.1).2, (mem_sdiff.1 hb.1).2⟩) (ha.2.trans hb.2.symm)
    rw [hI] at this
    exact absurd this (notMem_empty _)
  obtain ⟨G₂, h2, hχ⟩ := exists_exact (by omega) G₁ hG₁
  refine ⟨G₂, ?_, hχ, ?_⟩
  · intro m m3 mr q q0 qa qi
    have h0 := (hT m m3).2 q q0 (fun i hi => (h2 (qa i hi)).1) qi
    exact (h2 (qa 0 (by omega))).2.1
      (mem_union_left _ (mem_biUnion.2 ⟨m, mem_Ico.2 ⟨m3, mr⟩, h0⟩))
  · intro a
    by_cases ha : a ∈ U₁ ∪ U₂
    · rw [filter_false_of_mem fun b _ hb => (h2 hb).2.1 ha, card_empty]
      exact Nat.zero_le _
    · have h1 : ¬ 4 * d < G.degree a := fun h =>
        ha (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩))
      refine le_trans (card_le_card fun b hb => ?_) (not_lt.1 h1)
      rw [mem_neighborFinset]
      exact (h2 (mem_filter.1 hb).2).1

end WidthSurface
