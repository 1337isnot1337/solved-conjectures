import Conjectures.UnexpectedParametersAcyclic.Algebra

/-!
# Counting the faces of a barycentric subdivision
-/

namespace UnexpectedParametersAcyclic

open Finset HollebenSkeletonQuestions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of chains of `k` nonempty sets whose largest member is a given set with `n`
elements. -/
def chainCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, n => if n = 0 then 0 else 1
  | k + 2, n => ∑ m ∈ range n, n.choose m * chainCount (k + 1) m

/-- The chains of `k` nonempty sets whose largest member is `G`. -/
noncomputable def topChains (G : Finset V) (k : ℕ) : Finset (Finset (Finset V)) := by
  classical exact {c | G ∈ c ∧ #c = k ∧ (∀ H ∈ c, H.Nonempty ∧ H ⊆ G) ∧
    ∀ A ∈ c, ∀ B ∈ c, A ⊆ B ∨ B ⊆ A}

theorem mem_topChains {G : Finset V} {k : ℕ} {c : Finset (Finset V)} :
    c ∈ topChains G k ↔ G ∈ c ∧ #c = k ∧ (∀ H ∈ c, H.Nonempty ∧ H ⊆ G) ∧
      ∀ A ∈ c, ∀ B ∈ c, A ⊆ B ∨ B ⊆ A := by
  simp [topChains]

omit [Fintype V] [DecidableEq V] in
/-- A nonempty chain has a largest member. -/
theorem exists_top {c : Finset (Finset V)} (hc : c.Nonempty)
    (h : ∀ A ∈ c, ∀ B ∈ c, A ⊆ B ∨ B ⊆ A) : ∃ G ∈ c, ∀ H ∈ c, H ⊆ G := by
  obtain ⟨G, hG, hmax⟩ := exists_max_image c card hc
  exact ⟨G, hG, fun H hH => (h H hH G hG).elim id fun h' =>
    (eq_of_subset_of_card_le h' (hmax H hH)).ge⟩

theorem card_topChains (k : ℕ) : ∀ G : Finset V, #(topChains G k) = chainCount k #G := by
  induction k with
  | zero =>
    intro G
    rw [chainCount, card_eq_zero, eq_empty_iff_forall_notMem]
    intro c hc
    obtain ⟨h1, h2, -⟩ := mem_topChains.mp hc
    exact notMem_empty G (card_eq_zero.mp h2 ▸ h1)
  | succ k ih =>
    intro G
    rcases k with _ | k
    · rw [chainCount]
      rcases G.eq_empty_or_nonempty with rfl | hG
      · rw [card_empty, ite_eq_left rfl, card_eq_zero, eq_empty_iff_forall_notMem]
        intro c hc
        obtain ⟨h1, -, h3, -⟩ := mem_topChains.mp hc
        exact not_nonempty_empty (h3 ∅ h1).1
      · rw [ite_eq_right (card_pos.mpr hG).ne', card_eq_one]
        refine ⟨{G}, ?_⟩
        ext c
        rw [mem_topChains, mem_singleton]
        constructor
        · rintro ⟨h1, h2, -⟩
          obtain ⟨H, rfl⟩ := card_eq_one.mp h2
          rw [mem_singleton.mp h1]
        · rintro rfl
          simp [hG]
    · have h1 : #(topChains G (k + 2)) = #(G.ssubsets.biUnion fun H => topChains H (k + 1)) := by
        refine card_bij' (fun c _ => c.erase G) (fun c _ => insert G c) ?_ ?_ ?_ ?_
        · intro c hc
          obtain ⟨h1, h2, h3, h4⟩ := mem_topChains.mp hc
          have h5 : #(c.erase G) = k + 1 := by rw [card_erase_of_mem h1, h2]; rfl
          have h4' : ∀ A ∈ c.erase G, ∀ B ∈ c.erase G, A ⊆ B ∨ B ⊆ A := fun A hA B hB =>
            h4 A (mem_of_mem_erase hA) B (mem_of_mem_erase hB)
          obtain ⟨H, hH, htop⟩ := exists_top (card_pos.mp (by omega)) h4'
          refine mem_biUnion.mpr ⟨H, mem_ssubsets.mpr (Finset.ssubset_iff_subset_ne.mpr
            ⟨(h3 H (mem_of_mem_erase hH)).2, ne_of_mem_erase hH⟩), mem_topChains.mpr
            ⟨hH, h5, fun A hA => ⟨(h3 A (mem_of_mem_erase hA)).1, htop A hA⟩, h4'⟩⟩
        · intro c hc
          obtain ⟨H, hH, hc⟩ := mem_biUnion.mp hc
          have hlt := mem_ssubsets.mp hH
          obtain ⟨h1, h2, h3, h4⟩ := mem_topChains.mp hc
          have hG : G ∉ c := fun h => hlt.2 (h3 G h).2
          have hle : ∀ A ∈ c, A ⊆ G := fun A hA => (h3 A hA).2.trans hlt.1
          refine mem_topChains.mpr ⟨mem_insert_self _ _, by rw [card_insert_of_notMem hG, h2],
            fun A hA => ?_, fun A hA B hB => ?_⟩
          · rcases mem_insert.mp hA with rfl | hA
            · exact ⟨(h3 H h1).1.mono hlt.1, Subset.rfl⟩
            · exact ⟨(h3 A hA).1, hle A hA⟩
          · rcases mem_insert.mp hA with rfl | hA' <;> rcases mem_insert.mp hB with rfl | hB'
            · exact .inl Subset.rfl
            · exact .inr (hle B hB')
            · exact .inl (hle A hA')
            · exact h4 A hA' B hB'
        · intro c hc
          exact insert_erase (mem_topChains.mp hc).1
        · intro c hc
          obtain ⟨H, hH, hc⟩ := mem_biUnion.mp hc
          exact erase_insert fun h =>
            (mem_ssubsets.mp hH).2 ((mem_topChains.mp hc).2.2.1 G h).2
      rw [h1, card_biUnion]
      · rw [chainCount, sum_congr rfl fun H _ => ih H]
        have h2 : G.ssubsets = (range #G).biUnion fun m => G.powersetCard m := by
          ext H
          simp only [mem_ssubsets, mem_biUnion, mem_range, mem_powersetCard]
          constructor
          · exact fun h => ⟨#H, card_lt_card h, h.1, rfl⟩
          · rintro ⟨m, hm, h, rfl⟩
            exact Finset.ssubset_iff_subset_ne.mpr ⟨h, fun e => by simp [e] at hm⟩
        rw [h2, sum_biUnion]
        · refine sum_congr rfl fun m _ => ?_
          rw [sum_congr rfl (g := fun _ => chainCount (k + 1) m) fun H hH => by
            rw [(mem_powersetCard.mp hH).2], sum_const, card_powersetCard, smul_eq_mul]
        · intro m _ m' _ hne
          exact pairwise_disjoint_powersetCard G hne
      · intro A _ B _ hne
        refine disjoint_left.mpr ?_
        intro c hA hB
        obtain ⟨a1, -, a3, -⟩ := mem_topChains.mp hA
        obtain ⟨b1, -, b3, -⟩ := mem_topChains.mp hB
        exact hne ((b3 A a1).2.antisymm (a3 B b1).2)

/-- The number of faces with `k ≥ 1` vertices of the barycentric subdivision. -/
theorem faceCount_subdivision (Γ : PreAbstractSimplicialComplex V) {k : ℕ} (hk : k ≠ 0) :
    faceCount (subdivision Γ) k = ∑ G : Γ, chainCount k #G.1 := by
  classical
  have h1 : {c | IsFace (subdivision Γ) c ∧ #c = k} =
      ((univ : Finset Γ).biUnion fun G => ({c | c.map (.subtype _) ∈ topChains G.1 k} :
        Finset (Finset Γ)) : Set (Finset Γ)) := by
    ext c
    simp only [coe_biUnion, coe_univ, Set.mem_univ, Set.iUnion_true, coe_filter, Set.mem_iUnion,
      Set.mem_ofPred_eq, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      have hc : c ∈ subdivision Γ := h1.resolve_left fun e => hk (by rw [← h2, e, card_empty])
      have h4 : ∀ A ∈ c.map (.subtype (· ∈ Γ)), ∀ B ∈ c.map (.subtype (· ∈ Γ)),
          A ⊆ B ∨ B ⊆ A := by
        intro A hA B hB
        obtain ⟨A', hA', rfl⟩ := mem_map.mp hA
        obtain ⟨B', hB', rfl⟩ := mem_map.mp hB
        exact hc.2 A' hA' B' hB'
      obtain ⟨G, hG, htop⟩ := exists_top (by simpa using hc.1) h4
      obtain ⟨G', hG', rfl⟩ := mem_map.mp hG
      refine ⟨G', mem_topChains.mpr ⟨hG, by rw [card_map, h2], fun H hH => ⟨?_, htop H hH⟩, h4⟩⟩
      obtain ⟨H', -, rfl⟩ := mem_map.mp hH
      exact (Γ.isRelLowerSet_faces H'.2).1
    · rintro ⟨G, hG⟩
      obtain ⟨h1, h2, -, h4⟩ := mem_topChains.mp hG
      rw [card_map] at h2
      refine ⟨.inr ⟨card_pos.mp (by omega), fun A hA B hB => ?_⟩, h2⟩
      exact h4 _ (mem_map_of_mem _ hA) _ (mem_map_of_mem _ hB)
  rw [faceCount, h1, Set.ncard_coe_finset, card_biUnion]
  · refine sum_congr rfl fun G _ => ?_
    rw [← card_topChains]
    refine card_bij (fun c _ => c.map (.subtype _)) (fun c hc => (mem_filter.mp hc).2)
      (fun c _ c' _ h => map_injective _ h) fun c hc => ?_
    obtain ⟨h1, h2, h3, h4⟩ := mem_topChains.mp hc
    have hsub : ∀ H ∈ c, H ∈ Γ := fun H hH => (Γ.isRelLowerSet_faces G.2).2 (h3 H hH).2 (h3 H hH).1
    have he : (c.subtype (· ∈ Γ)).map (.subtype _) = c := by
      rw [subtype_map, filter_eq_self]; exact hsub
    exact ⟨c.subtype (· ∈ Γ), mem_filter.mpr ⟨mem_univ _, by rwa [he]⟩, he⟩
  · intro A _ B _ hne
    refine disjoint_left.mpr ?_
    intro c hA hB
    obtain ⟨a1, -, a3, -⟩ := mem_topChains.mp (mem_filter.mp hA).2
    obtain ⟨b1, -, b3, -⟩ := mem_topChains.mp (mem_filter.mp hB).2
    exact hne (Subtype.ext ((b3 A.1 a1).2.antisymm (a3 B.1 b1).2))

/-! ### Values of the chain numbers -/

theorem chainCount_of_lt (k : ℕ) : ∀ n, n < k → chainCount k n = 0 := by
  induction k with
  | zero => intro n h; omega
  | succ k ih =>
    intro n h
    rcases k with _ | k
    · simp [chainCount, Nat.lt_one_iff.mp h]
    · rw [chainCount]
      exact sum_eq_zero fun m hm => by
        rw [ih m (by have := mem_range.mp hm; omega), mul_zero]

theorem chainCount_self (n : ℕ) : chainCount (n + 1) (n + 1) = (n + 1).factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chainCount, sum_range_succ, sum_eq_zero, ih, zero_add, Nat.choose_succ_self_right,
      ← Nat.factorial_succ]
    intro m hm
    rw [chainCount_of_lt _ _ (mem_range.mp hm), mul_zero]

theorem choose_two_cast (n : ℕ) : ((n + 2).choose n : ℚ) = (n + 2) * (n + 1) / 2 := by
  have h : ((n + 2).choose n * n.factorial * (n + 2 - n).factorial : ℚ) = (n + 2).factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n 2)
  have h0 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [Nat.add_sub_cancel_left, Nat.factorial_succ (n + 1), Nat.factorial_succ n,
    Nat.factorial_two] at h
  push_cast at h
  apply mul_right_cancel₀ h0
  linear_combination h / 2

theorem chainCount_pred (n : ℕ) :
    (chainCount (n + 1) (n + 2) : ℚ) = (n + 2).factorial * (n + 1) / 2 := by
  induction n with
  | zero => norm_num [chainCount, Nat.factorial]
  | succ n ih =>
    rw [chainCount, sum_range_succ, sum_range_succ, sum_eq_zero, zero_add]
    · push_cast
      rw [ih, chainCount_self, Nat.choose_succ_self_right, choose_two_cast]
      rw [show n + 1 + 2 = (n + 2) + 1 from rfl, Nat.factorial_succ (n + 2),
        Nat.factorial_succ (n + 1)]
      push_cast
      ring
    · intro m hm
      rw [chainCount_of_lt _ _ (mem_range.mp hm), mul_zero]

theorem chainCount_pred_two (n : ℕ) :
    (chainCount (n + 1) (n + 3) : ℚ) =
      (n + 3).factorial * ((n + 1) * n / 8 + (n + 1) / 6) := by
  induction n with
  | zero => norm_num [chainCount, Nat.factorial]
  | succ n ih =>
    rw [chainCount, sum_range_succ, sum_range_succ, sum_range_succ, sum_eq_zero, zero_add]
    · push_cast
      have h3 : ((n + 1 + 3).choose (n + 1) : ℚ) = (n + 4) * (n + 3) * (n + 2) / 6 := by
        have h : ((n + 1 + 3).choose (n + 1) * (n + 1).factorial *
            (n + 1 + 3 - (n + 1)).factorial : ℚ) = (n + 1 + 3).factorial := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (n + 1) 3)
        have h0 : ((n + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
        rw [Nat.add_sub_cancel_left, Nat.factorial_succ (n + 1 + 2), Nat.factorial_succ (n + 1 + 1),
          Nat.factorial_succ (n + 1), show Nat.factorial 3 = 6 from rfl] at h
        push_cast at h
        apply mul_right_cancel₀ h0
        linear_combination h / 6
      rw [ih, h3, chainCount_self, chainCount_pred, Nat.choose_succ_self_right, choose_two_cast]
      rw [show n + 1 + 3 = (n + 2 + 1) + 1 from rfl, Nat.factorial_succ (n + 2 + 1),
        show n + 3 = n + 2 + 1 from rfl, Nat.factorial_succ (n + 2), Nat.factorial_succ (n + 1)]
      push_cast
      ring
    · intro m hm
      rw [chainCount_of_lt _ _ (mem_range.mp hm), mul_zero]

theorem sum_choose_neg_one (n : ℕ) (x : ℤ) :
    ∑ m ∈ range n, (n.choose m : ℤ) * x ^ m = (x + 1) ^ n - x ^ n := by
  rw [add_pow, sum_range_succ]
  simp [mul_comm]

theorem alternating_step (M n : ℕ) (hn : n ≠ 0) (f : ℕ → ℤ) :
    ∑ k ∈ range (M + 2), (-1) ^ k * f k * chainCount k n =
      - f 1 - ∑ m ∈ range n, (n.choose m : ℤ) *
        ∑ k ∈ range (M + 1), (-1) ^ k * f (k + 1) * chainCount k m := by
  rw [sum_range_succ', sum_range_succ']
  have h0 : ∀ m, ∑ k ∈ range (M + 1), (-1 : ℤ) ^ k * f (k + 1) * chainCount k m =
      ∑ k ∈ range M, (-1 : ℤ) ^ (k + 1) * f (k + 2) * chainCount (k + 1) m := fun m => by
    rw [sum_range_succ']; simp [chainCount]
  simp only [h0, mul_sum]
  rw [sum_comm]
  simp only [chainCount, hn, ite_false]
  push_cast
  simp only [mul_sum]
  rw [← sub_eq_zero]
  simp only [mul_zero, add_zero, mul_one]
  have : ∀ a b : ℤ, a + -1 * f 1 - (-f 1 - b) = a + b := fun a b => by ring
  rw [this, ← sum_add_distrib]
  refine sum_eq_zero fun k _ => ?_
  rw [← sum_add_distrib]
  refine sum_eq_zero fun m _ => ?_
  ring

/-- The alternating numbers of chains, without and with the length as a weight. -/
theorem sum_chainCount (n : ℕ) : ∀ M, n < M + 1 → n ≠ 0 →
    ∑ k ∈ range (M + 1), (-1 : ℤ) ^ k * chainCount k n = (-1) ^ n ∧
    ∑ k ∈ range (M + 1), (-1 : ℤ) ^ k * k * chainCount k n = (-2) ^ n - (-1) ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M hM hn
    obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    have hz : ∀ (f : ℕ → ℤ), ∑ k ∈ range (M + 1), (-1 : ℤ) ^ k * f k * chainCount k 0 = 0 :=
      fun f => sum_eq_zero fun k _ => by
        rcases k with _ | k
        · simp [chainCount]
        · rw [chainCount_of_lt _ _ (Nat.succ_pos k)]; simp
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    constructor
    · have h1 := alternating_step M (n' + 1) hn fun _ => 1
      simp only [mul_one] at h1
      rw [h1, sum_range_succ']
      have h2 := hz fun _ => 1
      simp only [mul_one] at h2
      rw [h2, sum_congr rfl fun m hm => by
        rw [(ih (m + 1) (by have := mem_range.mp hm; omega) M
          (by have := mem_range.mp hm; omega) (Nat.succ_ne_zero m)).1]]
      have h3 := sum_choose_neg_one (n' + 1) (-1)
      rw [sum_range_succ'] at h3
      simp at h3 ⊢
      linarith
    · have h1 := alternating_step M (n' + 1) hn fun k => (k : ℤ)
      rw [h1, sum_range_succ']
      have h2 := hz fun k => ((k + 1 : ℕ) : ℤ)
      rw [h2]
      have h4 : ∀ m ∈ range n', ((n' + 1).choose (m + 1) : ℤ) * ∑ k ∈ range (M + 1),
          (-1 : ℤ) ^ k * ((k + 1 : ℕ) : ℤ) * chainCount k (m + 1) =
            ((n' + 1).choose (m + 1) : ℤ) * (-2) ^ (m + 1) := fun m hm => by
        have h5 := ih (m + 1) (by have := mem_range.mp hm; omega) M
          (by have := mem_range.mp hm; omega) (Nat.succ_ne_zero m)
        congr 1
        rw [← sub_add_cancel ((-2 : ℤ) ^ (m + 1)) ((-1) ^ (m + 1)), ← h5.2, ← h5.1,
          ← sum_add_distrib]
        exact sum_congr rfl fun k _ => by push_cast; ring
      rw [sum_congr rfl h4]
      have h3 := sum_choose_neg_one (n' + 1) (-2)
      rw [sum_range_succ'] at h3
      norm_num at h3 ⊢
      linarith

end UnexpectedParametersAcyclic
