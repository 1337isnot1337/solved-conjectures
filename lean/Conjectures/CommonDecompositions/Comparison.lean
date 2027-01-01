import Conjectures.CommonDecompositions.Lower
import Conjectures.CommonDecompositions.Odd
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# The odd count (7) and the comparisons of Section 10

The largest number of odd components at the size of a spanning star, and how the two formulas
compare with the estimates printed by Chung, Erdős and Graham.
-/

namespace CommonDecompositions

open Finset Filter Topology

/-! ### The largest odd count -/

/-- Isolated edges beside a graph `R` lie in no two-edge star, so a maximum family of two-edge
stars of the union uses edges of `R` only. -/
lemma card_sub_oddNum_le {V : Type*} [DecidableEq V] [Fintype V] [Nonempty V]
    {I R : Finset (Sym2 V)} (hl : Loopless (I ∪ R)) (hI : IsMatching I) (hIR : VDisj I R) :
    (I ∪ R).card - oddNum (I ∪ R) ≤ R.card := by
  obtain ⟨C, hC, hCd, hCc⟩ := (max_cherries hl).1
  have hCR : ∀ c ∈ C, c ⊆ R := by
    intro c hc' e he
    obtain ⟨⟨h2, -, v, hv⟩, hsub⟩ := hC c hc'
    rcases mem_union.1 (hsub he) with heI | heR
    swap
    · exact heR
    obtain ⟨f, hf, hfe⟩ := exists_mem_ne (show 1 < c.card by omega) e
    rcases mem_union.1 (hsub hf) with hfI | hfR
    · exact absurd (hI.2 f hfI e heI v (hv f hf) (hv e he)) hfe
    · exact absurd (hv f hf) (hIR e heI f hfR v (hv e he))
  have h3 : (C.biUnion id).card = 2 * C.card := by
    rw [card_biUnion (show (C : Set (Finset (Sym2 V))).PairwiseDisjoint id from hCd), mul_comm]
    exact sum_const_nat (m := 2) fun c hc' => (hC c hc').1.1
  have h4 := card_le_card (biUnion_subset.2 hCR : C.biUnion id ⊆ R)
  obtain ⟨p, hp⟩ := oddNum_parity hl
  omega

/-- (6) and (7): the largest number `j` of components with an odd number of edges, over the
graphs on `n` vertices with `n - 1` edges, is `2Q + 1 - n`, so that `(n - 1 + j) / 2 = Q`. -/
theorem isGreatest_oddComponents {n : ℕ} (hn : 10 ^ 6 ≤ n) :
    IsGreatest {o | ∃ G : Finset (Sym2 (Fin n)), Loopless G ∧ G.card = n - 1 ∧
      oddComponents G = o} (2 * Q n + 1 - n) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hQ := Q_large hn
  constructor
  swap
  · rintro o ⟨G, hG, hc, rfl⟩
    rw [← oddNum_eq_oddComponents]
    have := oddNum_le_Q hn hG hc
    omega
  obtain ⟨I, R, hI, hIR, hR, hRl, hIc, hc⟩ := exists_odd_graph hn
  have hl : Loopless (I ∪ R) := fun e he => (mem_union.1 he).elim (hI.1 e) (hRl e)
  refine ⟨I ∪ R, hl, hc, ?_⟩
  rw [← oddNum_eq_oddComponents]
  have hup := oddNum_le_Q hn hl hc
  have h2 := card_sub_oddNum_le hl hI hIR
  have h4 : (I ∪ R).card = I.card + R.card := card_union_of_disjoint hIR.disjoint
  obtain ⟨p, hp⟩ := oddNum_parity hl
  obtain ⟨k, hk⟩ := hR
  omega

/-- The converse of (6): every positive `t` satisfying the three conditions is reached by a
graph with `n - 1` edges, made of `t - 1` isolated edges and `n - t` further edges. -/
theorem exists_of_admissible {n t : ℕ} (ht : 1 ≤ t) (hp : t % 2 = (n - 1) % 2) (h2 : 2 * t ≤ n)
    (hc : n - 1 ≤ t - 1 + (n - 2 * (t - 1)).choose 2) :
    ∃ G : Finset (Sym2 (Fin n)), Loopless G ∧ G.card = n - 1 ∧ t ≤ oddComponents G := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set k := t - 1 with hk
  obtain ⟨hIc, hIm, hIv⟩ := isoN_spec k
  have hIv' : ∀ e ∈ isoN k, ∀ v ∈ e, v < n := fun e he v hv => by
    have := hIv e he v hv
    omega
  set W : Finset (Fin n) := univ.filter fun v => 2 * k ≤ (v : ℕ) with hW
  have hWc : W.card = n - 2 * k := by
    have : W.card = (Ico (2 * k) n).card := by
      refine card_bij (fun v _ => (v : ℕ)) (fun v hv => ?_) (fun a _ b _ h => Fin.ext h)
        (fun b hb => ?_)
      · exact mem_Ico.2 ⟨(mem_filter.1 hv).2, v.2⟩
      · rw [mem_Ico] at hb
        exact ⟨⟨b, hb.2⟩, mem_filter.2 ⟨mem_univ _, hb.1⟩, rfl⟩
    rw [this, Nat.card_Ico]
  set K := W.offDiag.image fun p => s(p.1, p.2) with hK
  have hKc : K.card = (n - 2 * k).choose 2 := by
    rw [hK, ← hWc]
    exact Sym2.card_image_offDiag W
  obtain ⟨R, hRK, hRc⟩ := exists_subset_card_eq (show n - 1 - k ≤ K.card by omega)
  have hRmem : ∀ e ∈ R, ¬ e.IsDiag ∧ ∀ v ∈ e, 2 * k ≤ (v : ℕ) := by
    intro e he
    obtain ⟨p, hp', rfl⟩ := mem_image.1 (hRK he)
    rw [mem_offDiag] at hp'
    refine ⟨by simpa using hp'.2.2, fun v hv => ?_⟩
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    exacts [(mem_filter.1 hp'.1).2, (mem_filter.1 hp'.2.1).2]
  have hVD : VDisj (lift n (isoN k)) R := by
    intro e he f hf v hve hvf
    have h1 := (hRmem f hf).2 v hvf
    have h2 := hIv _ (mem_filter.1 he).2 v (Sym2.mem_map.2 ⟨v, hve, rfl⟩)
    omega
  have hImatch : IsMatching (lift n (isoN k)) := by
    refine ⟨loopless_lift hIm.1, fun e he f hf v hve hvf => ?_⟩
    refine Sym2.map.injective Fin.val_injective ?_
    exact hIm.2 _ (mem_filter.1 he).2 _ (mem_filter.1 hf).2 v
      (Sym2.mem_map.2 ⟨v, hve, rfl⟩) (Sym2.mem_map.2 ⟨v, hvf, rfl⟩)
  have hIl : (lift n (isoN k)).card = k := by rw [card_lift hIv', hIc]
  have hl : Loopless (lift n (isoN k) ∪ R) := fun e he =>
    (mem_union.1 he).elim (hImatch.1 e) fun h => (hRmem e h).1
  have h4 : (lift n (isoN k) ∪ R).card = n - 1 := by
    rw [card_union_of_disjoint hVD.disjoint, hIl, hRc]
    omega
  refine ⟨_, hl, h4, ?_⟩
  rw [← oddNum_eq_oddComponents]
  have h5 := card_sub_oddNum_le hl hImatch hVD
  obtain ⟨q, hq⟩ := oddNum_parity hl
  omega

/-! ### The lower order terms -/

/-- On p. 178 the pair estimate reads `2n/3 - 1/3 < U₂(n)`; the value `T n` does not satisfy
it. -/
theorem not_pair_lower_estimate {n : ℕ} (hn : 1 ≤ n) : ¬ 2 * (n : ℝ) / 3 - 1 / 3 < T n := by
  have h : 3 * T n + 1 ≤ 2 * n := by unfold T; omega
  have h' : 3 * (T n : ℝ) + 1 ≤ 2 * n := by exact_mod_cast h
  intro hlt
  linarith

/-- The difference `(2n - 1) / 3 - T n` in the three residue classes. -/
theorem sub_T (a : ℕ) :
    (1 ≤ a → (2 * ((3 * a : ℕ) : ℝ) - 1) / 3 - T (3 * a) = 2 / 3) ∧
    (2 * ((3 * a + 1 : ℕ) : ℝ) - 1) / 3 - T (3 * a + 1) = 1 / 3 ∧
    (2 * ((3 * a + 2 : ℕ) : ℝ) - 1) / 3 - T (3 * a + 2) = 0 := by
  refine ⟨fun ha => ?_, ?_, ?_⟩
  · have h : T (3 * a) + 1 = 2 * a := by unfold T; omega
    have h' : (T (3 * a) : ℝ) + 1 = 2 * a := by exact_mod_cast h
    push_cast
    linarith
  · have h : T (3 * a + 1) = 2 * a := by unfold T; omega
    rw [h]
    push_cast
    ring
  · have h : T (3 * a + 2) = 2 * a + 1 := by unfold T; omega
    rw [h]
    push_cast
    ring

/-- The difference `3n/4 - Q n`, up to one. -/
theorem deficit_bounds {n : ℕ} (hn : 1 ≤ n) :
    (1 + Real.sqrt (n - 1)) / 4 ≤ 3 * n / 4 - Q n ∧
      3 * (n : ℝ) / 4 - Q n < (1 + Real.sqrt (n - 1)) / 4 + 1 := by
  obtain ⟨h1, h2⟩ := Q_spec hn
  constructor <;> linarith

/-- The difference from `√n / 4` is bounded. -/
lemma abs_deficit_sub {n : ℕ} (hn : 1 ≤ n) :
    |3 * (n : ℝ) / 4 - Q n - Real.sqrt n / 4| ≤ 2 := by
  obtain ⟨h1, h2⟩ := deficit_bounds hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : Real.sqrt (n - 1) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
  have h4 : Real.sqrt n ≤ Real.sqrt (n - 1) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    have := Real.sq_sqrt (show (0 : ℝ) ≤ n - 1 by linarith)
    have := Real.sqrt_nonneg ((n : ℝ) - 1)
    nlinarith
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma tendsto_sqrt_nat : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- The deficit from `3n/4` grows as `√n / 4`. -/
theorem tendsto_deficit :
    Tendsto (fun n : ℕ => (3 * (n : ℝ) / 4 - Q n) / Real.sqrt n) atTop (𝓝 (1 / 4)) := by
  have h0 : Tendsto (fun n : ℕ => 2 / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_nat
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have e : (3 * (n : ℝ) / 4 - Q n) / Real.sqrt n - 1 / 4 =
      (3 * (n : ℝ) / 4 - Q n - Real.sqrt n / 4) / Real.sqrt n := by
    field_simp
  rw [e, Real.norm_eq_abs, abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right (abs_deficit_sub hn) hs.le

/-- No bounded error: `U n = 3n/4 + O(1)` (p. 172) fails for the formula `Q n`. -/
theorem not_bounded_error : ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |(Q n : ℝ) - 3 * n / 4| ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨n, h1, h2⟩ := ((tendsto_sqrt_nat.eventually_gt_atTop (4 * (C + 2))).and
    (eventually_ge_atTop 1)).exists
  have h3 := (abs_le.1 (hC n h2)).1
  have h4 := (abs_le.1 (abs_deficit_sub h2)).1
  linarith

/-- The two estimates of pp. 177 and 178 that are consistent with the formula. -/
theorem consistent_estimates {n : ℕ} (hn : 4 ≤ n) :
    3 * (n : ℝ) / 4 - Real.sqrt (n - 1) < Q n ∧ (Q n : ℝ) ≤ 3 * n / 4 := by
  obtain ⟨h1, h2⟩ := deficit_bounds (show 1 ≤ n by omega)
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : 17 / 10 ≤ Real.sqrt (n - 1) := by
    refine Real.le_sqrt_of_sq_le ?_
    norm_num
    linarith
  exact ⟨by linarith, by linarith⟩

/-- `Q / n → 3 / 4`. -/
theorem tendsto_Q_div : Tendsto (fun n : ℕ => (Q n : ℝ) / n) atTop (𝓝 (3 / 4)) := by
  have h0 : Tendsto (fun n : ℕ => 1 / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_nat
  have h1 := h0.mul tendsto_deficit
  rw [zero_mul] at h1
  have h2 := h1.const_sub (3 / 4 : ℝ)
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn'.le
  rw [div_mul_div_comm, one_mul, hs]
  field_simp
  ring

/-- `j / n → 1 / 2`, where `j = 2Q + 1 - n`. -/
theorem tendsto_oddCount_div :
    Tendsto (fun n : ℕ => ((2 * Q n + 1 - n : ℕ) : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  have h1 := ((tendsto_Q_div.const_mul 2).add
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).sub_const 1
  have e : (2 : ℝ) * (3 / 4) + 0 - 1 = 1 / 2 := by norm_num
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (10 ^ 6)] with n hn
  have hQ := Q_large hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Nat.cast_sub (show n ≤ 2 * Q n + 1 by omega)]
  push_cast
  field_simp

end CommonDecompositions
