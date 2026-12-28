import Conjectures.RamaniPortCost.Sparse
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# The four-row criterion
-/

namespace RamaniPortCost

open Finset

variable {V : Type*} [Fintype V]

/-- Every independent set of nonisolated vertices has at least its weight in neighbors.  The
procedure then removes nothing. -/
def NeighborhoodCondition (J : SimpleGraph V) (w : V → ℝ) : Prop :=
  ∀ S ⊆ nonisolates J, J.IsIndepSet (S : Set V) → wt w S ≤ wt w (nbr J (nonisolates J) S)

theorem productCost_eq_of_condition {J : SimpleGraph V} {w : V → ℝ} (hw : ∀ i, 0 < w i)
    (h : NeighborhoodCondition J w) {N : ℕ} (hN : 1 ≤ N) :
    productCost J w N = wt w (isolates J) + sideCeil N * wt w (nonisolates J)
      - roundGain N * indepWeight J w (nonisolates J) := by
  have := productCost_eq J hw (.stop h) hN
  simpa using this

theorem sideCeil_eq {N t : ℕ} (h1 : N ≤ t * t) (h2 : (t - 1) * (t - 1) < N) :
    sideCeil N = t := by
  have ht : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · omega
    · exact h
  apply le_antisymm
  · by_contra h
    have := lt_of_lt_sideCeil (not_le.1 h)
    omega
  · by_contra h
    have h3 := le_sideCeil_sq N
    have h4 := Nat.mul_self_le_mul_self (show sideCeil N ≤ t - 1 by omega)
    omega

theorem sideCeil_four : sideCeil 4 = 2 := sideCeil_eq (by norm_num) (by norm_num)

theorem roundGain_four : roundGain 4 = 0 := by
  rw [roundGain, sideCeil_four]; norm_num

/-- At four rows the only least-cost labels on the nonisolated vertices are all equal to two. -/
theorem labels_eq_two {J : SimpleGraph V} {w : V → ℝ} (hw : ∀ i, 0 < w i)
    (h : NeighborhoodCondition J w) {a : V → ℕ} (ha : ProductFeasible J 4 a)
    (hc : cost w a = productCost J w 4) : ∀ i ∈ nonisolates J, a i = 2 := by
  classical
  set W := nonisolates J with hW
  have hcW : ∑ i ∈ W, w i * (a i : ℝ) ≤ 2 * wt w W := by
    rw [productCost_eq_of_condition hw h (by norm_num), sideCeil_four, roundGain_four, cost,
      sum_isolates_add J] at hc
    have : wt w (isolates J) ≤ ∑ i ∈ isolates J, w i * (a i : ℝ) := sum_le_sum fun i _ =>
      le_mul_of_one_le_right (hw i).le (by exact_mod_cast ha.1 i)
    push_cast at hc
    linarith
  set U := W.filter fun i => a i = 1 with hU
  have hUW : U ⊆ W := filter_subset _ _
  have hUn : ∀ i ∈ U, ∀ j, J.Adj i j → 4 ≤ a j := by
    intro i hi j hij
    have := ha.2 i j hij
    rw [(mem_filter.1 hi).2] at this
    omega
  have ind : J.IsIndepSet (U : Set V) := by
    rw [isIndepSet_iff]
    intro i hi j hj hij
    have := hUn i hi j hij
    rw [(mem_filter.1 hj).2] at this
    omega
  have h2 : ∀ i ∈ W, i ∉ U → 2 ≤ a i := by
    intro i hi hiU
    have h1 := ha.1 i
    have h3 : a i ≠ 1 := fun e => hiU (mem_filter.2 ⟨hi, e⟩)
    omega
  have hUe : U = ∅ := by
    by_contra hne
    have hpos := wt_pos hw (nonempty_iff_ne_empty.2 hne)
    have key := sum_le_sum_nbr (J := J) hw (W := W) (U := U) (c := 1) (d := 1) zero_le_one
      (fun T hT => by
        rw [one_mul, one_mul]
        exact h T (hT.trans hUW) (ind.mono (by exact_mod_cast hT)))
      (φ := fun _ => 2) (ψ := fun j => a j - 2) (fun i hi j _ hij => by
        have := hUn i hi j hij
        omega)
    rw [one_mul, one_mul, ← sum_mul] at key
    have hYlab : ∑ j ∈ nbr J W U, w j * ((a j - 2 : ℕ) : ℝ) =
        ∑ j ∈ nbr J W U, w j * ((a j : ℝ) - 2) := by
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨_, i, hi, hij⟩ := mem_nbr.1 hj
      have := hUn i hi j hij
      rw [Nat.cast_sub (by omega)]; norm_num
    have hsplit := sum_split hUW ind fun i => w i * ((a i : ℝ) - 2)
    have e1 : ∑ i ∈ U, w i * ((a i : ℝ) - 2) = - wt w U := by
      rw [wt, ← sum_neg_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [(mem_filter.1 hi).2]; norm_num
    have e2 : 0 ≤ ∑ i ∈ W \ (U ∪ nbr J W U), w i * ((a i : ℝ) - 2) := by
      refine sum_nonneg fun i hi => mul_nonneg (hw i).le ?_
      rw [mem_sdiff, mem_union, not_or] at hi
      have : (2 : ℝ) ≤ a i := by exact_mod_cast h2 i hi.1 hi.2.1
      linarith
    have e3 : ∑ i ∈ W, w i * ((a i : ℝ) - 2) = ∑ i ∈ W, w i * (a i : ℝ) - 2 * wt w W := by
      simp only [mul_sub, sum_sub_distrib, wt, mul_sum]
      exact congrArg _ (sum_congr rfl fun i _ => mul_comm _ _)
    rw [hYlab] at key
    push_cast at key
    unfold wt at *
    linarith
  have h2' : ∀ i ∈ W, 2 ≤ a i := fun i hi => h2 i hi (by simp [hUe])
  intro i hi
  by_contra hne
  have hlt : 2 * wt w W < ∑ i ∈ W, w i * (a i : ℝ) := by
    rw [mul_comm, wt_mul]
    refine sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (by exact_mod_cast h2' j hj)
      (hw j).le) ⟨i, hi, mul_lt_mul_of_pos_left ?_ (hw i)⟩
    have := h2' i hi
    exact_mod_cast (by omega : 2 < a i)
  linarith

/-- Four rows and binary columns on the nonisolated vertices give a 3-coloring. -/
theorem colorable_of_binary {J : SimpleGraph V} {a : V → ℕ} (h : Realizable J 4 a)
    (h2 : ∀ i ∈ nonisolates J, a i = 2) : J.Colorable 3 := by
  classical
  obtain ⟨ψ, hψ⟩ := h
  have hval : ∀ i ∈ nonisolates J, ∀ r, (ψ i r : ℕ) < 2 := fun i hi r => h2 i hi ▸ (ψ i r).2
  have hsep : ∀ i j, J.Adj i j → ∀ r s, (ψ i r : ℕ) = ψ i s → (ψ j r : ℕ) = ψ j s → r = s :=
    fun i j hij r s h1 h2 => hψ i j hij (Prod.ext (Fin.ext h1) (Fin.ext h2))
  have hex : ∀ i ∈ nonisolates J, ∃ k : Fin 3, (ψ i k.succ : ℕ) = ψ i 0 := by
    intro i hi
    by_contra hno
    push Not at hno
    obtain ⟨j, hij⟩ := mem_nonisolates.1 hi
    have hj : j ∈ nonisolates J := mem_nonisolates.2 ⟨i, hij.symm⟩
    have b := hval i hi
    have b' := hval j hj
    have h0 := hno 0
    have h1 := hno 1
    have h2 := hno 2
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, ne_eq] at h0 h1
    change ¬ (ψ i 3 : ℕ) = _ at h2
    have c0 := b 0; have c1 := b 1; have c2 := b 2; have c3 := b 3
    have d1 := b' 1; have d2 := b' 2; have d3 := b' 3
    have e12 : (ψ j 1 : ℕ) ≠ ψ j 2 := fun e => absurd (hsep i j hij 1 2 (by omega) e) (by decide)
    have e13 : (ψ j 1 : ℕ) ≠ ψ j 3 := fun e => absurd (hsep i j hij 1 3 (by omega) e) (by decide)
    have e23 : (ψ j 2 : ℕ) ≠ ψ j 3 := fun e => absurd (hsep i j hij 2 3 (by omega) e) (by decide)
    omega
  choose f hf using hex
  refine ⟨SimpleGraph.Coloring.mk (fun i => if hi : i ∈ nonisolates J then f i hi else 0) ?_⟩
  intro i j hij h
  have hi : i ∈ nonisolates J := mem_nonisolates.2 ⟨j, hij⟩
  have hj : j ∈ nonisolates J := mem_nonisolates.2 ⟨i, hij.symm⟩
  simp only [dite_eq_left hi, dite_eq_left hj] at h
  exact Fin.succ_ne_zero _ (hsep i j hij _ 0 (hf i hi) (h ▸ hf j hj))

/-- Three equitable columns with `t` symbols that pairwise separate `N ≤ t²` rows. -/
theorem exists_three_columns {N t : ℕ} (ht : 1 ≤ t) (hN : N ≤ t * t) :
    ∃ T : Fin 3 → Fin N → Fin t, (∀ k, EquitableColumn (T k)) ∧
      ∀ k l, k ≠ l → Function.Injective fun r => (T k r, T l r) := by
  obtain ⟨c, hc, h1, h2⟩ := exists_equitable_extension ht (intervalCol_equitable (N := N) t ht)
    (residueCol_equitable N t ht) hN hN
  have h0 := interval_residue_injective ht ht hN
  have swap : ∀ {u v : Fin N → Fin t}, (Function.Injective fun r => (u r, v r)) →
      Function.Injective fun r => (v r, u r) := fun h r s hrs =>
    h (Prod.ext (Prod.ext_iff.1 hrs).2 (Prod.ext_iff.1 hrs).1)
  refine ⟨![intervalCol N t ht, residueCol N t ht, c], fun k => ?_, fun k l hkl => ?_⟩
  · fin_cases k
    · exact intervalCol_equitable t ht
    · exact residueCol_equitable N t ht
    · exact hc
  · fin_cases k <;> fin_cases l
    · exact absurd rfl hkl
    · exact h0
    · exact h1
    · exact swap h0
    · exact absurd rfl hkl
    · exact h2
    · exact swap h1
    · exact swap h2
    · exact absurd rfl hkl

theorem const_equitable (N : ℕ) : EquitableColumn (fun _ : Fin N => (0 : Fin 1)) := by
  intro x y
  rw [Subsingleton.elim x y]
  exact Nat.le_succ _

/-- A 3-colorable graph satisfying the neighborhood condition has an equitable array attaining the
product bound at every order. -/
theorem realize_of_colorable {J : SimpleGraph V} {w : V → ℝ} (hw : ∀ i, 0 < w i)
    (h : NeighborhoodCondition J w) (hcol : J.Colorable 3) {N : ℕ} (hN : 1 ≤ N) :
    ∃ a, EquitablyRealizable J N a ∧ cost w a = productCost J w N := by
  classical
  obtain ⟨col⟩ := hcol
  obtain ⟨M, hM, indM, hMw⟩ := exists_indepWeight J w (nonisolates J)
  obtain ⟨hs, hNs⟩ := mul_sub_roundGain hN
  have ht := sideCeil_pos hN
  obtain ⟨T, hT, hTs⟩ := exists_three_columns ht (le_sideCeil_sq N)
  let a : V → ℕ := fun i => if i ∈ isolates J then 1 else
    if i ∈ M then sideCeil N - roundGain N else sideCeil N
  have hiso : ∀ i j, J.Adj i j → i ∉ isolates J := fun i j hij hi => mem_isolates.1 hi j hij
  have hcolumn : ∀ i, ∃ c : Fin N → Fin (a i), EquitableColumn c ∧ (i ∉ isolates J →
      (i ∈ M → ∀ k, k ≠ col i → Function.Injective fun r => (T k r, c r)) ∧
      (i ∉ M → ∀ r s, c r = c s → T (col i) r = T (col i) s)) := by
    intro i
    by_cases hi : i ∈ isolates J
    · have : a i = 1 := by simp only [a, ite_eq_left hi]
      rw [this]
      exact ⟨_, const_equitable N, fun h => absurd hi h⟩
    by_cases hiM : i ∈ M
    · have : a i = sideCeil N - roundGain N := by simp only [a, ite_eq_right hi, ite_eq_left hiM]
      rw [this]
      obtain ⟨c, hc, h1, h2⟩ := exists_equitable_extension hs (hT (col i + 1)) (hT (col i + 2))
        (by rwa [mul_comm] at hNs) (by rwa [mul_comm] at hNs)
      refine ⟨c, hc, fun _ => ⟨fun _ k hk => ?_, fun h => absurd hiM h⟩⟩
      have : k = col i + 1 ∨ k = col i + 2 := by
        have third : ∀ k x : Fin 3, k ≠ x → k = x + 1 ∨ k = x + 2 := by decide
        exact third k _ hk
      rcases this with rfl | rfl <;> assumption
    · have : a i = sideCeil N := by simp only [a, ite_eq_right hi, ite_eq_right hiM]
      rw [this]
      exact ⟨T (col i), hT _, fun _ => ⟨fun h => absurd h hiM, fun _ _ _ h => h⟩⟩
  choose ψ hψ hs using hcolumn
  refine ⟨a, ⟨ψ, fun i j hij r s hrs => ?_, hψ⟩, ?_⟩
  · have hne := col.valid hij
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hrs
    have si := hs i (hiso i j hij)
    have sj := hs j (hiso j i hij.symm)
    by_cases hiM : i ∈ M <;> by_cases hjM : j ∈ M
    · exact absurd hij (isIndepSet_iff.1 indM i hiM j hjM)
    · exact si.1 hiM _ hne.symm (Prod.ext (sj.2 hjM r s h2) h1)
    · exact sj.1 hjM _ hne (Prod.ext (si.2 hiM r s h1) h2)
    · exact hTs _ _ hne (Prod.ext (si.2 hiM r s h1) (sj.2 hjM r s h2))
  · rw [productCost_eq_of_condition hw h hN, cost, sum_isolates_add J, ← hMw]
    have e1 : ∑ i ∈ isolates J, w i * (a i : ℝ) = wt w (isolates J) :=
      sum_congr rfl fun i hi => by simp only [a, ite_eq_left hi]; simp
    have e2 : ∑ i ∈ nonisolates J, w i * (a i : ℝ) = ∑ i ∈ nonisolates J, w i *
        ((if i ∈ M then sideCeil N - roundGain N else sideCeil N : ℕ) : ℝ) := by
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨j, hj⟩ := mem_nonisolates.1 hi
      simp only [a, ite_eq_right (hiso i j hj)]
    rw [e1, e2, residual_sum w hN hM]
    ring

/-- **Theorem 3.** -/
theorem four_row_criterion {J : SimpleGraph V} {w : V → ℝ} (hw : ∀ i, 0 < w i)
    (h : NeighborhoodCondition J w) :
    [∀ N, 1 ≤ N → portCost J w N = productCost J w N,
      portCost J w 4 = productCost J w 4,
      J.Colorable 3].TFAE := by
  tfae_have 1 → 2 := fun h => h 4 (by norm_num)
  tfae_have 2 → 3 := fun h4 => by
    obtain ⟨a, ha, hc⟩ := (portCost_isLeast J hw 4).1
    exact colorable_of_binary ha
      (labels_eq_two hw h (Realizable.productFeasible (by norm_num) ha) (hc.trans h4))
  tfae_have 3 → 1 := fun hcol N hN => by
    obtain ⟨a, ha, hc⟩ := realize_of_colorable hw h hcol hN
    exact portCost_eq_of_realizable J hw hN ha.realizable hc
  tfae_finish

/-- Theorem 3, equivalence of assertions 1 and 3. -/
theorem all_orders_iff {J : SimpleGraph V} {w : V → ℝ} (hw : ∀ i, 0 < w i)
    (h : NeighborhoodCondition J w) :
    (∀ N, 1 ≤ N → portCost J w N = productCost J w N) ↔ J.Colorable 3 :=
  (four_row_criterion hw h).out 1 3

/-- Theorem 3, equivalence of assertions 2 and 3. -/
theorem four_rows_iff {J : SimpleGraph V} {w : V → ℝ} (hw : ∀ i, 0 < w i)
    (h : NeighborhoodCondition J w) :
    portCost J w 4 = productCost J w 4 ↔ J.Colorable 3 :=
  (four_row_criterion hw h).out 2 3

/-- The last assertion of Theorem 3: an equitable optimal array at every order. -/
theorem exists_equitable_optimal {J : SimpleGraph V} {w : V → ℝ} (hw : ∀ i, 0 < w i)
    (h : NeighborhoodCondition J w) (hcol : J.Colorable 3) {N : ℕ} (hN : 1 ≤ N) :
    ∃ a, EquitablyRealizable J N a ∧ cost w a = portCost J w N := by
  obtain ⟨a, ha, hc⟩ := realize_of_colorable hw h hcol hN
  exact ⟨a, ha, hc.trans (portCost_eq_of_realizable J hw hN ha.realizable hc).symm⟩

end RamaniPortCost
