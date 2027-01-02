import Conjectures.Erdos813LocalTriangle.Grid
import Mathlib.Tactic.LinearCombination

/-!
# The bound for long rows, equation (9)
-/

open Finset Classical

noncomputable section

namespace Erdos813LocalTriangle

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {A : ℕ}
  {X : V → Finset V} {v : V} {p D : ℕ} {S : Finset V} {W : V → Finset V} {c : V → V → Finset V}

/-- The label `z` occurs in at least three rows of the column `w`. -/
def Heavy (S : Finset V) (W : V → Finset V) (c : V → V → Finset V) (w z : V) : Prop :=
  2 < #(S.filter fun u => w ∈ W u ∧ z ∈ c u w)

/-- The labels kept for the grid estimate. -/
def kept (G : SimpleGraph V) (v : V) (S : Finset V) (W : V → Finset V) (c : V → V → Finset V)
    (u w : V) : Finset V :=
  if u ∈ S ∧ w ∈ W u then (c u w \ iso G v).filter fun z => ¬ Heavy S W c w z else ∅

lemma mem_kept {u w z : V} : z ∈ kept G v S W c u w ↔
    (u ∈ S ∧ w ∈ W u) ∧ (z ∈ c u w ∧ z ∉ iso G v) ∧ ¬ Heavy S W c w z := by
  unfold kept
  split_ifs with h <;> simp [h]

/-- Labels repeated in many rows cost at most `A` in each row. -/
theorem Good.heavy_row (h : Good G A) (hc : Cells G X v p S W c) {u : V} (hu : u ∈ S) :
    ∑ w ∈ W u, #((c u w).filter (Heavy S W c w)) ≤ A := by
  rw [← card_biUnion fun w hw w' hw' hne =>
    (hc.disj u hu w hw w' hw' hne).mono (filter_subset _ _) (filter_subset _ _)]
  refine h.ind _ fun z hz z' hz' ha => ?_
  obtain ⟨w, hw, hz⟩ := mem_biUnion.1 hz
  obtain ⟨w', hw', hz'⟩ := mem_biUnion.1 hz'
  obtain ⟨hz, hh⟩ := mem_filter.1 hz
  obtain ⟨hz', hh'⟩ := mem_filter.1 hz'
  by_cases hww : w = w'
  · subst hww
    have s1 := hc.mem u hu w hw z hz
    have s2 := hc.mem u hu w hw z' hz'
    exact h.four u w z z' s1.2.2.1 s1.2.2.2.2.2.1.symm s2.2.2.2.2.2.1.symm
      s1.2.2.2.2.2.2.symm s2.2.2.2.2.2.2.symm ha
  have pick : ∀ (T : Finset V) (a b : V), 2 < #T → ∃ x ∈ T, x ≠ a ∧ x ≠ b := by
    intro T a b hT
    have : 0 < #(T \ {a, b}) := by
      have h1 := le_card_sdiff ({a, b} : Finset V) T
      have h2 : #({a, b} : Finset V) ≤ 2 := card_le_two
      omega
    obtain ⟨x, hx⟩ := card_pos.1 this
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hx
    exact ⟨x, hx.1, hx.2⟩
  obtain ⟨x, hx, hxw, -⟩ := pick _ w' w' hh
  obtain ⟨y, hy, hyw, hyx⟩ := pick _ w x hh'
  simp only [mem_filter] at hx hy
  have s1 := hc.mem x hx.1 w hx.2.1 z hx.2.2
  have s2 := hc.mem y hy.1 w' hy.2.1 z' hy.2.2
  rcases h.meet s1.2.1 s2.2.1 s1.2.2 s2.2.2 ha with e | e | e | e
  · exact hyx e.symm
  · exact hxw e
  · exact hyw e.symm
  · exact hww e

/-- A label outside the isolated class occurs in at most four columns. -/
theorem Good.card_columns (h : Good G A) (hc : Cells G X v p S W c) (z : V) :
    #(univ.filter fun w => ∃ u, z ∈ kept G v S W c u w) ≤ 4 := by
  rcases (univ.filter fun w => ∃ u, z ∈ kept G v S W c u w).eq_empty_or_nonempty with he | ⟨w, hw⟩
  · simp [he]
  obtain ⟨-, u, hz⟩ := mem_filter.1 hw
  obtain ⟨⟨hu, hw⟩, ⟨hz, hi⟩, -⟩ := mem_kept.1 hz
  obtain ⟨x, y, hxy⟩ := h.cover (hc.mem u hu w hw z hz).2.1 hi
  let P : V → Finset V := fun x => univ.filter fun w => x ∈ S ∧ w ∈ W x ∧ z ∈ c x w
  have hP : ∀ x, #(P x) ≤ 1 := by
    intro x
    refine card_le_one.2 fun w hw w' hw' => ?_
    simp only [P, mem_filter, mem_univ, true_and] at hw hw'
    by_contra hne
    exact disjoint_left.1 (hc.disj x hw.1 w hw.2.1 w' hw'.2.1 hne) hw.2.2 hw'.2.2
  have hsub : (univ.filter fun w => ∃ u, z ∈ kept G v S W c u w) ⊆ {x, y} ∪ (P x ∪ P y) := by
    intro w hw
    obtain ⟨-, u, hz⟩ := mem_filter.1 hw
    obtain ⟨⟨hu, hw⟩, ⟨hz, -⟩, -⟩ := mem_kept.1 hz
    have := hxy _ _ (hc.mem u hu w hw z hz).2.2
    simp only [mem_union, mem_insert, mem_singleton, P, mem_filter, mem_univ, true_and]
    rcases this with rfl | rfl | rfl | rfl <;> simp [hu, hw, hz]
  have h1 := card_le_card hsub
  have h2 := card_union_le ({x, y} : Finset V) (P x ∪ P y)
  have h3 := card_union_le (P x) (P y)
  have h4 : #({x, y} : Finset V) ≤ 2 := card_le_two
  have := hP x
  have := hP y
  omega

/-- The labels of a column restricted to the rows in `R`. -/
def column (G : SimpleGraph V) (v : V) (S : Finset V) (W : V → Finset V) (c : V → V → Finset V)
    (R : Finset V) (w : V) : Finset V := R.biUnion fun u => kept G v S W c u w

/-- The estimate for the column sizes. -/
theorem Good.column_sizes (h : Good G A) (hc : Cells G X v p S W c) (hD : 1 ≤ D)
    (hdeg : ∀ u, ∀ z ∈ X u, #(X u ∩ nb G z) ≤ D) (R : Finset V) :
    ∑ w ∈ Rᶜ, (#(column G v S W c R w) : ℝ) /
      (D + √(#(column G v S W c R w) : ℝ) + 1) ≤ 9 * A := by
  set C := column G v S W c R with hCdef
  have hmC : ∀ w z, z ∈ C w ↔ ∃ u ∈ R, z ∈ kept G v S W c u w := by
    intro w z; simp [hCdef, column]
  have hCn : ∀ w, C w ⊆ nb G w := by
    intro w z hz
    obtain ⟨u, -, hz⟩ := (hmC w z).1 hz
    obtain ⟨⟨hu, hw⟩, ⟨hz, -⟩, -⟩ := mem_kept.1 hz
    exact mem_nb.2 (hc.mem u hu w hw z hz).2.2.2.2.2.2.symm
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  obtain ⟨J, o, hJ, ho, hs⟩ := greedy_columns G C (fun w => D + √(#(C w) : ℝ) + 1)
    (fun w => by positivity) (by
      intro w T hT
      obtain ⟨J, hJT, hJi, hJc⟩ := h.exists_ind w (hT.trans (hCn w))
      refine ⟨J, hJT, hJi, ?_⟩
      have h1 : (#T : ℝ) ≤ #J * (#J + 1) := by exact_mod_cast hJc
      have h2 : (#T : ℝ) ≤ #(C w) := by exact_mod_cast card_le_card hT
      have h3 : (#T : ℝ) ≤ √(#(C w) : ℝ) ^ 2 := by rwa [Real.sq_sqrt (Nat.cast_nonneg _)]
      have h4 := Real.sqrt_nonneg (#(C w) : ℝ)
      have h5 : (0 : ℝ) ≤ #J := Nat.cast_nonneg _
      rcases le_total (#J : ℝ) √(#(C w) : ℝ) with h6 | h6
      · nlinarith
      · nlinarith) Rᶜ
  have hload : ∀ z ∈ J, ∑ w ∈ Rᶜ.filter (· ≠ o z),
      (#((C w).filter fun y => y = z ∨ G.Adj z y) : ℝ) / (D + √(#(C w) : ℝ) + 1) ≤ 8 := by
    intro z hz
    obtain ⟨hoR, hzo⟩ := ho z hz
    obtain ⟨u', hu'R, hzk⟩ := (hmC _ _).1 hzo
    obtain ⟨⟨hu', hw'⟩, ⟨hzc, -⟩, -⟩ := mem_kept.1 hzk
    have sz := hc.mem u' hu' _ hw' z hzc
    have hT : ∀ w ∈ Rᶜ.filter (· ≠ o z), ∀ y ∈ C w, y = z ∨ G.Adj z y →
        y ∈ insert z (X u' ∩ nb G z) := by
      intro w hw y hy hyz
      rcases hyz with rfl | hyz
      · exact mem_insert_self _ _
      obtain ⟨hwR, hwo⟩ := mem_filter.1 hw
      obtain ⟨u, huR, hyk⟩ := (hmC _ _).1 hy
      obtain ⟨⟨hu, hw⟩, ⟨hyc, -⟩, -⟩ := mem_kept.1 hyk
      have sy := hc.mem u hu _ hw y hyc
      have huu : u = u' := by
        rcases h.meet sy.2.1 sz.2.1 sy.2.2 sz.2.2 hyz.symm with e | e | e | e
        · exact e
        · exact absurd (e ▸ huR) (mem_compl.1 hoR)
        · exact absurd (e ▸ hu'R) (mem_compl.1 hwR)
        · exact absurd e hwo
      exact mem_insert_of_mem (mem_inter.2 ⟨huu ▸ sy.1, mem_nb.2 hyz⟩)
    have hcount : ∑ w ∈ Rᶜ.filter (· ≠ o z), #((C w).filter fun y => y = z ∨ G.Adj z y) ≤
        8 * D := by
      have e1 : ∀ w ∈ Rᶜ.filter (· ≠ o z), #((C w).filter fun y => y = z ∨ G.Adj z y) ≤
          ∑ y ∈ insert z (X u' ∩ nb G z), if ∃ u, y ∈ kept G v S W c u w then 1 else 0 := by
        intro w hw
        rw [← card_filter]
        refine card_le_card fun y hy => ?_
        obtain ⟨hy, h1⟩ := mem_filter.1 hy
        obtain ⟨u, -, h2⟩ := (hmC _ _).1 hy
        exact mem_filter.2 ⟨hT w hw y hy h1, u, h2⟩
      refine (sum_le_sum e1).trans ?_
      rw [sum_comm]
      have e2 : ∀ y ∈ insert z (X u' ∩ nb G z), (∑ w ∈ Rᶜ.filter (· ≠ o z),
          if ∃ u, y ∈ kept G v S W c u w then 1 else 0) ≤ 4 := by
        intro y _
        rw [← card_filter]
        exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (h.card_columns hc y)
      refine (sum_le_card_nsmul _ _ _ e2).trans ?_
      have := card_insert_le z (X u' ∩ nb G z)
      have := hdeg u' z sz.1
      rw [smul_eq_mul]
      omega
    calc _ ≤ ∑ w ∈ Rᶜ.filter (· ≠ o z),
          (#((C w).filter fun y => y = z ∨ G.Adj z y) : ℝ) / D := by
          gcongr with w
          linarith [Real.sqrt_nonneg (#(C w) : ℝ)]
      _ = ((∑ w ∈ Rᶜ.filter (· ≠ o z), #((C w).filter fun y => y = z ∨ G.Adj z y) : ℕ) : ℝ) / D := by
          rw [← sum_div]; push_cast; rfl
      _ ≤ 8 := by
          rw [div_le_iff₀ (by linarith)]
          exact_mod_cast hcount
  have hJA : (#J : ℝ) ≤ A := by exact_mod_cast h.ind J hJ
  have h2 : ∑ z ∈ J, ∑ w ∈ Rᶜ.filter (· ≠ o z),
      (#((C w).filter fun y => y = z ∨ G.Adj z y) : ℝ) / (D + √(#(C w) : ℝ) + 1) ≤ #J * 8 := by
    have := sum_le_card_nsmul J _ _ hload
    rwa [nsmul_eq_mul] at this
  linarith

omit [Fintype V] in
/-- The square sum of the row lengths of an array with entries at most `p`, rows of length at most
`p * A` and column sizes `m w` as in `Good.column_sizes`. -/
theorem array_sum (R Q : Finset V) (k : V → V → ℕ) (m : V → ℕ) (p A D : ℕ) (hD' : (1 : ℝ) ≤ D)
    (hkp : ∀ u w, k u w ≤ p) (hkC : ∀ w, ∑ u ∈ R, k u w ≤ 2 * m w)
    (hrow : ∀ u, ∑ w ∈ Q, k u w ≤ p * A)
    (hsize : ∑ w ∈ Q, (m w : ℝ) / (D + √(m w : ℝ) + 1) ≤ 9 * A) :
    ∑ u ∈ R, (∑ w ∈ Q, k u w) ^ 2 ≤ 3024 * p * A ^ 2 * D := by
  have hsq : ∀ w, √(m w : ℝ) ^ 2 = m w := fun w => Real.sq_sqrt (Nat.cast_nonneg _)
  have h0 : ∀ w, 0 ≤ (m w : ℝ) / (D + √(m w : ℝ) + 1) := fun w => by positivity
  set Q₁ := Q.filter fun w => √(m w : ℝ) ≤ D with hQ₁
  set Q₂ := Q.filter fun w => ¬ √(m w : ℝ) ≤ D with hQ₂
  have small : ∑ w ∈ Q₁, (m w : ℝ) ≤ 27 * A * D := by
    have : ∀ w ∈ Q₁, (m w : ℝ) ≤ 3 * D * ((m w : ℝ) / (D + √(m w : ℝ) + 1)) := by
      intro w hw
      have hw := (mem_filter.1 hw).2
      rw [mul_div_assoc', le_div_iff₀ (by positivity), mul_comm]
      gcongr
      linarith
    calc _ ≤ _ := sum_le_sum this
      _ ≤ 3 * D * (9 * A) := by
          rw [← mul_sum]; gcongr
          exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ => h0 w).trans hsize
      _ = _ := by ring
  have big : ∑ w ∈ Q₂, √(m w : ℝ) ≤ 27 * A := by
    have : ∀ w ∈ Q₂, √(m w : ℝ) ≤ 3 * ((m w : ℝ) / (D + √(m w : ℝ) + 1)) := by
      intro w hw
      have hw := not_le.1 (mem_filter.1 hw).2
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith [hsq w]
    calc _ ≤ _ := sum_le_sum this
      _ ≤ 3 * (9 * A) := by
          rw [← mul_sum]; gcongr
          exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ => h0 w).trans hsize
      _ = _ := by ring
  have hkC' : ∀ w, ∑ u ∈ R, (k u w : ℝ) ≤ 2 * m w := fun w => by exact_mod_cast hkC w
  have f1 : ∑ u ∈ R, (∑ w ∈ Q₁, (k u w : ℝ)) ^ 2 ≤ 54 * p * A ^ 2 * D := by
    calc ∑ u ∈ R, (∑ w ∈ Q₁, (k u w : ℝ)) ^ 2
        ≤ ∑ u ∈ R, (p * A) * ∑ w ∈ Q₁, (k u w : ℝ) := by
          refine sum_le_sum fun u _ => ?_
          rw [pow_two]
          gcongr
          have := (sum_le_sum_of_subset (f := k u) (filter_subset _ _ : Q₁ ⊆ Q)).trans (hrow u)
          exact_mod_cast this
      _ = (p * A) * ∑ w ∈ Q₁, ∑ u ∈ R, (k u w : ℝ) := by rw [← mul_sum, sum_comm]
      _ ≤ (p * A) * ∑ w ∈ Q₁, 2 * (m w : ℝ) := by gcongr with w; exact hkC' w
      _ = 2 * (p * A) * ∑ w ∈ Q₁, (m w : ℝ) := by rw [← mul_sum]; ring
      _ ≤ 2 * (p * A) * (27 * A * D) := by gcongr
      _ = _ := by ring
  have f2 : ∑ u ∈ R, (∑ w ∈ Q₂, (k u w : ℝ)) ^ 2 ≤ 1458 * p * A ^ 2 * D := by
    have hpos : ∀ w ∈ Q₂, 0 < √(m w : ℝ) := fun w hw => by
      have := not_le.1 (mem_filter.1 hw).2; linarith
    calc ∑ u ∈ R, (∑ w ∈ Q₂, (k u w : ℝ)) ^ 2
        ≤ ∑ u ∈ R, (∑ w ∈ Q₂, √(m w : ℝ)) * ∑ w ∈ Q₂, (k u w : ℝ) ^ 2 / √(m w : ℝ) := by
          refine sum_le_sum fun u _ => ?_
          refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun w _ => Real.sqrt_nonneg _)
            (fun w _ => by positivity) fun w hw => ?_
          have := (hpos w hw).ne'
          exact le_of_eq (by field_simp)
      _ = (∑ w ∈ Q₂, √(m w : ℝ)) * ∑ w ∈ Q₂, (∑ u ∈ R, (k u w : ℝ) ^ 2) / √(m w : ℝ) := by
          rw [← mul_sum, sum_comm]; simp only [sum_div]
      _ ≤ (27 * A) * ∑ w ∈ Q₂, 2 * p * √(m w : ℝ) := by
          refine mul_le_mul big ?_ (sum_nonneg fun w _ => by positivity) (by positivity)
          refine sum_le_sum fun w hw => ?_
          rw [div_le_iff₀ (hpos w hw)]
          calc ∑ u ∈ R, (k u w : ℝ) ^ 2 ≤ ∑ u ∈ R, p * (k u w : ℝ) := by
                refine sum_le_sum fun u _ => ?_
                rw [pow_two]; gcongr; exact_mod_cast hkp u w
            _ ≤ p * (2 * m w) := by rw [← mul_sum]; gcongr; exact hkC' w
            _ = _ := by linear_combination (-2 * (p : ℝ)) * hsq w
      _ ≤ (27 * A) * (2 * p * (27 * A)) := by rw [← mul_sum]; gcongr
      _ = 1458 * p * A ^ 2 * 1 := by ring
      _ ≤ _ := by gcongr
  have tot : ∑ u ∈ R, (∑ w ∈ Q, (k u w : ℝ)) ^ 2 ≤ 3024 * p * A ^ 2 * D := by
    calc ∑ u ∈ R, (∑ w ∈ Q, (k u w : ℝ)) ^ 2
        ≤ ∑ u ∈ R, (2 * (∑ w ∈ Q₁, (k u w : ℝ)) ^ 2 + 2 * (∑ w ∈ Q₂, (k u w : ℝ)) ^ 2) := by
          refine sum_le_sum fun u _ => ?_
          rw [← sum_filter_add_sum_filter_not Q fun w => √(m w : ℝ) ≤ D]
          nlinarith [sq_nonneg (∑ w ∈ Q₁, (k u w : ℝ) - ∑ w ∈ Q₂, (k u w : ℝ))]
      _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; linarith
  exact_mod_cast tot

/-- The square sum for a fixed separation of rows and columns. -/
theorem Good.split_bound (h : Good G A) (hc : Cells G X v p S W c) (hD : 1 ≤ D)
    (hdeg : ∀ u, ∀ z ∈ X u, #(X u ∩ nb G z) ≤ D) (R : Finset V) :
    ∑ u ∈ R, (∑ w ∈ Rᶜ, #(kept G v S W c u w)) ^ 2 ≤ 3024 * p * A ^ 2 * D := by
  set k : V → V → ℕ := fun u w => #(kept G v S W c u w) with hk
  set C := column G v S W c R with hC
  have hkp : ∀ u w, k u w ≤ p := by
    intro u w
    simp only [hk, kept]
    split_ifs with hh
    · rw [← hc.card u hh.1 w hh.2]
      exact card_le_card ((filter_subset _ _).trans sdiff_subset)
    · simp
  have hkC : ∀ w, ∑ u ∈ R, k u w ≤ 2 * #(C w) := by
    intro w
    have e1 : ∀ u ∈ R, k u w = ∑ z ∈ C w, if z ∈ kept G v S W c u w then 1 else 0 := by
      intro u hu
      rw [← card_filter]
      simp only [hk]
      congr 1
      ext z
      simp only [mem_filter]
      exact ⟨fun hz => ⟨mem_biUnion.2 ⟨u, hu, hz⟩, hz⟩, fun hz => hz.2⟩
    rw [sum_congr rfl e1, sum_comm, mul_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun z hz => ?_
    rw [← card_filter]
    obtain ⟨u, -, hz⟩ := mem_biUnion.1 hz
    have hn := (mem_kept.1 hz).2.2
    refine le_trans (card_le_card fun u hu => ?_) (not_lt.1 hn)
    have := mem_kept.1 (mem_filter.1 hu).2
    exact mem_filter.2 ⟨this.1.1, this.1.2, this.2.1.1⟩
  have hrow : ∀ u, ∑ w ∈ Rᶜ, k u w ≤ p * A := by
    intro u
    by_cases hu : u ∈ S
    · calc ∑ w ∈ Rᶜ, k u w ≤ ∑ w, k u w := sum_le_sum_of_subset (subset_univ _)
        _ = ∑ w ∈ W u, k u w := by
            refine (sum_subset (subset_univ _) fun w _ hw => ?_).symm
            simp [hk, kept, hw]
        _ ≤ #(W u) * p := by
            rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun w _ => hkp u w
        _ ≤ p * A := by
            rw [mul_comm]; gcongr
            exact (card_le_card (hc.col u hu)).trans (h.common (mem_nb.1 (hc.row hu)))
    · simp [hk, kept, hu]
  exact array_sum R Rᶜ k (fun w => #(C w)) p A D (by exact_mod_cast hD) hkp hkC hrow
    (h.column_sizes hc hD hdeg R)

/-- Equation (9): the square sum over long rows at the center `v`. The set `W u` may be any set of
selected vertices of the row that are adjacent to `v`. -/
theorem Good.long_rows (h : Good G A) {X : V → Finset V} {p D : ℕ} (hX : ∀ u, X u ⊆ nb G u)
    (hp : ∀ u, Expands G p (X u)) (hp1 : 1 ≤ p) (hD : 1 ≤ D)
    (hdeg : ∀ u, ∀ z ∈ X u, #(X u ∩ nb G z) ≤ D) (v : V) (S : Finset V) (hS : S ⊆ nb G v)
    (W : V → Finset V) (hW : ∀ u ∈ S, W u ⊆ X u ∩ nb G v) (hlong : ∀ u ∈ S, 4 * A < p * #(W u)) :
    p * ∑ u ∈ S, #(W u) ^ 2 ≤ 10 ^ 5 * A ^ 2 * D := by
  obtain ⟨c, hc⟩ := h.exists_cells hX hp v S hS W hW
  have havg := average_subsets (fun u w => #(kept G v S W c u w)) (by
    intro u
    simp only [card_eq_zero]
    refine eq_empty_of_forall_notMem fun z hz => ?_
    have m := (mem_kept.1 hz).1
    have := mem_nb.1 (mem_inter.1 (hc.col u m.1 m.2)).2
    exact G.loopless.irrefl _ this) _ (h.split_bound hc hD hdeg)
  have hrow : ∀ u ∈ S, p * #(W u) ≤ 2 * ∑ w, #(kept G v S W c u w) := by
    intro u hu
    have h1 := (hc.row_split hu).1
    have h2 := h.heavy_row hc hu
    have h3 : #(iso G v ∩ X u) ≤ A := h.ind _ ((iso_ind G v).mono inter_subset_left)
    have h4 : ∑ w ∈ W u, #(c u w \ iso G v) ≤
        ∑ w ∈ W u, #(kept G v S W c u w) + ∑ w ∈ W u, #((c u w).filter (Heavy S W c w)) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun w hw => ?_
      refine le_trans (card_le_card fun z hz => ?_) (card_union_le _ _)
      obtain ⟨hz1, hz2⟩ := mem_sdiff.1 hz
      by_cases hh : Heavy S W c w z
      · exact mem_union_right _ (mem_filter.2 ⟨hz1, hh⟩)
      · exact mem_union_left _ (mem_kept.2 ⟨⟨hu, hw⟩, ⟨hz1, hz2⟩, hh⟩)
    have h5 : ∑ w ∈ W u, #(kept G v S W c u w) ≤ ∑ w, #(kept G v S W c u w) :=
      sum_le_sum_of_subset (subset_univ _)
    have h6 := hlong u hu
    omega
  have hfin : p * (p * ∑ u ∈ S, #(W u) ^ 2) ≤ p * (10 ^ 5 * A ^ 2 * D) := by
    calc p * (p * ∑ u ∈ S, #(W u) ^ 2) = ∑ u ∈ S, (p * #(W u)) ^ 2 := by
          rw [mul_sum, mul_sum]; exact sum_congr rfl fun u _ => by ring
      _ ≤ ∑ u ∈ S, (2 * ∑ w, #(kept G v S W c u w)) ^ 2 :=
          sum_le_sum fun u hu => Nat.pow_le_pow_left (hrow u hu) 2
      _ ≤ ∑ u, (2 * ∑ w, #(kept G v S W c u w)) ^ 2 := sum_le_sum_of_subset (subset_univ _)
      _ = 4 * ∑ u, (∑ w, #(kept G v S W c u w)) ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
      _ ≤ 4 * (8 * (3024 * p * A ^ 2 * D)) := by gcongr
      _ = 96768 * (p * A ^ 2 * D) := by ring
      _ ≤ 10 ^ 5 * (p * A ^ 2 * D) := by gcongr; norm_num
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hfin hp1

end Erdos813LocalTriangle
