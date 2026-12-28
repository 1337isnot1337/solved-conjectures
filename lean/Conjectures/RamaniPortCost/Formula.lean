import Conjectures.RamaniPortCost.Product

/-!
# The cost formula and its leading term
-/

namespace RamaniPortCost

open Finset

variable {V : Type*} [Fintype V]

/-- The vertices with at least one neighbor. -/
noncomputable def nonisolates (J : SimpleGraph V) : Finset V := by
  classical exact univ.filter fun i => ∃ j, J.Adj i j

/-- The isolated vertices. -/
noncomputable def isolates (J : SimpleGraph V) : Finset V := by
  classical exact univ.filter fun i => ∀ j, ¬J.Adj i j

theorem mem_nonisolates {J : SimpleGraph V} {i : V} : i ∈ nonisolates J ↔ ∃ j, J.Adj i j := by
  simp [nonisolates]

theorem mem_isolates {J : SimpleGraph V} {i : V} : i ∈ isolates J ↔ ∀ j, ¬J.Adj i j := by
  simp [isolates]

theorem noIsolates_nonisolates (J : SimpleGraph V) : NoIsolates J (nonisolates J) :=
  fun _ hi => let ⟨j, hj⟩ := mem_nonisolates.1 hi; ⟨j, mem_nonisolates.2 ⟨_, hj.symm⟩, hj⟩

theorem sum_isolates_add (J : SimpleGraph V) (g : V → ℝ) :
    ∑ i, g i = ∑ i ∈ isolates J, g i + ∑ i ∈ nonisolates J, g i := by
  classical
  rw [← sum_filter_add_sum_filter_not univ (fun i => ∀ j, ¬J.Adj i j)]
  congr 1
  exact sum_congr (by ext; simp [mem_nonisolates]) fun _ _ => rfl

/-- **Theorem 2.**  The product bound `L_N` is computed by any run of the removal procedure started
from the nonisolated vertices, for every `N ≥ 1`. -/
theorem productCost_eq (J : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 < w i)
    {L : List (ℝ × ℝ)} {R : Finset V} (h : Reduction J w (nonisolates J) L R) {N : ℕ}
    (hN : 1 ≤ N) :
    productCost J w N = wt w (isolates J) + (L.map fun p => starMin N p.1 p.2).sum
      + sideCeil N * wt w R - roundGain N * indepWeight J w R := by
  classical
  have hrun : wt w (isolates J) + runCost J w N L R =
      wt w (isolates J) + (L.map fun p => starMin N p.1 p.2).sum
      + sideCeil N * wt w R - roundGain N * indepWeight J w R := by unfold runCost; ring
  rw [← hrun]
  apply le_antisymm
  · obtain ⟨a, ha1, -, hae, hac⟩ := h.upper hw hN (noIsolates_nonisolates J)
      (Nat.zero_le _) (fun _ _ _ _ => Nat.zero_le _)
    refine (productCost_isLeast J hw).2
      ⟨fun i => if i ∈ isolates J then 1 else a i, ⟨fun i => ?_, fun i j hij => ?_⟩, ?_⟩
    · dsimp only; split_ifs
      · exact le_rfl
      · exact ha1 i
    · dsimp only
      rw [ite_eq_right fun h => mem_isolates.1 h j hij,
        ite_eq_right fun h => mem_isolates.1 h i hij.symm]
      exact hae i (mem_nonisolates.2 ⟨j, hij⟩) j (mem_nonisolates.2 ⟨i, hij.symm⟩) hij
    · unfold cost
      rw [sum_isolates_add J, ← hac]
      congr 1
      · exact sum_congr rfl fun i hi => by simp only [ite_eq_left hi]; simp
      · refine sum_congr rfl fun i hi => ?_
        obtain ⟨j, hj⟩ := mem_nonisolates.1 hi
        simp only [ite_eq_right fun h => mem_isolates.1 h j hj]
  · obtain ⟨a, ha, hc⟩ := (productCost_isLeast J hw (N := N)).1
    rw [← hc]
    unfold cost
    rw [sum_isolates_add J]
    refine add_le_add (sum_le_sum fun i _ => ?_)
      (h.lower hw hN (noIsolates_nonisolates J) ha.1 fun i _ j _ => ha.2 i j)
    exact le_mul_of_one_le_right (hw i).le (by exact_mod_cast ha.1 i)

/-- The formula has the required input for every graph. -/
theorem exists_reduction_nonisolates (J : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 < w i) :
    ∃ L R, Reduction J w (nonisolates J) L R :=
  exists_reduction J hw _ (noIsolates_nonisolates J)

/-! ### The leading term -/

theorem le_starMin {N : ℕ} (hN : 1 ≤ N) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    2 * √(A * B) * √N ≤ starMin N A B := by
  obtain ⟨k, hk, h⟩ := (starMin_isLeast hN A B).1
  rw [← h]
  have h1 : (N : ℝ) ≤ k * (cdiv N k : ℝ) := by exact_mod_cast le_mul_ceilDiv (N := N) hk.1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ (cdiv N k : ℝ) := Nat.cast_nonneg _
  rw [mul_assoc, ← Real.sqrt_mul (mul_nonneg hA hB)]
  have h2 : √(A * B * N) ≤ √((A * k) * (B * (cdiv N k : ℝ))) := by
    refine Real.sqrt_le_sqrt ?_
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hA hB)
    linarith
  rw [Real.sqrt_mul (mul_nonneg hA hk0)] at h2
  nlinarith [sq_nonneg (√(A * k) - √(B * (cdiv N k : ℝ))), Real.sq_sqrt (mul_nonneg hA hk0),
    Real.sq_sqrt (mul_nonneg hB hc0)]

theorem starMin_le_sqrt {N : ℕ} (hN : 1 ≤ N) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    starMin N A B ≤ 2 * √(A * B) * √N + (A + B) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set x := √(B * N / A) with hx
  set y := √(A * N / B) with hy
  have hxpos : 0 < x := Real.sqrt_pos.2 (by positivity)
  have hypos : 0 < y := Real.sqrt_pos.2 (by positivity)
  have hxy : x * y = N := by
    rw [hx, hy, ← Real.sqrt_mul (by positivity)]
    rw [show B * N / A * (A * N / B) = (N : ℝ) * N by field_simp]
    exact Real.sqrt_mul_self hN'.le
  have hAx : A * x = √(A * B) * √N := by
    rw [← Real.sqrt_mul (by positivity), hx]
    rw [show A * B * N = A ^ 2 * (B * N / A) by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hA.le]
  have hBy : B * y = √(A * B) * √N := by
    rw [← Real.sqrt_mul (by positivity), hy]
    rw [show A * B * N = B ^ 2 * (A * N / B) by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hB.le]
  have h1 := Nat.le_ceil x
  have h2 := Nat.le_ceil y
  have h3 := (Nat.ceil_lt_add_one hxpos.le).le
  have h4 := (Nat.ceil_lt_add_one hypos.le).le
  have hprod : N ≤ ⌈x⌉₊ * ⌈y⌉₊ := by
    have : (N : ℝ) ≤ (⌈x⌉₊ : ℝ) * ⌈y⌉₊ := hxy ▸ mul_le_mul h1 h2 hypos.le (Nat.cast_nonneg _)
    exact_mod_cast this
  refine (starMin_le hN hA.le hB.le (Nat.one_le_ceil_iff.2 hxpos) hprod).trans ?_
  have := mul_le_mul_of_nonneg_left h3 hA.le
  have := mul_le_mul_of_nonneg_left h4 hB.le
  linarith

/-- The coefficient `C` of `√N` in (3). -/
noncomputable def leadCoeff (w : V → ℝ) (L : List (ℝ × ℝ)) (R : Finset V) : ℝ :=
  wt w R + 2 * (L.map fun p => √(p.1 * p.2)).sum

omit [Fintype V] in
theorem indepWeight_nonneg (J : SimpleGraph V) {w : V → ℝ} (R : Finset V) :
    0 ≤ indepWeight J w R := by
  simpa [wt] using wt_le_indepWeight (J := J) (w := w) (S := ∅) (empty_subset R) (by simp)

theorem starMin_sum_bounds {N : ℕ} (hN : 1 ≤ N) (L : List (ℝ × ℝ))
    (hL : ∀ p ∈ L, 0 < p.2 ∧ p.2 < p.1) :
    2 * (L.map fun p => √(p.1 * p.2)).sum * √N ≤ (L.map fun p => starMin N p.1 p.2).sum ∧
    (L.map fun p => starMin N p.1 p.2).sum ≤
      2 * (L.map fun p => √(p.1 * p.2)).sum * √N + (L.map fun p => p.1 + p.2).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have ih := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have hp := hL p List.mem_cons_self
    have h1 := le_starMin hN (hp.1.trans hp.2).le hp.1.le
    have h2 := starMin_le_sqrt hN (hp.1.trans hp.2) hp.1
    simp only [List.map_cons, List.sum_cons]
    constructor <;> linarith [ih.1, ih.2]

/-- Equation (3) for the product bound: `L_N = w(Z) + C √N + O(1)`, uniformly in `N ≥ 1`. -/
theorem productCost_asymptotic (J : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 < w i)
    {L : List (ℝ × ℝ)} {R : Finset V} (h : Reduction J w (nonisolates J) L R) :
    ∃ K, ∀ N, 1 ≤ N →
      |productCost J w N - (wt w (isolates J) + leadCoeff w L R * √N)| ≤ K := by
  refine ⟨(L.map fun p => p.1 + p.2).sum + wt w R + indepWeight J w R, fun N hN => ?_⟩
  rw [productCost_eq J hw h hN]
  have hpos := h.pair_pos hw (noIsolates_nonisolates J)
  obtain ⟨h1, h2⟩ := starMin_sum_bounds hN L hpos
  have h3 : √(N : ℝ) ≤ sideCeil N := Nat.le_ceil _
  have h4 : (sideCeil N : ℝ) ≤ √N + 1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have h5 := wt_nonneg hw R
  have h6 := indepWeight_nonneg J (w := w) R
  have h7 : (roundGain N : ℝ) ≤ 1 := by exact_mod_cast roundGain_le_one N
  have h8 : (0 : ℝ) ≤ roundGain N := Nat.cast_nonneg _
  have h9 : 0 ≤ (L.map fun p => p.1 + p.2).sum := List.sum_nonneg (by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    linarith [(hpos p hp).1, (hpos p hp).2])
  have h10 := mul_le_mul_of_nonneg_right h7 h6
  have h11 := mul_nonneg h8 h6
  have h12 := mul_le_mul_of_nonneg_right h3 h5
  have h13 := mul_le_mul_of_nonneg_right h4 h5
  unfold leadCoeff
  rw [abs_le]
  constructor <;> linarith

omit [Fintype V] in
/-- Each recorded pair lowers the coefficient by `(√A - √B)²` from the weight of the starting
set. -/
theorem Reduction.leadCoeff_eq {J : SimpleGraph V} {w : V → ℝ} (hw : ∀ i, 0 < w i)
    {W R : Finset V} {L : List (ℝ × ℝ)} (h : Reduction J w W L R) (hW : NoIsolates J W) :
    leadCoeff w L R = wt w W - (L.map fun p => (√p.1 - √p.2) ^ 2).sum := by
  classical
  induction h with
  | stop h => simp [leadCoeff]
  | @remove W S R L hS ind gt max rest ih =>
    have hSn := nonempty_of_gt hw gt
    have ih := ih (noIsolates_residual hw hW hS ind hSn max)
    have hsplit : wt w W = wt w S + wt w (nbr J W S) + wt w (W \ (S ∪ nbr J W S)) :=
      sum_split hS ind w
    have hA := wt_nonneg hw S
    have hB := wt_nonneg hw (nbr J W S)
    unfold leadCoeff at *
    simp only [List.map_cons, List.sum_cons]
    rw [Real.sqrt_mul hA, hsplit]
    have := Real.sq_sqrt hA
    have := Real.sq_sqrt hB
    linarith

/-- The leading coefficient equals the total weight of the nonisolated vertices exactly when every
independent set among them has at least its weight in neighbors. -/
theorem leadCoeff_eq_iff (J : SimpleGraph V) {w : V → ℝ} (hw : ∀ i, 0 < w i)
    {L : List (ℝ × ℝ)} {R : Finset V} (h : Reduction J w (nonisolates J) L R) :
    leadCoeff w L R = wt w (nonisolates J) ↔
      ∀ S ⊆ nonisolates J, J.IsIndepSet (S : Set V) → wt w S ≤ wt w (nbr J (nonisolates J) S) := by
  rw [h.leadCoeff_eq hw (noIsolates_nonisolates J)]
  have hW := noIsolates_nonisolates J
  generalize nonisolates J = W at *
  cases h with
  | stop h => simpa using h
  | @remove _ S R L hS ind gt max rest =>
    classical
    refine ⟨fun heq => ?_, fun hall => absurd (hall S hS ind) (not_le.2 gt)⟩
    exfalso
    have hB := wt_nonneg hw (nbr J W S)
    have h1 : 0 < √(wt w S) - √(wt w (nbr J W S)) := sub_pos.2 (Real.sqrt_lt_sqrt hB gt)
    have h2 : 0 ≤ (L.map fun p => (√p.1 - √p.2) ^ 2).sum := List.sum_nonneg (by
      intro x hx
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
      exact sq_nonneg _)
    simp only [List.map_cons, List.sum_cons] at heq
    have := pow_pos h1 2
    linarith

end RamaniPortCost
