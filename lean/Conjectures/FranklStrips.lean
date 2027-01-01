/-
Rarity of vertices deep inside long strips of repeated bipartite layers, after
`results/frankl-conditional-path-occupancy/LAYER-INTERFACES.md`.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice

namespace FranklStrips

open Finset Matrix Filter Topology

/-! ### Bridges of a primitive nonnegative matrix -/

section Perron

variable {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (T : Matrix Q Q ℝ)

omit [DecidableEq Q] [Nonempty Q] in
theorem mulVec_pos {B : Matrix Q Q ℝ} (hB : ∀ i j, 0 < B i j) {w : Q → ℝ} (hw : ∀ i, 0 ≤ w i)
    (ne : ∃ i, 0 < w i) (i : Q) : 0 < (B *ᵥ w) i := by
  obtain ⟨j, hj⟩ := ne
  exact sum_pos' (fun k _ => mul_nonneg (hB i k).le (hw k))
    ⟨j, mem_univ _, mul_pos (hB i j) hj⟩

/-- A nonnegative matrix with a positive fifth power has a positive eigenvector. -/
theorem exists_eigen (h0 : ∀ i j, 0 ≤ T i j) (h5 : ∀ i j, 0 < (T ^ 5) i j) :
    ∃ r : ℝ, 0 < r ∧ ∃ u : Q → ℝ, (∀ i, 0 < u i) ∧ T *ᵥ u = r • u := by
  set B := T ^ 5 with hB
  set Δ : Set (Q → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} with hΔ
  have compactΔ : IsCompact Δ := by
    refine (isCompact_Icc (a := (0 : Q → ℝ)) (b := 1)).of_isClosed_subset ?_ fun w hw =>
      ⟨hw.1, fun i => (single_le_sum (fun j _ => hw.1 j) (mem_univ i)).trans_eq hw.2⟩
    rw [hΔ, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  set K := (fun w => B *ᵥ w) '' Δ with hK
  have compact : IsCompact K :=
    compactΔ.image (Continuous.matrix_mulVec continuous_const continuous_id)
  have pos : ∀ w ∈ K, ∀ i, 0 < w i := by
    rintro _ ⟨w, hw, rfl⟩ i
    refine mulVec_pos h5 hw.1 ?_ i
    by_contra c
    rw [not_exists] at c
    have : ∑ j, w j = 0 := sum_eq_zero fun j _ => le_antisymm (not_lt.1 (c j)) (hw.1 j)
    rw [hw.2] at this
    exact one_ne_zero this
  have ne : K.Nonempty := by
    obtain ⟨q⟩ := ‹Nonempty Q›
    refine ⟨_, Pi.single q 1, ⟨fun i => ?_, by simp⟩, rfl⟩
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  set ratio : (Q → ℝ) → ℝ := fun w => univ.inf' univ_nonempty fun i => (T *ᵥ w) i / w i with hr
  have cont : ContinuousOn ratio K := by
    refine ContinuousOn.finset_inf'_apply _ fun i _ => ?_
    refine ContinuousOn.div ?_ (continuous_apply i).continuousOn fun w hw => (pos w hw i).ne'
    exact ((continuous_apply i).comp
      (Continuous.matrix_mulVec continuous_const continuous_id)).continuousOn
  obtain ⟨w, hw, max⟩ := compact.exists_isMaxOn ne cont
  set r := ratio w with hrw
  have low : ∀ i, r * w i ≤ (T *ᵥ w) i := by
    intro i
    rw [← le_div_iff₀ (pos w hw i)]
    exact inf'_le (fun i => (T *ᵥ w) i / w i) (mem_univ i)
  have eq : T *ᵥ w = r • w := by
    by_contra c
    have diff : ∀ i, 0 < (B *ᵥ (T *ᵥ w - r • w)) i := by
      refine mulVec_pos h5 (fun i => ?_) ?_
      · simpa using low i
      · by_contra d
        rw [not_exists] at d
        refine c (funext fun i => le_antisymm ?_ (by simpa using low i))
        simpa using not_lt.1 (d i)
    set c := ∑ i, w i with hc
    have cpos : 0 < c := sum_pos (fun i _ => pos w hw i) univ_nonempty
    have mem : B *ᵥ (c⁻¹ • w) ∈ K := by
      refine ⟨c⁻¹ • w, ⟨fun i => ?_, ?_⟩, rfl⟩
      · exact mul_nonneg (inv_nonneg.2 cpos.le) (pos w hw i).le
      · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, ← hc]
        exact inv_mul_cancel₀ cpos.ne'
    have bigger : r < ratio (B *ᵥ (c⁻¹ • w)) := by
      rw [hr, lt_inf'_iff]
      intro i _
      rw [lt_div_iff₀ (pos _ mem i)]
      have comm : T *ᵥ (B *ᵥ (c⁻¹ • w)) = c⁻¹ • (B *ᵥ (T *ᵥ w)) := by
        rw [mulVec_mulVec, hB, ← pow_succ', pow_succ, mulVec_smul, ← mulVec_mulVec]
      rw [comm, mulVec_smul]
      have := diff i
      rw [mulVec_sub, mulVec_smul] at this
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      have := mul_pos (inv_pos.2 cpos) this
      linarith [show c⁻¹ * ((B *ᵥ (T *ᵥ w)) i - r * (B *ᵥ w) i)
        = c⁻¹ * (B *ᵥ (T *ᵥ w)) i - r * (c⁻¹ * (B *ᵥ w) i) by ring]
    exact absurd (max mem) (not_le.2 bigger)
  have powers : ∀ n, (T ^ n) *ᵥ w = r ^ n • w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, eq, smul_smul, pow_succ]
  refine ⟨r, ?_, w, pos w hw, eq⟩
  have r0 : 0 ≤ r := by
    refine le_inf' _ _ fun i _ => div_nonneg ?_ (pos w hw i).le
    exact sum_nonneg fun j _ => mul_nonneg (h0 i j) (pos w hw j).le
  refine lt_of_le_of_ne r0 fun z => ?_
  obtain ⟨q⟩ := ‹Nonempty Q›
  have a := mulVec_pos h5 (fun i => (pos w hw i).le) ⟨q, pos w hw q⟩ q
  rw [← hB] at *
  rw [hB, powers 5, ← z] at a
  simp at a

/-- A stochastic matrix with a positive fifth power forgets its starting point. -/
theorem tendsto_pow (P : Matrix Q Q ℝ) (P0 : ∀ i j, 0 ≤ P i j) (P1 : ∀ i, ∑ j, P i j = 1)
    (P5 : ∀ i j, 0 < (P ^ 5) i j) (π : Q → ℝ) (π0 : ∀ i, 0 ≤ π i) (π1 : ∑ i, π i = 1)
    (stat : π ᵥ* P = π) (s t : Q) : Tendsto (fun n => (P ^ n) s t) atTop (𝓝 (π t)) := by
  have nonneg : ∀ n i j, 0 ≤ (P ^ n) i j := by
    intro n
    induction n with
    | zero =>
      intro i j
      rw [pow_zero, one_apply]
      split_ifs <;> norm_num
    | succ n ih =>
      intro i j
      rw [pow_succ, mul_apply]
      exact sum_nonneg fun k _ => mul_nonneg (ih i k) (P0 k j)
  have rows : ∀ n i, ∑ j, (P ^ n) i j = 1 := by
    intro n
    induction n with
    | zero => simp [one_apply]
    | succ n ih =>
      intro i
      simp only [pow_succ, mul_apply]
      rw [sum_comm]
      simp only [← mul_sum, P1, mul_one, ih]
  have stats : ∀ n, π ᵥ* (P ^ n) = π := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← vecMul_vecMul, ih, stat]
  obtain ⟨ε, εpos, εle⟩ : ∃ ε, 0 < ε ∧ ∀ i j, ε ≤ (P ^ 5) i j := by
    obtain ⟨⟨i, j⟩, _, h⟩ :=
      exists_min_image univ (fun p : Q × Q => (P ^ 5) p.1 p.2) univ_nonempty
    exact ⟨_, P5 i j, fun a b => h (a, b) (mem_univ _)⟩
  set c := 1 - Fintype.card Q * ε with hc
  have c0 : 0 ≤ c := by
    have : ∑ _j : Q, ε ≤ 1 := (sum_le_sum fun j _ => εle s j).trans_eq (rows 5 s)
    rw [sum_const, card_univ, nsmul_eq_mul] at this
    rw [hc]
    linarith
  have c1 : c < 1 := by
    have : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.2 Fintype.card_pos
    have := mul_pos this εpos
    rw [hc]
    linarith
  -- the spread of a column shrinks by the factor `c` every five steps
  have spread : ∀ k r, ∃ lo hi : ℝ, hi - lo ≤ c ^ k ∧
      ∀ i, lo ≤ (P ^ (5 * k + r)) i t ∧ (P ^ (5 * k + r)) i t ≤ hi := by
    intro k
    induction k with
    | zero =>
      intro r
      refine ⟨0, 1, by simp, fun i => ⟨nonneg _ _ _, ?_⟩⟩
      exact (single_le_sum (fun j _ => nonneg _ i j) (mem_univ t)).trans_eq (rows _ i)
    | succ k ih =>
      intro r
      obtain ⟨lo, hi, width, bounds⟩ := ih r
      set f := fun j => (P ^ (5 * k + r)) j t with hf
      refine ⟨c * lo + ε * ∑ j, f j, c * hi + ε * ∑ j, f j, ?_, fun i => ?_⟩
      · rw [pow_succ']
        have := mul_le_mul_of_nonneg_left width c0
        linarith [show c * (hi - lo) = c * hi - c * lo by ring]
      have e : (P ^ (5 * (k + 1) + r)) i t = (∑ j, ((P ^ 5) i j - ε) * f j) + ε * ∑ j, f j := by
        rw [show 5 * (k + 1) + r = 5 + (5 * k + r) by ring, pow_add, mul_apply, mul_sum,
          ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by rw [hf]; ring
      have total : ∑ j, ((P ^ 5) i j - ε) = c := by
        rw [sum_sub_distrib, rows, sum_const, card_univ, nsmul_eq_mul]
      have weight : ∀ j, 0 ≤ (P ^ 5) i j - ε := fun j => sub_nonneg.2 (εle i j)
      rw [e]
      constructor
      · refine add_le_add ?_ le_rfl
        rw [← total, sum_mul]
        exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (bounds j).1 (weight j)
      · refine add_le_add ?_ le_rfl
        rw [← total, sum_mul]
        exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (bounds j).2 (weight j)
  have close : ∀ n, |(P ^ n) s t - π t| ≤ c ^ (n / 5) := by
    intro n
    obtain ⟨lo, hi, width, bounds⟩ := spread (n / 5) (n % 5)
    rw [Nat.div_add_mod n 5] at bounds
    have mean : π t = ∑ i, π i * (P ^ n) i t := by
      conv_lhs => rw [← stats n]
      rfl
    have a : lo ≤ π t := by
      rw [mean]
      calc lo = ∑ i, π i * lo := by rw [← sum_mul, π1, one_mul]
        _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bounds i).1 (π0 i)
    have b : π t ≤ hi := by
      rw [mean]
      calc _ ≤ ∑ i, π i * hi := sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (bounds i).2 (π0 i)
        _ = hi := by rw [← sum_mul, π1, one_mul]
    rw [abs_le]
    have := bounds s
    constructor <;> linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) close ?_
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one c0 c1).comp
    (Nat.tendsto_div_const_atTop (by norm_num))

/-- The matrix with a filter `e` inserted after `a` of `a + b` steps. -/
def bridge (e : Q → ℝ) (a b : ℕ) (s t : Q) : ℝ := ∑ j, (T ^ a) s j * e j * (T ^ b) j t

/-- **Deep positions see the stationary law.** Bridges of a nonnegative matrix with a positive
fifth power converge uniformly to a positive law, which has the same value before and after
one step. -/
theorem exists_law (h0 : ∀ i j, 0 ≤ T i j) (h5 : ∀ i j, 0 < (T ^ 5) i j) :
    ∃ π : Q → ℝ, (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧
      (∀ f g : Q → ℝ, (∀ i j, T i j ≠ 0 → f i = g j) → ∑ i, π i * f i = ∑ i, π i * g i) ∧
      ∀ e : Q → ℝ, ∀ δ > 0, ∃ m, ∀ a ≥ m, ∀ b ≥ m, ∀ s t,
        bridge T e a b s t ≤ (∑ j, π j * e j + δ) * (T ^ (a + b)) s t := by
  obtain ⟨r, rpos, u, upos, eu⟩ := exists_eigen T h0 h5
  obtain ⟨r', -, v, vpos, ev⟩ := exists_eigen Tᵀ (fun i j => h0 j i)
    (fun i j => by rw [← transpose_pow]; exact h5 j i)
  have vT : v ᵥ* T = r' • v := by rw [← ev, mulVec_transpose]
  set Z := ∑ i, v i * u i with hZ
  have Zpos : 0 < Z := sum_pos (fun i _ => mul_pos (vpos i) (upos i)) univ_nonempty
  have rr : r = r' := by
    have a : v ⬝ᵥ (T *ᵥ u) = r * Z := by
      rw [eu, dotProduct_smul, smul_eq_mul, hZ]
      rfl
    have b : v ⬝ᵥ (T *ᵥ u) = r' * Z := by
      rw [dotProduct_mulVec, vT, smul_dotProduct, smul_eq_mul, hZ]
      rfl
    exact mul_right_cancel₀ Zpos.ne' (a.symm.trans b)
  set π : Q → ℝ := fun i => v i * u i / Z with hπ
  set P : Matrix Q Q ℝ := Matrix.of fun i j => T i j * u j / (r * u i) with hP
  have πpos : ∀ i, 0 < π i := fun i => div_pos (mul_pos (vpos i) (upos i)) Zpos
  have π1 : ∑ i, π i = 1 := by rw [hπ, ← sum_div, ← hZ, div_self Zpos.ne']
  have powP : ∀ n i j, (P ^ n) i j = (T ^ n) i j * u j / (r ^ n * u i) := by
    intro n
    induction n with
    | zero =>
      intro i j
      rw [pow_zero, pow_zero, pow_zero, one_mul]
      by_cases h : i = j
      · subst h
        rw [one_apply_eq, one_mul, div_self (upos i).ne']
      · rw [one_apply_ne h, zero_mul, zero_div]
    | succ n ih =>
      intro i j
      rw [pow_succ, mul_apply, pow_succ T, mul_apply, sum_mul, sum_div]
      refine sum_congr rfl fun k _ => ?_
      rw [ih, hP, of_apply, pow_succ]
      have := (upos i).ne'
      have := (upos k).ne'
      have := rpos.ne'
      field_simp
  have P0 : ∀ i j, 0 ≤ P i j := fun i j =>
    div_nonneg (mul_nonneg (h0 i j) (upos j).le) (mul_pos rpos (upos i)).le
  have P1 : ∀ i, ∑ j, P i j = 1 := by
    intro i
    have : ∑ j, T i j * u j = r * u i := congrFun eu i
    simp only [hP, of_apply]
    rw [← sum_div, this, div_self (mul_pos rpos (upos i)).ne']
  have P5 : ∀ i j, 0 < (P ^ 5) i j := fun i j => by
    rw [powP]
    exact div_pos (mul_pos (h5 i j) (upos j)) (mul_pos (pow_pos rpos _) (upos i))
  have stat : π ᵥ* P = π := by
    funext j
    have : ∑ i, v i * T i j = r * v j := by
      have := congrFun vT j
      rwa [← rr] at this
    simp only [vecMul, dotProduct, hπ, hP, of_apply]
    calc ∑ i, v i * u i / Z * (T i j * u j / (r * u i))
        = (∑ i, v i * T i j) * (u j / (r * Z)) := by
          rw [sum_mul]
          refine sum_congr rfl fun i _ => ?_
          have := (upos i).ne'
          have := rpos.ne'
          have := Zpos.ne'
          field_simp
      _ = v j * u j / Z := by
          rw [this]
          have := rpos.ne'
          have := Zpos.ne'
          field_simp
  refine ⟨π, πpos, π1, fun f g copy => ?_, fun e δ δpos => ?_⟩
  · have step : ∀ i, ∑ j, P i j * g j = f i := by
      intro i
      have : ∀ j, P i j * g j = P i j * f i := by
        intro j
        by_cases h : T i j = 0
        · simp [hP, h]
        · rw [copy i j h]
      simp only [this, ← sum_mul, P1, one_mul]
    calc ∑ i, π i * f i = π ⬝ᵥ (P *ᵥ g) :=
          sum_congr rfl fun i _ => by rw [← step i]; rfl
      _ = ∑ i, π i * g i := by
          rw [dotProduct_mulVec, stat]
          rfl
  · have lim := tendsto_pow P P0 P1 P5 π (fun i => (πpos i).le) π1 stat
    set m := ∑ j, π j * e j with hm
    have each : ∀ s t, ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop,
        bridge P e p.1 p.2 s t < (m + δ) * (P ^ (p.1 + p.2)) s t := by
      intro s t
      have num : Tendsto (fun p : ℕ × ℕ => bridge P e p.1 p.2 s t) (atTop ×ˢ atTop)
          (𝓝 (m * π t)) := by
        rw [hm, sum_mul]
        exact tendsto_finsetSum _ fun j _ =>
          (((lim s j).comp tendsto_fst).mul_const _).mul ((lim j t).comp tendsto_snd)
      have den : Tendsto (fun p : ℕ × ℕ => (m + δ) * (P ^ (p.1 + p.2)) s t) (atTop ×ˢ atTop)
          (𝓝 ((m + δ) * π t)) := by
        refine ((lim s t).comp ?_).const_mul _
        exact tendsto_atTop_mono (fun p : ℕ × ℕ => Nat.le_add_right p.1 p.2) tendsto_fst
      have gap : m * π t < (m + δ) * π t := mul_lt_mul_of_pos_right (by linarith) (πpos t)
      obtain ⟨c, c1, c2⟩ := exists_between gap
      filter_upwards [num.eventually_lt_const c1, den.eventually_const_lt c2] with p a b
      exact a.trans b
    have all : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, ∀ s t,
        bridge P e p.1 p.2 s t < (m + δ) * (P ^ (p.1 + p.2)) s t :=
      eventually_all.2 fun s => eventually_all.2 fun t => each s t
    rw [prod_atTop_atTop_eq, eventually_atTop] at all
    obtain ⟨⟨m1, m2⟩, h⟩ := all
    refine ⟨max m1 m2, fun a ha b hb s t => ?_⟩
    have lt := h (a, b) ⟨(le_max_left _ _).trans ha, (le_max_right _ _).trans hb⟩ s t
    -- undo the similarity
    set k := u t / (r ^ (a + b) * u s) with hk
    have kpos : 0 < k := div_pos (upos t) (mul_pos (pow_pos rpos _) (upos s))
    have e1 : bridge P e a b s t = bridge T e a b s t * k := by
      rw [bridge, bridge, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [powP, powP, hk, pow_add]
      have := (upos j).ne'
      have := (upos s).ne'
      have := rpos.ne'
      field_simp
    have e2 : (P ^ (a + b)) s t = (T ^ (a + b)) s t * k := by
      rw [powP, hk, mul_div_assoc]
    rw [e1, e2, ← mul_assoc] at lt
    exact (lt_of_mul_lt_mul_right lt kpos.le).le

/-! ### Powers as sums over walks -/

omit [Nonempty Q] in
/-- The weight of a sequence of states from `s` to `t`. -/
def weight (L : ℕ) (s t : Q) (p : Fin (L + 1) → Q) : ℝ :=
  if p 0 = s ∧ p (Fin.last L) = t then ∏ i : Fin L, T (p i.castSucc) (p i.succ) else 0

omit [Nonempty Q] in
theorem sum_weight_succ (L : ℕ) (s t : Q) (g : (Fin (L + 2) → Q) → ℝ) :
    ∑ p, weight T (L + 1) s t p * g p
      = ∑ q : Fin (L + 1) → Q, T s (q 0) * (weight T L (q 0) t q * g (Fin.cons s q)) := by
  rw [← (Fin.consEquiv fun _ : Fin (L + 2) => Q).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_eq_single s]
  · have e : Fin.consEquiv (fun _ : Fin (L + 2) => Q) (s, q) = Fin.cons s q := rfl
    rw [e, ← mul_assoc]
    congr 1
    simp only [weight, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, true_and]
    split_ifs
    · rw [Fin.prod_univ_succ]
      rfl
    · rw [mul_zero]
  · intro x _ hx
    have e : Fin.consEquiv (fun _ : Fin (L + 2) => Q) (x, q) = Fin.cons x q := rfl
    rw [e, weight, ite_eq_right, zero_mul]
    rw [Fin.cons_zero]
    exact fun h => hx h.1
  · simp

omit [Nonempty Q] in
theorem pow_eq_sum (L : ℕ) (s t : Q) : (T ^ L) s t = ∑ p, weight T L s t p := by
  induction L generalizing s with
  | zero =>
    rw [pow_zero, one_apply, ← (Equiv.funUnique (Fin 1) Q).symm.sum_comp]
    simp only [weight, Equiv.funUnique_symm_apply, uniqueElim_const, Finset.univ_eq_empty,
      prod_empty, ite_and, sum_ite_eq', mem_univ, ite_true]
  | succ L ih =>
    have h := sum_weight_succ T L s t fun _ => 1
    simp only [mul_one] at h
    rw [h, pow_succ', mul_apply]
    simp only [ih, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_eq_single (q 0)]
    intro j _ hj
    · rw [weight, ite_eq_right, mul_zero]
      exact fun h => hj h.1.symm
    · simp

omit [Nonempty Q] in
theorem bridge_eq_sum (e : Q → ℝ) (a b : ℕ) (s t : Q) :
    bridge T e a b s t
      = ∑ p, weight T (a + b) s t p * e (p ⟨a, by omega⟩) := by
  induction a generalizing s with
  | zero =>
    have z : ∀ p : Fin (0 + b + 1) → Q, weight T (0 + b) s t p * e (p ⟨0, by omega⟩)
        = weight T (0 + b) s t p * e s := by
      intro p
      by_cases h : p 0 = s
      · rw [show (⟨0, by omega⟩ : Fin (0 + b + 1)) = 0 from rfl, h]
      · rw [weight, ite_eq_right fun c => h c.1, zero_mul, zero_mul]
    rw [sum_congr rfl fun p _ => z p, ← sum_mul, ← pow_eq_sum, zero_add, bridge,
      sum_eq_single s]
    · rw [pow_zero, one_apply_eq, one_mul, mul_comm]
    · intro j _ hj
      rw [pow_zero, one_apply_ne hj.symm, zero_mul, zero_mul]
    · simp
  | succ a ih =>
    have peel : bridge T e (a + 1) b s t = ∑ k, T s k * bridge T e a b k t := by
      simp only [bridge, pow_succ', mul_apply, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
    have shift : ∀ L (h : L = a + b + 1), ∑ p : Fin (L + 1) → Q,
        weight T L s t p * e (p ⟨a + 1, by omega⟩)
          = ∑ q : Fin (a + b + 1) → Q,
            T s (q 0) * (weight T (a + b) (q 0) t q * e (q ⟨a, by omega⟩)) := by
      intro L h
      subst h
      rw [sum_weight_succ]
      rfl
    rw [peel, shift _ (by omega)]
    simp only [ih, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_eq_single (q 0)]
    · intro k _ hk
      rw [weight, ite_eq_right fun c => hk c.1.symm, zero_mul, mul_zero]
    · simp

end Perron

/-! ### Layers -/

section Layers

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (J : V → V → Prop)

/-- The data of a layered strip: a two-coloured cross-section `H` and a relation `J` between
consecutive columns which contains the diagonal and preserves colours. -/
structure Interface : Prop where
  diag : ∀ x, J x x
  color : ∃ c : V → Bool, (∀ x y, H.Adj x y → c x ≠ c y) ∧ ∀ x y, J x y → c x = c y

/-- A column is independent in the cross-section. -/
def Indep (A : Finset V) : Prop := ∀ x ∈ A, ∀ y ∈ A, ¬H.Adj x y

/-- No interface edge joins two selected vertices in consecutive columns. -/
def Compat (A B : Finset V) : Prop := ∀ x ∈ A, ∀ y ∈ B, ¬J x y

/-- The middle column `B` is dominated. -/
def Dom (A B C : Finset V) : Prop :=
  ∀ y, y ∈ B ∨ (∃ x ∈ B, H.Adj x y) ∨ (∃ x ∈ A, J x y) ∨ ∃ x ∈ C, J y x

/-- Two consecutive columns which can be continued by one step on both sides. -/
structure IsState (p : Finset V × Finset V) : Prop where
  left : Indep H p.1
  right : Indep H p.2
  compat : Compat J p.1 p.2
  pred : ∃ Z, Indep H Z ∧ Compat J Z p.1 ∧ Dom H J Z p.1 p.2
  succ : ∃ Z, Indep H Z ∧ Compat J p.2 Z ∧ Dom H J p.1 p.2 Z

abbrev State := {p : Finset V × Finset V // IsState H J p}

noncomputable instance : DecidablePred (IsState H J) := Classical.decPred _

def Step (p q : State H J) : Prop := p.1.2 = q.1.1 ∧ Dom H J p.1.1 p.1.2 q.1.2

open Classical in
/-- The weighted transfer matrix. -/
noncomputable def transfer (z : ℝ) : Matrix (State H J) (State H J) ℝ :=
  Matrix.of fun p q => if Step H J p q then z ^ q.1.2.card else 0

/-- Every independent set of the allowed part of the cross-section extends to a maximal one. -/
theorem exists_maximal (F : V → Prop) (A : Finset V) (hA : Indep H A) (out : ∀ x ∈ A, ¬F x) :
    ∃ C, A ⊆ C ∧ Indep H C ∧ (∀ x ∈ C, ¬F x) ∧ ∀ y, ¬F y → y ∈ C ∨ ∃ x ∈ C, H.Adj x y := by
  classical
  set fam := univ.filter fun C : Finset V => A ⊆ C ∧ Indep H C ∧ ∀ x ∈ C, ¬F x with hfam
  have ne : fam.Nonempty := ⟨A, mem_filter.2 ⟨mem_univ _, Subset.rfl, hA, out⟩⟩
  obtain ⟨C, hC, max⟩ := exists_max_image fam card ne
  obtain ⟨-, AC, ind, free⟩ := mem_filter.1 hC
  refine ⟨C, AC, ind, free, fun y hy => ?_⟩
  by_contra c
  rw [not_or, not_exists] at c
  have bigger : insert y C ∈ fam := by
    refine mem_filter.2 ⟨mem_univ _, AC.trans (subset_insert _ _), fun a ha b hb ab => ?_,
      fun x hx => ?_⟩
    · rcases mem_insert.1 ha with e | ha' <;> rcases mem_insert.1 hb with e' | hb'
      · rw [e, e'] at ab
        exact H.irrefl ab
      · rw [e] at ab
        exact c.2 b ⟨hb', ab.symm⟩
      · rw [e'] at ab
        exact c.2 a ⟨ha', ab⟩
      · exact ind a ha' b hb' ab
    · rcases mem_insert.1 hx with rfl | hx
      exacts [hy, free x hx]
  have := max _ bigger
  rw [card_insert_of_notMem c.1] at this
  omega

variable {H J}

/-- Any two states are joined in exactly five steps. -/
theorem five_steps (p q : State H J) :
    ∃ a b c d : State H J, Step H J p a ∧ Step H J a b ∧ Step H J b c ∧ Step H J c d ∧
      Step H J d q := by
  classical
  obtain ⟨⟨A, B⟩, hp⟩ := p
  obtain ⟨⟨Y, Z⟩, hq⟩ := q
  obtain ⟨C0, i0, c0, d0⟩ := hp.succ
  obtain ⟨X0, j0, e0, f0⟩ := hq.pred
  obtain ⟨C, C0C, iC, freeC, maxC⟩ := exists_maximal H (fun y => ∃ x ∈ B, J x y) C0 i0
    fun y hy ⟨x, hx, j⟩ => c0 x hx y hy j
  obtain ⟨X, X0X, iX, freeX, maxX⟩ := exists_maximal H (fun y => ∃ x ∈ Y, J y x) X0 j0
    fun y hy ⟨x, hx, j⟩ => e0 y hy x hx j
  obtain ⟨W, -, iW, freeW, maxW⟩ := exists_maximal H
    (fun y => (∃ x ∈ C, J x y) ∨ ∃ x ∈ X, J y x) ∅ (by simp [Indep]) (by simp)
  have BC : Compat J B C := fun x hx y hy j => freeC y hy ⟨x, hx, j⟩
  have CW : Compat J C W := fun x hx y hy j => freeW y hy (.inl ⟨x, hx, j⟩)
  have WX : Compat J W X := fun x hx y hy j => freeW x hx (.inr ⟨y, hy, j⟩)
  have XY : Compat J X Y := fun x hx y hy j => freeX x hx ⟨y, hy, j⟩
  have dB : Dom H J A B C := by
    intro y
    rcases d0 y with h | h | h | ⟨x, hx, j⟩
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr ⟨x, C0C hx, j⟩))]
  have dY : Dom H J X Y Z := by
    intro y
    rcases f0 y with h | h | ⟨x, hx, j⟩ | h
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl ⟨x, X0X hx, j⟩)), .inr (.inr (.inr h))]
  have dC : Dom H J B C W := by
    intro y
    by_cases h : ∃ x ∈ B, J x y
    · exact .inr (.inr (.inl h))
    rcases maxC y h with h | h
    exacts [.inl h, .inr (.inl h)]
  have dX : Dom H J W X Y := by
    intro y
    by_cases h : ∃ x ∈ Y, J y x
    · exact .inr (.inr (.inr h))
    rcases maxX y h with h | h
    exacts [.inl h, .inr (.inl h)]
  have dW : Dom H J C W X := by
    intro y
    by_cases h : (∃ x ∈ C, J x y) ∨ ∃ x ∈ X, J y x
    · exact .inr (.inr h)
    rcases maxW y h with h | h
    exacts [.inl h, .inr (.inl h)]
  have sBC : IsState H J (B, C) :=
    ⟨hp.right, iC, BC, ⟨A, hp.left, hp.compat, dB⟩, ⟨W, iW, CW, dC⟩⟩
  have sCW : IsState H J (C, W) := ⟨iC, iW, CW, ⟨B, hp.right, BC, dC⟩, ⟨X, iX, WX, dW⟩⟩
  have sWX : IsState H J (W, X) := ⟨iW, iX, WX, ⟨C, iC, CW, dW⟩, ⟨Y, hq.left, XY, dX⟩⟩
  have sXY : IsState H J (X, Y) :=
    ⟨iX, hq.left, XY, ⟨W, iW, WX, dX⟩, ⟨Z, hq.right, hq.compat, dY⟩⟩
  exact ⟨⟨_, sBC⟩, ⟨_, sCW⟩, ⟨_, sWX⟩, ⟨_, sXY⟩, ⟨rfl, dB⟩, ⟨rfl, dC⟩, ⟨rfl, dW⟩,
    ⟨rfl, dX⟩, ⟨rfl, dY⟩⟩

omit [Fintype V] [DecidableEq V] in
theorem transfer_nonneg {z : ℝ} (hz : 0 < z) (p q : State H J) : 0 ≤ transfer H J z p q := by
  rw [transfer, of_apply]
  split_ifs
  exacts [pow_nonneg hz.le _, le_rfl]

omit [Fintype V] [DecidableEq V] in
theorem transfer_pos {z : ℝ} (hz : 0 < z) {p q : State H J} (h : Step H J p q) :
    0 < transfer H J z p q := by
  rw [transfer, of_apply, ite_eq_left h]
  exact pow_pos hz _

theorem transfer_five {z : ℝ} (hz : 0 < z) (p q : State H J) :
    0 < (transfer H J z ^ 5) p q := by
  classical
  have nn : ∀ n (p q : State H J), 0 ≤ (transfer H J z ^ n) p q := by
    intro n
    induction n with
    | zero =>
      intro p q
      rw [pow_zero, one_apply]
      split_ifs <;> norm_num
    | succ n ih =>
      intro p q
      rw [pow_succ, mul_apply]
      exact sum_nonneg fun k _ => mul_nonneg (ih p k) (transfer_nonneg hz k q)
  have chain : ∀ n (p m q : State H J), 0 < (transfer H J z ^ n) p m →
      0 < transfer H J z m q → 0 < (transfer H J z ^ (n + 1)) p q := by
    intro n p m q a b
    rw [pow_succ, mul_apply]
    exact sum_pos' (fun k _ => mul_nonneg (nn n p k) (transfer_nonneg hz k q))
      ⟨m, mem_univ _, mul_pos a b⟩
  obtain ⟨a, b, c, d, s1, s2, s3, s4, s5⟩ := five_steps p q
  have one : 0 < (transfer H J z ^ 1) p a := by
    rw [pow_one]
    exact transfer_pos hz s1
  exact chain 4 p d q (chain 3 p c d (chain 2 p b c (chain 1 p a b one (transfer_pos hz s2))
    (transfer_pos hz s3)) (transfer_pos hz s4)) (transfer_pos hz s5)

open Classical in
/-- **Rarity in the transfer system.** Some label is selected less than half of the time at
every deep position, uniformly over the boundary states. -/
theorem exists_rare [Nonempty V] (I : Interface H J) {z : ℝ} (hz : 0 < z) :
    ∃ x : V, ∃ η > 0, ∃ m : ℕ, ∀ a ≥ m, ∀ b ≥ m, ∀ s t : State H J,
      bridge (transfer H J z) (fun q => if x ∈ q.1.1 then 1 else 0) a b s t
        ≤ (1 / 2 - η) * (transfer H J z ^ (a + b)) s t := by
  obtain ⟨c, proper, same⟩ := I.color
  -- a state with an empty first column
  have empty_state : ∀ B R : Finset V, Indep H B → Indep H R → Compat J R B →
      Compat J B R → (∀ y, y ∈ B ∨ y ∈ R) → IsState H J (∅, B) := by
    intro B R iB iR RB BR cover
    refine ⟨by simp [Indep], iB, by simp [Compat], ⟨R, iR, by simp [Compat], fun y => ?_⟩,
      ⟨R, iR, BR, fun y => ?_⟩⟩
    · rcases cover y with h | h
      · exact .inr (.inr (.inr ⟨y, h, I.diag y⟩))
      · exact .inr (.inr (.inl ⟨y, h, I.diag y⟩))
    · rcases cover y with h | h
      · exact .inl h
      · exact .inr (.inr (.inr ⟨y, h, I.diag y⟩))
  set side : Bool → Finset V := fun β => univ.filter fun v => c v = β with hside
  have mem_side : ∀ β v, v ∈ side β ↔ c v = β := by simp [hside]
  have iside : ∀ β, Indep H (side β) := fun β x hx y hy a =>
    proper x y a (((mem_side β x).1 hx).trans ((mem_side β y).1 hy).symm)
  have cross : Compat J (side true) (side false) ∧ Compat J (side false) (side true) := by
    constructor <;> intro x hx y hy j <;>
      have := same x y j <;> rw [(mem_side _ _).1 hx, (mem_side _ _).1 hy] at this <;>
      exact Bool.noConfusion this
  have s0 : IsState H J (∅, side true) :=
    empty_state _ (side false) (iside _) (iside _) cross.2 cross.1 fun y => by
      simp only [mem_side]
      cases c y <;> simp
  have : Nonempty (State H J) := ⟨⟨_, s0⟩⟩
  obtain ⟨π, πpos, π1, copy, deep⟩ :=
    exists_law (transfer H J z) (transfer_nonneg hz) (transfer_five hz)
  set mass : (State H J → Prop) → ℝ := fun P => ∑ q, π q * (if P q then 1 else 0) with hmass
  have finish : ∀ (x : V) (s : State H J), ∀ δ > 0,
      mass (fun q => x ∈ q.1.1) ≤ 1 / 2 - 2 * δ →
      ∃ x : V, ∃ η > 0, ∃ m : ℕ, ∀ a ≥ m, ∀ b ≥ m, ∀ s t : State H J,
        bridge (transfer H J z) (fun q => if x ∈ q.1.1 then 1 else 0) a b s t
          ≤ (1 / 2 - η) * (transfer H J z ^ (a + b)) s t := by
    intro x _ δ δpos h
    obtain ⟨m, hm⟩ := deep (fun q => if x ∈ q.1.1 then 1 else 0) δ δpos
    refine ⟨x, δ, δpos, m, fun a ha b hb s t => (hm a ha b hb s t).trans ?_⟩
    refine mul_le_mul_of_nonneg_right ?_ ?_
    · have same : (∑ q, π q * if x ∈ q.1.1 then (1 : ℝ) else 0)
          = mass fun q => x ∈ q.1.1 := by
        rw [hmass]
        refine sum_congr rfl fun q _ => congrArg _ ?_
        split_ifs <;> rfl
      rw [same]
      linarith
    · rw [pow_eq_sum]
      refine sum_nonneg fun p _ => ?_
      rw [weight]
      split_ifs
      exacts [prod_nonneg fun _ _ => transfer_nonneg hz _ _, le_rfl]
  have add : ∀ (P R S : State H J → Prop) (q0 : State H J), S q0 →
      (∀ q, ¬(P q ∧ R q) ∧ (S q → ¬P q ∧ ¬R q)) →
      mass P + mass R + π q0 ≤ 1 := by
    intro P R S q0 h0 dis
    have single : π q0 = ∑ q, π q * (if q = q0 then 1 else 0) := by
      simp [mul_ite]
    rw [← π1, single]
    simp only [hmass, ← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    rw [← mul_add, ← mul_add]
    refine mul_le_of_le_one_right (πpos q).le ?_
    have h := dis q
    by_cases e : q = q0
    · have := h.2 (e ▸ h0)
      simp [← e, this.1, this.2]
    · by_cases p : P q
      · have r : ¬R q := fun r => h.1 ⟨p, r⟩
        simp [p, r, e]
      · by_cases r : R q <;> simp [p, r, e]
  by_cases edge : ∃ x y, H.Adj x y
  · obtain ⟨x, y, xy⟩ := edge
    have total := add (fun q => x ∈ q.1.1) (fun q => y ∈ q.1.1) (fun q => q.1.1 = ∅)
      ⟨_, s0⟩ rfl fun q => ⟨fun h => q.2.left x h.1 y h.2 xy, fun e => by
        simp [e]⟩
    have δpos := πpos ⟨_, s0⟩
    rcases le_total (mass fun q => x ∈ q.1.1) (mass fun q => y ∈ q.1.1) with h | h
    · exact finish x ⟨_, s0⟩ (π ⟨_, s0⟩ / 4) (by positivity) (by linarith)
    · exact finish y ⟨_, s0⟩ (π ⟨_, s0⟩ / 4) (by positivity) (by linarith)
  · obtain ⟨x⟩ := ‹Nonempty V›
    have all : ∀ A : Finset V, Indep H A := fun A a _ b _ h => edge ⟨a, b, h⟩
    have e0 : IsState H J (∅, ∅) := by
      have full : Dom H J univ ∅ univ := fun y =>
        .inr (.inr (.inl ⟨y, mem_univ _, I.diag y⟩))
      exact ⟨all _, all _, by simp [Compat], ⟨univ, all _, by simp [Compat], fun y =>
        .inr (.inr (.inl ⟨y, mem_univ _, I.diag y⟩))⟩, ⟨univ, all _, by simp [Compat], fun y =>
        .inr (.inr (.inr ⟨y, mem_univ _, I.diag y⟩))⟩⟩
    have total := add (fun q => x ∈ q.1.1) (fun q => x ∈ q.1.2) (fun q => q.1 = (∅, ∅))
      ⟨_, e0⟩ rfl fun q => ⟨fun h => q.2.compat x h.1 x h.2 (I.diag x), fun e => by
        simp [e]⟩
    have stationary : mass (fun q => x ∈ q.1.2) = mass (fun q => x ∈ q.1.1) := by
      refine copy _ _ fun p q h => ?_
      have s : Step H J p q := by
        by_contra c
        exact h (by rw [transfer, of_apply, ite_eq_right c])
      simp only [s.1]
      split_ifs <;> rfl
    have δpos := πpos ⟨_, e0⟩
    exact finish x ⟨_, e0⟩ (π ⟨_, e0⟩ / 4) (by positivity) (by linarith)

end Layers

/-! ### Hosts containing a strip -/

section Host

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  (H : SimpleGraph V) (J : V → V → Prop) (G : SimpleGraph W)

/-- An induced strip of `n` columns whose inner columns have no neighbours outside it. -/
structure Strip (n : ℕ) where
  v : ℕ → V → W
  inj : ∀ i j x y, i < n → j < n → v i x = v j y → i = j ∧ x = y
  adj : ∀ i j x y, i < n → j < n → (G.Adj (v i x) (v j y) ↔
    (i = j ∧ H.Adj x y) ∨ (j = i + 1 ∧ J x y) ∨ (i = j + 1 ∧ J y x))
  inner : ∀ i x w, 0 < i → i + 1 < n → G.Adj (v i x) w → ∃ j < n, ∃ y, v j y = w

variable {H J G} {n : ℕ} (P : Strip H J G n)

def support : Finset W := (range n ×ˢ univ).image fun p => P.v p.1 p.2

def column (S : Finset W) (i : ℕ) : Finset V := univ.filter fun x => P.v i x ∈ S

def MaxIndep (G : SimpleGraph W) (S : Finset W) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, ¬G.Adj a b) ∧ ∀ a, a ∉ S → ∃ b ∈ S, G.Adj a b

/-- Everything which is conditioned on: the outside and three columns at each end. -/
def boundary (S : Finset W) :
    Finset W × Finset V × Finset V × Finset V × Finset V × Finset V × Finset V :=
  (S \ support P, column P S 0, column P S 1, column P S 2, column P S (n - 3),
    column P S (n - 2), column P S (n - 1))

open Classical in
/-- The maximal independent sets with given boundary data. -/
noncomputable def fiber
    (D : Finset W × Finset V × Finset V × Finset V × Finset V × Finset V × Finset V) :
    Finset (Finset W) :=
  univ.filter fun S => MaxIndep G S ∧ boundary P S = D

/-- The weight `z` to the number of selected strip vertices. -/
def load (z : ℝ) (S : Finset W) : ℝ := z ^ (S ∩ support P).card

omit [DecidableEq V] [Fintype W] in
theorem mem_support {w : W} : w ∈ support P ↔ ∃ i < n, ∃ x, P.v i x = w := by
  simp [support]

omit [DecidableEq V] [Fintype W] in
theorem mem_column {S : Finset W} {i : ℕ} {x : V} : x ∈ column P S i ↔ P.v i x ∈ S := by
  simp [column]

omit [DecidableEq V] [Fintype W] in
theorem card_inter_support (S : Finset W) :
    (S ∩ support P).card = ∑ i ∈ range n, (column P S i).card := by
  have e : S ∩ support P
      = (range n).biUnion fun i => (column P S i).image (P.v i) := by
    ext w
    simp only [mem_inter, mem_support, mem_biUnion, mem_range, mem_image, mem_column]
    constructor
    · rintro ⟨h, i, hi, x, rfl⟩
      exact ⟨i, hi, x, h, rfl⟩
    · rintro ⟨i, hi, x, h, rfl⟩
      exact ⟨h, i, hi, x, rfl⟩
  rw [e, card_biUnion]
  · refine sum_congr rfl fun i hi => card_image_of_injOn fun x _ y _ h => ?_
    rw [mem_range] at hi
    exact (P.inj i i x y hi hi h).2
  · intro i hi j hj ne
    rw [Function.onFun, disjoint_left]
    intro w a b
    obtain ⟨x, _, rfl⟩ := mem_image.1 a
    obtain ⟨y, _, h⟩ := mem_image.1 b
    rw [coe_range, Set.mem_Iio] at hi hj
    exact ne (P.inj j i y x hj hi h).1.symm

omit [DecidableEq V] [Fintype W] in
/-- The columns of a maximal independent set are independent, compatible and, inside the
strip, dominated. -/
theorem columns_of_max {S : Finset W} (h : MaxIndep G S) :
    (∀ i < n, Indep H (column P S i)) ∧
    (∀ i, i + 1 < n → Compat J (column P S i) (column P S (i + 1))) ∧
    ∀ i, i + 2 < n → Dom H J (column P S i) (column P S (i + 1)) (column P S (i + 2)) := by
  refine ⟨fun i hi x hx y hy a => ?_, fun i hi x hx y hy j => ?_, fun i hi y => ?_⟩
  · rw [mem_column] at hx hy
    exact h.1 _ hx _ hy ((P.adj i i x y hi hi).2 (.inl ⟨rfl, a⟩))
  · rw [mem_column] at hx hy
    exact h.1 _ hx _ hy ((P.adj i (i + 1) x y (by omega) hi).2 (.inr (.inl ⟨rfl, j⟩)))
  · simp only [mem_column]
    by_cases hy : P.v (i + 1) y ∈ S
    · exact .inl hy
    obtain ⟨w, wS, a⟩ := h.2 _ hy
    obtain ⟨j, hj, x, rfl⟩ := P.inner (i + 1) y w (by omega) (by omega) a
    rcases (P.adj (i + 1) j y x (by omega) hj).1 a with ⟨e, b⟩ | ⟨e, b⟩ | ⟨e, b⟩
    · subst e
      exact .inr (.inl ⟨x, wS, b.symm⟩)
    · subst e
      exact .inr (.inr (.inr ⟨x, wS, b⟩))
    · obtain rfl : j = i := by omega
      exact .inr (.inr (.inl ⟨x, wS, b⟩))

omit [DecidableEq V] [Fintype W] in
theorem isState_of_max {S : Finset W} (h : MaxIndep G S) {i : ℕ} (i0 : 0 < i) (hi : i + 2 < n) :
    IsState H J (column P S i, column P S (i + 1)) := by
  obtain ⟨ind, com, dom⟩ := columns_of_max P h
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  exact ⟨ind _ (by omega), ind _ (by omega), com _ (by omega),
    ⟨_, ind j (by omega), com j (by omega), dom j (by omega)⟩,
    ⟨_, ind (j + 3) (by omega), com (j + 2) (by omega), dom (j + 1) (by omega)⟩⟩

omit [DecidableEq V] [Fintype W] in
/-- Changing the inner columns along a walk of states gives another set of the fiber. -/
theorem glue {S0 : Finset W} (h0 : MaxIndep G S0) (c : ℕ → Finset V) (hn : 7 ≤ n)
    (ends : ∀ i < n, i < 3 ∨ n - 3 ≤ i → c i = column P S0 i)
    (ind : ∀ i < n, Indep H (c i)) (com : ∀ i, i + 1 < n → Compat J (c i) (c (i + 1)))
    (dom : ∀ i, i + 2 < n → Dom H J (c i) (c (i + 1)) (c (i + 2))) :
    ∃ S, MaxIndep G S ∧ S \ support P = S0 \ support P ∧ ∀ i < n, column P S i = c i := by
  classical
  set S : Finset W := (S0 \ support P) ∪ (range n).biUnion fun i => (c i).image (P.v i) with hS
  have on : ∀ i < n, ∀ x, (P.v i x ∈ S ↔ x ∈ c i) := by
    intro i hi x
    rw [hS, mem_union, mem_biUnion]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact absurd ((mem_support P).2 ⟨i, hi, x, rfl⟩) (Finset.mem_sdiff.1 h).2
      · obtain ⟨y, hy, e⟩ := mem_image.1 h
        obtain ⟨rfl, rfl⟩ := P.inj j i y x (mem_range.1 hj) hi e
        exact hy
    · exact fun h => .inr ⟨i, mem_range.2 hi, mem_image_of_mem _ h⟩
  have off : ∀ w, w ∉ support P → (w ∈ S ↔ w ∈ S0) := by
    intro w hw
    rw [hS, mem_union, Finset.mem_sdiff, mem_biUnion]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact h.1
      · obtain ⟨y, _, e⟩ := mem_image.1 h
        exact absurd ((mem_support P).2 ⟨j, mem_range.1 hj, y, e⟩) hw
    · exact fun h => .inl ⟨h, hw⟩
  have near : ∀ i < n, i < 3 ∨ n - 3 ≤ i → ∀ x, (P.v i x ∈ S ↔ P.v i x ∈ S0) := by
    intro i hi e x
    rw [on i hi, ends i hi e, mem_column]
  -- an outside vertex only sees the outside and the two end columns
  have reach : ∀ w b, w ∉ support P → G.Adj w b → b ∈ support P →
      ∃ i < n, (i = 0 ∨ i = n - 1) ∧ ∃ x, P.v i x = b := by
    intro w b hw a hb
    obtain ⟨i, hi, x, rfl⟩ := (mem_support P).1 hb
    refine ⟨i, hi, ?_, x, rfl⟩
    by_contra e
    obtain ⟨j, hj, y, rfl⟩ := P.inner i x w (by omega) (by omega) a.symm
    exact hw ((mem_support P).2 ⟨j, hj, y, rfl⟩)
  have agree : ∀ w b, w ∉ support P → G.Adj w b → (b ∈ S ↔ b ∈ S0) := by
    intro w b hw a
    by_cases hb : b ∈ support P
    · obtain ⟨i, hi, e, x, rfl⟩ := reach w b hw a hb
      exact near i hi (by omega) x
    · exact off b hb
  refine ⟨S, ⟨fun a ha b hb ab => ?_, fun a ha => ?_⟩, ?_, fun i hi => ?_⟩
  · by_cases aP : a ∈ support P
    swap
    · exact h0.1 a ((off a aP).1 ha) b ((agree a b aP ab).1 hb) ab
    by_cases bP : b ∈ support P
    swap
    · exact h0.1 a ((agree b a bP ab.symm).1 ha) b ((off b bP).1 hb) ab
    obtain ⟨i, hi, x, rfl⟩ := (mem_support P).1 aP
    obtain ⟨j, hj, y, rfl⟩ := (mem_support P).1 bP
    rw [on i hi] at ha
    rw [on j hj] at hb
    rcases (P.adj i j x y hi hj).1 ab with ⟨rfl, a⟩ | ⟨rfl, a⟩ | ⟨rfl, a⟩
    · exact ind i hi x ha y hb a
    · exact com i hj x ha y hb a
    · exact com j hi y hb x ha a
  · by_cases aP : a ∈ support P
    swap
    · obtain ⟨b, hb, ab⟩ := h0.2 a fun h => ha ((off a aP).2 h)
      exact ⟨b, (agree a b aP ab).2 hb, ab⟩
    obtain ⟨i, hi, y, rfl⟩ := (mem_support P).1 aP
    rw [on i hi] at ha
    by_cases e : 2 ≤ i ∧ i + 2 < n
    · -- a column tested by the walk
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have step : ∀ k < n, ∀ x ∈ c k, G.Adj (P.v (j + 1) y) (P.v k x) →
          ∃ b ∈ S, G.Adj (P.v (j + 1) y) b := fun k hk x hx a =>
        ⟨_, (on k hk x).2 hx, a⟩
      rcases dom j (by omega) y with h | ⟨x, hx, b⟩ | ⟨x, hx, b⟩ | ⟨x, hx, b⟩
      · exact absurd h ha
      · exact step _ hi x hx ((P.adj _ _ y x hi hi).2 (.inl ⟨rfl, b.symm⟩))
      · exact step j (by omega) x hx
          ((P.adj _ _ y x hi (by omega)).2 (.inr (.inr ⟨rfl, b⟩)))
      · exact step (j + 2) (by omega) x hx
          ((P.adj _ _ y x hi (by omega)).2 (.inr (.inl ⟨rfl, b⟩)))
    · have old : P.v i y ∉ S0 := fun h => ha (by
        rw [← on i hi]
        exact (near i hi (by omega) y).2 h)
      obtain ⟨b, hb, ab⟩ := h0.2 _ old
      refine ⟨b, ?_, ab⟩
      by_cases bP : b ∈ support P
      · obtain ⟨k, hk, x, rfl⟩ := (mem_support P).1 bP
        have adjk := (P.adj i k y x hi hk).1 ab
        exact (near k hk (by omega) x).2 hb
      · exact (off b bP).2 hb
  · ext w
    rw [Finset.mem_sdiff, Finset.mem_sdiff]
    exact and_congr_left fun h => off w h
  · ext x
    rw [mem_column, on i hi]

open Classical in
/-- The weighted count of a fiber as a sum over walks of states. -/
theorem sum_fiber {S0 : Finset W} (h0 : MaxIndep G S0) (hn : 7 ≤ n) {z : ℝ} (hz : 0 < z)
    (s t : State H J) (hs : s.1 = (column P S0 1, column P S0 2))
    (ht : t.1 = (column P S0 (n - 3), column P S0 (n - 2))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Finset V → ℝ) (a : ℕ) (ha : a ≤ n - 4),
      ∑ S ∈ fiber P (boundary P S0), load P z S * f (column P S (a + 1))
        = C * ∑ p : Fin (n - 4 + 1) → State H J,
            weight (transfer H J z) (n - 4) s t p * f (p ⟨a, by omega⟩).1.1 := by
  set C := z ^ ((column P S0 0).card + (column P S0 1).card + (column P S0 2).card
    + (column P S0 (n - 1)).card) with hC
  refine ⟨C, pow_nonneg hz.le _, fun f a ha => ?_⟩
  -- the walk of a set
  have inF : ∀ S ∈ fiber P (boundary P S0), MaxIndep G S ∧ boundary P S = boundary P S0 :=
    fun S hS => (mem_filter.1 hS).2
  have st : ∀ S ∈ fiber P (boundary P S0), ∀ i : Fin (n - 4 + 1),
      IsState H J (column P S (i.val + 1), column P S (i.val + 2)) := by
    intro S hS i
    have := i.isLt
    exact isState_of_max P (inF S hS).1 (by omega) (by omega)
  let walk : ∀ S ∈ fiber P (boundary P S0), Fin (n - 4 + 1) → State H J :=
    fun S hS i => ⟨_, st S hS i⟩
  set good := univ.filter fun p : Fin (n - 4 + 1) → State H J =>
    p 0 = s ∧ p (Fin.last _) = t ∧ ∀ i : Fin (n - 4), Step H J (p i.castSucc) (p i.succ)
    with hgood
  have only : ∑ p : Fin (n - 4 + 1) → State H J,
        weight (transfer H J z) (n - 4) s t p * f (p ⟨a, by omega⟩).1.1
      = ∑ p ∈ good, (∏ i : Fin (n - 4), z ^ (p i.succ).1.2.card) * f (p ⟨a, by omega⟩).1.1 := by
    rw [hgood, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases e : p 0 = s ∧ p (Fin.last _) = t
    swap
    · rw [weight, ite_eq_right e, zero_mul, ite_eq_right fun h => e ⟨h.1, h.2.1⟩]
    rw [weight, ite_eq_left e]
    by_cases g : ∀ i : Fin (n - 4), Step H J (p i.castSucc) (p i.succ)
    · rw [ite_eq_left ⟨e.1, e.2, g⟩]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      rw [transfer, of_apply, ite_eq_left (g i)]
    · rw [ite_eq_right fun h => g h.2.2]
      obtain ⟨i, hi⟩ := not_forall.1 g
      rw [prod_eq_zero (mem_univ i) (by rw [transfer, of_apply, ite_eq_right hi]), zero_mul]
  rw [only, mul_sum]
  have data : ∀ S ∈ fiber P (boundary P S0), ∀ i < n, i < 3 ∨ n - 3 ≤ i →
      column P S i = column P S0 i := by
    intro S hS i hi e
    have h := (inF S hS).2
    simp only [boundary, Prod.mk.injEq] at h
    obtain ⟨-, h0', h1, h2, h3, h4, h5⟩ := h
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = n - 3 ∨ i = n - 2 ∨ i = n - 1 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  -- the value of one set
  have value : ∀ S (hS : S ∈ fiber P (boundary P S0)),
      load P z S * f (column P S (a + 1))
        = C * ((∏ i : Fin (n - 4), z ^ (walk S hS i.succ).1.2.card)
            * f (walk S hS ⟨a, by omega⟩).1.1) := by
    intro S hS
    rw [← mul_assoc]
    congr 1
    rw [load, card_inter_support, hC, prod_pow_eq_pow_sum, ← pow_add]
    congr 1
    have split : ∑ i ∈ range n, (column P S i).card
        = (∑ i ∈ range 3, (column P S i).card)
          + (∑ i ∈ range (n - 4), (column P S (3 + i)).card) + (column P S (n - 1)).card := by
      rw [← sum_range_add, show 3 + (n - 4) = n - 1 by omega, ← sum_range_succ,
        show n - 1 + 1 = n by omega]
    have mid : ∑ i : Fin (n - 4), (walk S hS i.succ).1.2.card
        = ∑ i ∈ range (n - 4), (column P S (3 + i)).card := by
      rw [← Fin.sum_univ_eq_sum_range fun i => (column P S (3 + i)).card]
      refine sum_congr rfl fun i _ => ?_
      change (column P S (i.succ.val + 2)).card = _
      rw [Fin.val_succ, show i.val + 1 + 2 = 3 + i.val by omega]
    rw [split, mid, sum_range_succ, sum_range_succ, sum_range_one,
      data S hS 0 (by omega) (by omega), data S hS 1 (by omega) (by omega),
      data S hS 2 (by omega) (by omega), data S hS (n - 1) (by omega) (by omega)]
    omega
  refine sum_bij (fun S hS => walk S hS) (fun S hS => ?_) (fun S hS S' hS' e => ?_)
    (fun p hp => ?_) value
  · refine mem_filter.2 ⟨mem_univ _, ?_, ?_, fun i => ⟨rfl, ?_⟩⟩
    · refine Subtype.ext ?_
      rw [hs]
      change (column P S 1, column P S 2) = _
      rw [data S hS 1 (by omega) (by omega), data S hS 2 (by omega) (by omega)]
    · refine Subtype.ext ?_
      rw [ht]
      change (column P S (n - 4 + 1), column P S (n - 4 + 2)) = _
      rw [show n - 4 + 1 = n - 3 by omega, show n - 4 + 2 = n - 2 by omega,
        data S hS (n - 3) (by omega) (by omega), data S hS (n - 2) (by omega) (by omega)]
    · have := i.isLt
      exact (columns_of_max P (inF S hS).1).2.2 (i.val + 1) (by omega)
  · have cols : ∀ i < n, column P S i = column P S' i := by
      intro i hi
      by_cases b : i < 3 ∨ n - 3 ≤ i
      · rw [data S hS i hi b, data S' hS' i hi b]
      · have h := congrFun e ⟨i - 1, by omega⟩
        have := congrArg (fun q : State H J => q.1.1) h
        change column P S (i - 1 + 1) = column P S' (i - 1 + 1) at this
        rwa [show i - 1 + 1 = i by omega] at this
    have out : S \ support P = S' \ support P :=
      (congrArg Prod.fst (inF S hS).2).trans (congrArg Prod.fst (inF S' hS').2).symm
    ext w
    by_cases hw : w ∈ support P
    · obtain ⟨i, hi, x, rfl⟩ := (mem_support P).1 hw
      rw [← mem_column, ← mem_column, cols i hi]
    · have := Finset.ext_iff.1 out w
      simpa [hw] using this
  · obtain ⟨-, p0, pl, steps⟩ := mem_filter.1 hp
    -- the columns described by the walk
    set c : ℕ → Finset V := fun i =>
      if i = 0 ∨ i = n - 1 then column P S0 i
      else if h : i ≤ n - 3 then (p ⟨i - 1, by omega⟩).1.1
      else (p (Fin.last _)).1.2 with hc
    have cfirst : ∀ i (h : i + 1 ≤ n - 3), c (i + 1) = (p ⟨i, by omega⟩).1.1 := by
      intro i h
      rw [hc]
      dsimp only
      rw [ite_eq_right (by omega), dite_eq_left h]
      rfl
    have csecond : ∀ i (h : i ≤ n - 4), c (i + 2) = (p ⟨i, by omega⟩).1.2 := by
      intro i h
      rcases lt_or_eq_of_le h with h' | rfl
      · rw [cfirst (i + 1) (by omega)]
        exact ((steps ⟨i, h'⟩).1).symm
      · rw [hc]
        dsimp only
        rw [ite_eq_right (by omega), dite_eq_right (by omega)]
        rfl
    have c0 : c 0 = column P S0 0 := by simp [hc]
    have clast : c (n - 1) = column P S0 (n - 1) := by simp [hc]
    have e1 : c 1 = column P S0 1 := by
      rw [cfirst 0 (by omega), show (⟨0, by omega⟩ : Fin (n - 4 + 1)) = 0 from rfl, p0, hs]
    have e2 : c 2 = column P S0 2 := by
      rw [csecond 0 (by omega), show (⟨0, by omega⟩ : Fin (n - 4 + 1)) = 0 from rfl, p0, hs]
    have e3 : c (n - 3) = column P S0 (n - 3) := by
      have h := cfirst (n - 4) (by omega)
      rw [show c (n - 4 + 1) = c (n - 3) from congrArg c (by omega)] at h
      rw [h, show (⟨n - 4, by omega⟩ : Fin (n - 4 + 1)) = Fin.last _ from rfl, pl, ht]
    have e4 : c (n - 2) = column P S0 (n - 2) := by
      have h := csecond (n - 4) le_rfl
      rw [show c (n - 4 + 2) = c (n - 2) from congrArg c (by omega)] at h
      rw [h, show (⟨n - 4, by omega⟩ : Fin (n - 4 + 1)) = Fin.last _ from rfl, pl, ht]
    have ends : ∀ i < n, i < 3 ∨ n - 3 ≤ i → c i = column P S0 i := by
      intro i hi e
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = n - 3 ∨ i = n - 2 ∨ i = n - 1 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    obtain ⟨ind0, com0, dom0⟩ := columns_of_max P h0
    have ind : ∀ i < n, Indep H (c i) := by
      intro i hi
      by_cases b : i = 0 ∨ i = n - 1
      · rw [ends i hi (by omega)]
        exact ind0 i hi
      by_cases b' : i ≤ n - 3
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [cfirst j b']
        exact (p _).2.left
      · have h := csecond (n - 4) le_rfl
        rw [show n - 4 + 2 = i by omega] at h
        rw [h]
        exact (p _).2.right
    have com : ∀ i, i + 1 < n → Compat J (c i) (c (i + 1)) := by
      intro i hi
      by_cases b : i = 0 ∨ i = n - 2
      · rw [ends i (by omega) (by omega), ends (i + 1) hi (by omega)]
        exact com0 i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [cfirst j (by omega), csecond j (by omega)]
      exact (p _).2.compat
    have dom : ∀ i, i + 2 < n → Dom H J (c i) (c (i + 1)) (c (i + 2)) := by
      intro i hi
      by_cases b : i = 0 ∨ i = n - 3
      · rw [ends i (by omega) (by omega), ends (i + 1) (by omega) (by omega),
          ends (i + 2) hi (by omega)]
        exact dom0 i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have s := steps ⟨j, by omega⟩
      have x := cfirst j (by omega)
      have y := csecond j (by omega)
      have w := csecond (j + 1) (by omega)
      rw [x, y, show j + 1 + 2 = j + 1 + 2 from rfl, w]
      exact s.2
    obtain ⟨S, max, out, cols⟩ := glue P h0 c hn ends ind com dom
    have mem : S ∈ fiber P (boundary P S0) := by
      refine mem_filter.2 ⟨mem_univ _, max, ?_⟩
      simp only [boundary, Prod.mk.injEq]
      refine ⟨out, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        rw [cols _ (by omega), ends _ (by omega) (by omega)]
    refine ⟨S, mem, funext fun i => Subtype.ext (Prod.ext ?_ ?_)⟩
    · have := i.isLt
      change column P S (i.val + 1) = _
      rw [cols _ (by omega), cfirst i.val (by omega)]
    · have := i.isLt
      change column P S (i.val + 2) = _
      rw [cols _ (by omega), csecond i.val (by omega)]

/-- **Deep rarity in long strips.** For a fixed cross-section, interface and weight `z`, there
is a label selected with probability below one half at every deep column, in every host and
for every fixed outside and end trace. -/
theorem exists_rare_label [Nonempty V] (I : Interface H J) {z : ℝ} (hz : 0 < z) :
    ∃ x : V, ∃ η > 0, ∃ m : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
      (n : ℕ) (P : Strip H J G n) (D) (k : ℕ), m + 1 ≤ k → k + m + 3 ≤ n →
      ∑ S ∈ (fiber P D).filter (fun S => P.v k x ∈ S), load P z S
        ≤ (1 / 2 - η) * ∑ S ∈ fiber P D, load P z S := by
  classical
  obtain ⟨x, η, ηpos, m, rare⟩ := exists_rare I hz
  refine ⟨x, η, ηpos, max m 3, fun W _ _ G n P D k hk hkn => ?_⟩
  have m3 : 3 ≤ max m 3 := le_max_right _ _
  rcases (fiber P D).eq_empty_or_nonempty with e | ⟨S0, h0⟩
  · simp [e]
  obtain ⟨-, max0, rfl⟩ := mem_filter.1 h0
  have hn : 7 ≤ n := by omega
  have ss := isState_of_max P max0 (i := 1) one_pos (by omega)
  have tt := isState_of_max P max0 (i := n - 3) (by omega) (by omega)
  rw [show n - 3 + 1 = n - 2 by omega] at tt
  set s : State H J := ⟨_, ss⟩ with hs
  set t : State H J := ⟨_, tt⟩ with ht
  obtain ⟨C, C0, count⟩ := sum_fiber P max0 hn hz s t rfl rfl
  set a := k - 1 with ha
  set b := n - 3 - k with hb
  have ab : n - 4 = a + b := by omega
  have occ := count (fun A => if x ∈ A then 1 else 0) a (by omega)
  have all := count (fun _ => 1) a (by omega)
  simp only [mul_one] at all
  have left : ∑ S ∈ (fiber P (boundary P S0)).filter (fun S => P.v k x ∈ S), load P z S
      = ∑ S ∈ fiber P (boundary P S0),
          load P z S * (if x ∈ column P S (a + 1) then 1 else 0) := by
    rw [sum_filter]
    refine sum_congr rfl fun S _ => ?_
    rw [show a + 1 = k by omega]
    simp only [mem_column, mul_ite, mul_one, mul_zero]
  have mm : m ≤ max m 3 := le_max_left _ _
  have key := rare a (by omega) b (by omega) s t
  have shift : ∀ L (h : L = a + b) (g : State H J → ℝ),
      ∑ p : Fin (L + 1) → State H J, weight (transfer H J z) L s t p * g (p ⟨a, by omega⟩)
        = bridge (transfer H J z) g a b s t := by
    intro L h g
    subst h
    rw [bridge_eq_sum]
  have total : ∑ p : Fin (n - 4 + 1) → State H J, weight (transfer H J z) (n - 4) s t p
      = (transfer H J z ^ (a + b)) s t := by
    rw [← pow_eq_sum, ab]
  rw [left, occ, all, total, shift _ ab fun q => if x ∈ q.1.1 then 1 else 0,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left key C0

open Classical in
/-- **A rare edge.** In every host with a long enough strip, two adjacent vertices are each in
at most half of the maximal independent sets. For a bipartite host this is the graph form of
Frankl's conjecture. -/
theorem exists_rare_edge [Nonempty V] (I : Interface H J) :
    ∃ N : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) (n : ℕ)
      (_ : Strip H J G n), N ≤ n → ∃ a b : W, G.Adj a b ∧
        2 * (univ.filter fun S => MaxIndep G S ∧ a ∈ S).card
          ≤ (univ.filter fun S => MaxIndep G S).card ∧
        2 * (univ.filter fun S => MaxIndep G S ∧ b ∈ S).card
          ≤ (univ.filter fun S => MaxIndep G S).card := by
  obtain ⟨x, η, ηpos, m, rare⟩ := exists_rare_label I (z := 1) one_pos
  refine ⟨2 * m + 5, fun W _ _ G n P hn => ?_⟩
  have half : ∀ k, m + 1 ≤ k → k + m + 3 ≤ n →
      2 * (univ.filter fun S => MaxIndep G S ∧ P.v k x ∈ S).card
        ≤ (univ.filter fun S => MaxIndep G S).card := by
    intro k h1 h2
    have parts : ∀ (q : Finset W → Prop) [DecidablePred q],
        (univ.filter fun S => MaxIndep G S ∧ q S).card
          = ∑ D, ((fiber P D).filter q).card := by
      intro q _
      rw [card_eq_sum_card_fiberwise (f := boundary P) (t := univ) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun D _ => congrArg card ?_
      ext S
      simp only [fiber, mem_filter, mem_univ, true_and]
      tauto
    have each : ∀ D, 2 * ((fiber P D).filter fun S => P.v k x ∈ S).card ≤ (fiber P D).card := by
      intro D
      have h := rare W G n P D k h1 h2
      simp only [load, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
      have : (2 : ℝ) * ((fiber P D).filter fun S => P.v k x ∈ S).card ≤ (fiber P D).card := by
        have := mul_nonneg ηpos.le (Nat.cast_nonneg (α := ℝ) (fiber P D).card)
        linarith [show (1 / 2 - η) * ((fiber P D).card : ℝ)
          = (fiber P D).card / 2 - η * (fiber P D).card by ring]
      exact_mod_cast this
    have all := parts fun _ => True
    simp only [and_true, filter_true] at all
    rw [parts, all, mul_sum]
    exact sum_le_sum fun D _ => each D
  refine ⟨P.v (m + 1) x, P.v (m + 2) x, ?_, half _ le_rfl (by omega),
    half _ (by omega) (by omega)⟩
  exact (P.adj _ _ x x (by omega) (by omega)).2 (.inr (.inl ⟨rfl, I.diag x⟩))

end Host

end FranklStrips
