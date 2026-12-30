import Conjectures.HomogeneousCompactTwoInvariantMeasures.Cells
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The two measures and the group of values

The numbers `a n > b n > 0` of Section 2 of the written proof, the two probability measures
`m true` and `m false` on `B`, and the group `Gam` of the possible values of the pair of measures on
clopen sets. The measure `m t` gives the value `a n` to the cells of level `n` and type `t` and the
value `b n` to the cells of level `n` and the other type.
-/

open MeasureTheory Set TopologicalSpace Filter
open scoped NNReal ENNReal Topology

namespace HomogeneousCompactTwoInvariantMeasures

/-! ### The numbers -/

lemma four_le_K' (n : ℕ) : (4 : ℝ) ≤ K n := by exact_mod_cast four_le_K n

/-- Half of the total mass of a cell of level `n`. -/
noncomputable def l : ℕ → ℝ
  | 0 => 1 / 2
  | n + 1 => l n / (K n + 1)

/-- The solution of the recursion for the difference of the values of the two types. -/
noncomputable def e : ℕ → ℝ
  | 0 => 1 / 2
  | n + 1 => e n / (K n - 1)

lemma l_pos (n : ℕ) : 0 < l n := by
  induction n with
  | zero => norm_num [l]
  | succ n ih => rw [l]; positivity

lemma e_pos (n : ℕ) : 0 < e n := by
  induction n with
  | zero => norm_num [e]
  | succ n ih => rw [e]; exact div_pos ih (by linarith [four_le_K' n])

lemma l_succ (n : ℕ) : l n = (K n + 1) * l (n + 1) := by
  rw [l]
  field_simp

lemma e_succ (n : ℕ) : e n = (K n - 1) * e (n + 1) := by
  have : (K n : ℝ) - 1 ≠ 0 := by linarith [four_le_K' n]
  rw [e]
  field_simp

/-- The quotient of `l n` and `e n`. -/
noncomputable def r (n : ℕ) : ℝ := l n / e n

lemma r_pos (n : ℕ) : 0 < r n := div_pos (l_pos n) (e_pos n)

lemma r_zero : r 0 = 1 := by norm_num [r, l, e]

lemma r_succ (n : ℕ) : r (n + 1) = r n - r n * (2 / (K n + 1)) := by
  have h1 : (K n : ℝ) - 1 ≠ 0 := by linarith [four_le_K' n]
  have h2 : (K n : ℝ) + 1 ≠ 0 := by linarith [four_le_K' n]
  have h3 := (e_pos n).ne'
  rw [r, r, l, e]
  field_simp
  ring

lemma r_strictAnti : StrictAnti r := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  rw [r_succ]
  have : 0 < r n * (2 / (K n + 1)) := mul_pos (r_pos n) (by positivity)
  linarith

lemma r_lower (n : ℕ) : 1 / 10 + (1 / 2) ^ (n + 1) ≤ r (n + 1) := by
  induction n with
  | zero => rw [r_succ, r_zero]; norm_num [K]
  | succ n ih =>
    rw [r_succ]
    have h1 : r (n + 1) ≤ 1 := by
      rw [← r_zero]
      exact r_strictAnti.antitone (Nat.zero_le _)
    have h2 : (2 : ℝ) / (K (n + 1) + 1) ≤ (1 / 2) ^ (n + 2) := by
      rw [div_le_iff₀ (by positivity)]
      have : ((1 : ℝ) / 2) ^ (n + 2) * K (n + 1) = 2 := by
        simp only [K, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
        field_simp
        ring
      have h3 : (0 : ℝ) < (1 / 2) ^ (n + 2) := by positivity
      nlinarith
    have h3 : r (n + 1) * (2 / (K (n + 1) + 1)) ≤ (1 / 2) ^ (n + 2) :=
      (mul_le_of_le_one_left (by positivity) h1).trans h2
    have h4 : ((1 : ℝ) / 2) ^ (n + 1) = (1 / 2) ^ (n + 2) + (1 / 2) ^ (n + 1 + 1) := by ring
    linarith

/-- The limit `θ` of the numbers `r n`. -/
noncomputable def theta : ℝ := ⨅ n, r n

lemma r_bdd : BddBelow (range r) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (r_pos n).le⟩

lemma theta_lt (n : ℕ) : theta < r n :=
  (ciInf_le r_bdd (n + 1)).trans_lt (r_strictAnti n.lt_succ_self)

lemma theta_pos : 0 < theta := by
  refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 10) (le_ciInf fun n ↦ ?_)
  have h1 := r_lower n
  have h2 : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
  linarith [r_strictAnti n.lt_succ_self]

lemma tendsto_r : Tendsto r atTop (𝓝 theta) := tendsto_atTop_ciInf r_strictAnti.antitone r_bdd

/-- The value of `m t` on a cell of level `n` and type `t`. -/
noncomputable def a (n : ℕ) : ℝ := l n + theta * e n

/-- The value of `m t` on a cell of level `n` and the type other than `t`. -/
noncomputable def b (n : ℕ) : ℝ := l n - theta * e n

lemma b_pos (n : ℕ) : 0 < b n := by
  have h := theta_lt n
  rw [r, lt_div_iff₀ (e_pos n)] at h
  exact sub_pos.2 h

lemma b_lt_a (n : ℕ) : b n < a n := by
  have := mul_pos theta_pos (e_pos n)
  rw [a, b]
  linarith

lemma a_pos (n : ℕ) : 0 < a n := (b_pos n).trans (b_lt_a n)

lemma a_succ (n : ℕ) : a n = K n * a (n + 1) + b (n + 1) := by
  rw [a, a, b, l_succ, e_succ]
  ring

lemma b_succ (n : ℕ) : b n = K n * b (n + 1) + a (n + 1) := by
  rw [b, a, b, l_succ, e_succ]
  ring

lemma tendsto_a : Tendsto a atTop (𝓝 0) := by
  have h : ∀ n, a n ≤ (1 / 4) ^ n * a 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := a_succ n
      have h2 := mul_le_mul_of_nonneg_right (four_le_K' n) (a_pos (n + 1)).le
      rw [pow_succ]
      linarith [b_pos (n + 1)]
  refine squeeze_zero (fun n ↦ (a_pos n).le) h ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
    (by norm_num)).mul_const (a 0)

lemma tendsto_b : Tendsto b atTop (𝓝 0) :=
  squeeze_zero (fun n ↦ (b_pos n).le) (fun n ↦ (b_lt_a n).le) tendsto_a

lemma tendsto_ratio : Tendsto (fun n ↦ b n / a n) atTop (𝓝 0) := by
  have h : ∀ n, b n / a n = (r n - theta) / (r n + theta) := by
    intro n
    have h1 := (e_pos n).ne'
    have h2 := (a_pos n).ne'
    have h3 : r n + theta ≠ 0 := (add_pos (r_pos n) theta_pos).ne'
    have h4 : r n * e n = l n := div_mul_cancel₀ _ h1
    rw [div_eq_div_iff h2 h3, a, b, ← h4]
    ring
  simp_rw [h]
  have := (tendsto_r.sub_const theta).div (tendsto_r.add_const theta)
    (add_pos theta_pos theta_pos).ne'
  rw [sub_self, zero_div] at this
  exact this

/-! ### The measures -/

/-- The values of the measure `m t` on the cells of level `n` and type `s`. -/
noncomputable def val (t : Bool) (n : ℕ) (s : Bool) : ℝ := if s = t then a n else b n

lemma isRec_val (t : Bool) : IsRec (val t) := by
  intro n s
  cases s <;> cases t <;> simp [val, ← a_succ, ← b_succ]

lemma val_pos (t : Bool) (n : ℕ) (s : Bool) : 0 < val t n s := by
  unfold val
  split_ifs
  exacts [a_pos n, b_pos n]

lemma val_le (t : Bool) (n : ℕ) (s : Bool) : val t n s ≤ a n := by
  unfold val
  split_ifs
  exacts [le_rfl, (b_lt_a n).le]

/-- The two measures: `m false` is `μ₊` and `m true` is `μ₋` in the written proof. -/
noncomputable def m (t : Bool) : Measure B :=
  (exists_measure_of_rec (isRec_val t) fun n s ↦ (val_pos t n s).le).choose

instance (t : Bool) : IsFiniteMeasure (m t) :=
  (exists_measure_of_rec (isRec_val t) fun n s ↦ (val_pos t n s).le).choose_spec.1

lemma m_cell (t : Bool) (n : ℕ) (x : B) : (m t).real (cell n x) = val t n (ty n x) :=
  (exists_measure_of_rec (isRec_val t) fun n s ↦ (val_pos t n s).le).choose_spec.2 n x

/-- There is one cell of level `0` of each type. -/
lemma tot_zero_univ (c : Bool → ℝ) : tot c 0 univ = c false + c true := by
  classical
  let q : Fin (width 0) ≃ Rep 0 :=
    { toFun := fun j ↦ ⟨Function.update (0 : B) 0 j, fun i hi ↦
        (Function.update_of_ne (Nat.pos_iff_ne_zero.1 hi) j (0 : B))⟩
      invFun := fun s ↦ s.1 0
      left_inv := fun j ↦ Function.update_self (0 : ℕ) j (0 : B)
      right_inv := fun s ↦ Subtype.ext (funext fun i ↦ by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · exact Function.update_self (0 : ℕ) _ (0 : B)
        · exact (Function.update_of_ne (Nat.pos_iff_ne_zero.1 hi) _ (0 : B)).trans
             (s.2 i hi).symm) }
  have hq : ∀ j, (q j).1 0 = j := fun j ↦ Function.update_self (0 : ℕ) j (0 : B)
  rw [tot, ← q.sum_comp]
  change ∑ j : Fin 2, _ = _
  rw [Fin.sum_univ_two]
  have h0 : ty 0 (q 0).1 = false := by rw [ty, hq]; rfl
  have h1 : ty 0 (q 1).1 = true := by rw [ty, hq]; rfl
  simp only [mem_univ, ite_true]
  exact congrArg₂ (· + ·) (congrArg c h0) (congrArg c h1)

instance (t : Bool) : IsProbabilityMeasure (m t) := by
  have h : (m t).real univ = 1 := by
    rw [measureReal_eq_tot (m_cell t 0) (n := 0) (fun _ _ ↦ subset_univ _), tot_zero_univ]
    cases t <;> norm_num [val, a, b, l]
  refine ⟨?_⟩
  rw [← ENNReal.toReal_eq_one_iff]
  exact h

/-- The pair of the values of the two measures on `E`. -/
noncomputable def v (E : Set B) : Bool → ℝ := fun t ↦ (m t).real E

lemma v_mono {E F : Set B} (h : E ⊆ F) (t : Bool) : v E t ≤ v F t := measureReal_mono h

lemma v_cell_le (n : ℕ) (x : B) (t : Bool) : v (cell n x) t ≤ a n :=
  (m_cell t n x).trans_le (val_le _ _ _)

lemma v_cell_pos (n : ℕ) (x : B) (t : Bool) : 0 < v (cell n x) t :=
  (val_pos _ _ _).trans_eq (m_cell t n x).symm

lemma v_pos {U : Set B} (hU : IsOpen U) (h : U.Nonempty) (t : Bool) : 0 < v U t := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨n, hn⟩ := exists_cell_subset (hU.mem_nhds hx)
  exact (v_cell_pos n x t).trans_le (v_mono hn t)

lemma v_diff {E F : Set B} (hE : MeasurableSet E) (h : E ⊆ F) : v (F \ E) = v F - v E :=
  funext fun _ ↦ measureReal_sdiff h hE

lemma measure_singleton_m (t : Bool) (x : B) : m t {x} = 0 := by
  rw [← measureReal_eq_zero_iff]
  refine le_antisymm (ge_of_tendsto' tendsto_a fun n ↦ ?_) measureReal_nonneg
  exact (measureReal_mono (singleton_subset_iff.2 (mem_cell_self n x))).trans (v_cell_le n x t)

lemma m_ne : m false ≠ m true := by
  intro h
  have h1 := m_cell false 0 0
  rw [h, m_cell true 0 0] at h1
  have := b_lt_a 0
  simp only [val, show ty 0 0 = false from rfl] at h1
  simp at h1
  linarith

/-! ### The group of values -/

open Classical in
/-- The number of cells of level `n` and type `t` in `U`. -/
noncomputable def cnt (n : ℕ) (U : Set B) (t : Bool) : ℕ :=
  (Finset.univ.filter fun s : Rep n ↦ s.1 ∈ U ∧ ty n s.1 = t).card

lemma tot_eq_cnt (c : Bool → ℝ) (n : ℕ) (U : Set B) (t : Bool) :
    tot c n U = cnt n U t * c t + cnt n U (!t) * c (!t) := by
  classical
  have h : ∀ s : Rep n, (if s.1 ∈ U then c (ty n s.1) else 0) =
      (if s.1 ∈ U ∧ ty n s.1 = t then c t else 0) +
        (if s.1 ∈ U ∧ ty n s.1 = !t then c (!t) else 0) := by
    intro s
    by_cases h1 : s.1 ∈ U
    · by_cases h2 : ty n s.1 = t
      · simp [h1, h2]
      · have h3 : ty n s.1 = !t := by revert h2; cases ty n s.1 <;> cases t <;> simp
        simp [h1, h3]
    · simp [h1]
  rw [tot, Finset.sum_congr rfl fun s _ ↦ h s, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, cnt, cnt]
  simp

lemma v_eq_cnt {n : ℕ} {U : Set B} (hU : Sat n U) (t : Bool) :
    v U t = cnt n U t * a n + cnt n U (!t) * b n := by
  rw [v, measureReal_eq_tot (m_cell t n) hU, tot_eq_cnt _ _ _ t]
  cases t <;> simp [val]

/-- `γ` is the value of a formal integral combination of cells of level `n`. -/
def IsVal (n : ℕ) (γ : Bool → ℝ) (c : Bool → ℤ) : Prop := ∀ t, γ t = c t * a n + c (!t) * b n

lemma IsVal.succ {n : ℕ} {γ : Bool → ℝ} {c : Bool → ℤ} (h : IsVal n γ c) :
    IsVal (n + 1) γ fun t ↦ c t * K n + c (!t) := by
  intro t
  simp only [h t, a_succ n, b_succ n, Bool.not_not]
  push_cast
  ring

lemma IsVal.exists_of_le {k n : ℕ} (hkn : k ≤ n) {γ : Bool → ℝ} {c : Bool → ℤ} (h : IsVal k γ c) :
    ∃ d, IsVal n γ d := by
  induction n, hkn using Nat.le_induction with
  | base => exact ⟨c, h⟩
  | succ n hn ih => exact ⟨_, ih.choose_spec.succ⟩

/-- Formula (3) of the written proof. -/
lemma IsVal.coeff {n : ℕ} {γ : Bool → ℝ} {c : Bool → ℤ} (h : IsVal n γ c) (t : Bool) :
    (c t : ℝ) * (a n * a n - b n * b n) = a n * γ t - b n * γ (!t) := by
  rw [h t, h (!t), Bool.not_not]
  ring

lemma sq_pos (n : ℕ) : 0 < a n * a n - b n * b n := by
  nlinarith [b_pos n, b_lt_a n]

lemma IsVal.unique {n : ℕ} {γ : Bool → ℝ} {c d : Bool → ℤ} (h : IsVal n γ c) (h' : IsVal n γ d) :
    c = d := by
  funext t
  have h1 := (h.coeff t).trans (h'.coeff t).symm
  exact_mod_cast mul_right_cancel₀ (sq_pos n).ne' h1

/-- For positive `γ` the coefficients are positive at all large levels. -/
lemma eventually_coeff_pos {γ : Bool → ℝ} (h : ∀ t, 0 < γ t) :
    ∀ᶠ n in atTop, ∀ c, IsVal n γ c → ∀ t, 0 < c t := by
  have h1 : ∀ t, ∀ᶠ n in atTop, b n / a n * γ (!t) < γ t := by
    intro t
    have := tendsto_ratio.mul_const (γ (!t))
    rw [zero_mul] at this
    exact this.eventually_lt_const (h t)
  filter_upwards [h1 false, h1 true] with n h2 h3 c hc t
  have h4 : b n / a n * γ (!t) < γ t := by cases t <;> assumption
  rw [div_mul_eq_mul_div, div_lt_iff₀ (a_pos n)] at h4
  have h5 : 0 < (c t : ℝ) * (a n * a n - b n * b n) := by rw [hc.coeff t]; linarith
  exact_mod_cast pos_of_mul_pos_left h5 (sq_pos n).le

/-- The group `Γ` of the values of the pair of measures. -/
def Gam : AddSubgroup (Bool → ℝ) where
  carrier := {γ | ∃ n c, IsVal n γ c}
  zero_mem' := ⟨0, 0, fun t ↦ by simp⟩
  neg_mem' := by
    rintro γ ⟨n, c, h⟩
    refine ⟨n, -c, fun t ↦ ?_⟩
    rw [Pi.neg_apply, h t]
    push_cast [Pi.neg_apply]
    ring
  add_mem' := by
    rintro γ γ' ⟨n, c, h⟩ ⟨n', c', h'⟩
    obtain ⟨d, hd⟩ := h.exists_of_le (le_max_left n n')
    obtain ⟨d', hd'⟩ := h'.exists_of_le (le_max_right n n')
    refine ⟨max n n', d + d', fun t ↦ ?_⟩
    rw [Pi.add_apply, hd t, hd' t]
    push_cast [Pi.add_apply]
    ring

lemma isVal_cnt {n : ℕ} {U : Set B} (hU : Sat n U) : IsVal n (v U) fun t ↦ cnt n U t :=
  fun t ↦ by exact_mod_cast v_eq_cnt hU t

lemma v_mem_Gam {U : Set B} (hU : IsClopen U) : v U ∈ Gam := by
  obtain ⟨n, hn⟩ := exists_sat hU
  exact ⟨n, _, isVal_cnt hn⟩

/-- **Lemma 1(b).** Every element `γ` of the group with `0 ≪ γ ≪ v V` is the value of a clopen
subset of `V`. -/
theorem exists_clopen_subset {V : Set B} (hV : IsClopen V) {γ : Bool → ℝ} (hγ : γ ∈ Gam)
    (h0 : ∀ t, 0 < γ t) (h1 : ∀ t, γ t < v V t) : ∃ U ⊆ V, IsClopen U ∧ v U = γ := by
  classical
  obtain ⟨n₁, c₁, hc₁⟩ := hγ
  obtain ⟨n₂, hn₂⟩ := exists_sat hV
  have h2 : ∀ t, 0 < (v V - γ) t := fun t ↦ sub_pos.2 (h1 t)
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ := ((eventually_coeff_pos h0).and ((eventually_coeff_pos h2).and
    ((eventually_ge_atTop n₁).and (eventually_ge_atTop n₂)))).exists
  obtain ⟨c, hc⟩ := hc₁.exists_of_le hn3
  have hVn := hn₂.mono hn4
  have h3 := hn1 c hc
  have h4 : ∀ t, 0 < (cnt n V t : ℤ) - c t := hn2 _ fun t ↦ by
    rw [Pi.sub_apply, isVal_cnt hVn t, hc t]
    push_cast
    ring
  have h5 : ∀ t, ∃ S ⊆ Finset.univ.filter (fun s : Rep n ↦ s.1 ∈ V ∧ ty n s.1 = t),
      S.card = (c t).toNat := fun t ↦ Finset.exists_subset_card_eq (by
    have := h4 t
    unfold cnt at this
    omega)
  choose S hS hS' using h5
  have h6 : ∀ t, ∀ s ∈ S t, s.1 ∈ V ∧ ty n s.1 = t := fun t s hs ↦ by simpa using hS t hs
  let U : Set B := {x | rp n x ∈ S false ∪ S true}
  have hUm : ∀ x, x ∈ U ↔ rp n x ∈ S false ∪ S true := fun _ ↦ Iff.rfl
  have hU : Sat n U := by
    intro x hx y hy
    rwa [hUm, rp_eq_rp_iff.2 hy]
  have hUV : U ⊆ V := by
    intro x hx
    have : (rp n x).1 ∈ V := by
      rcases Finset.mem_union.1 hx with h | h
      · exact (h6 _ _ h).1
      · exact (h6 _ _ h).1
    exact hVn _ this (mem_cell_comm.1 (rp_mem_cell n x))
  refine ⟨U, hUV, hU.isClopen, ?_⟩
  have h7 : ∀ t, cnt n U t = (c t).toNat := by
    intro t
    rw [← hS' t, cnt]
    congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, h'⟩
      rw [hUm, rp_val, Finset.mem_union] at h
      rcases h with h | h
      · rw [← h', (h6 _ _ h).2]
        exact h
      · rw [← h', (h6 _ _ h).2]
        exact h
    · intro h
      refine ⟨?_, (h6 _ _ h).2⟩
      rw [hUm, rp_val, Finset.mem_union]
      cases t
      · exact Or.inl h
      · exact Or.inr h
  funext t
  rw [v_eq_cnt hU, hc t, h7, h7]
  have e1 : ∀ t, (((c t).toNat : ℕ) : ℝ) = (c t : ℝ) := fun t ↦ by
    exact_mod_cast Int.toNat_of_nonneg (h3 t).le
  rw [e1, e1]

end HomogeneousCompactTwoInvariantMeasures
