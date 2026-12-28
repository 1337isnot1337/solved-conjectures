import Mathlib.Combinatorics.SetFamily.Intersecting
import Conjectures.IntersectingFamilyDegree.Slice

/-!
# The components of low degree

Display (3) of the written proof, and display (4) with an additional term for the component of
degree three.
-/

open Finset
open scoped InnerProductSpace

namespace IntersectingFamilyDegree

variable {α : Type*} [DecidableEq α] [Fintype α]

lemma inner_mono_left {k : ℕ} (S : Finset α) (φ : SliceFun α k) :
    ⟪mono k S, φ⟫_ℝ = ∑ K, if S ⊆ K.1 then φ K else 0 := by
  rw [inner_eq]
  exact sum_congr rfl fun K _ => by simp

lemma sum_inner_singleton {k : ℕ} (φ : SliceFun α k) :
    ∑ i, ⟪mono k {i}, φ⟫_ℝ = k * ⟪mono k ∅, φ⟫_ℝ := by
  simp_rw [inner_mono_left, singleton_subset_iff, empty_subset, ite_true]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun K _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have : univ.filter (fun i => i ∈ K.1) = K.1 := by ext; simp
  rw [this, K.2]

/-- The inner products of the monomials of degree one. -/
lemma inner_mono_singleton {k : ℕ} (hk : 2 ≤ k) (i j : α) :
    ⟪mono k {i}, mono k {j}⟫_ℝ = ((Fintype.card α - 2).choose (k - 2) : ℝ)
      + if i = j then ((Fintype.card α - 1).choose (k - 1) : ℝ)
          - (Fintype.card α - 2).choose (k - 2) else 0 := by
  by_cases h : i = j
  · subst h
    rw [inner_mono _ _ (by simp; omega)]
    simp
  · have hc : #({i} ∪ {j} : Finset α) = 2 := by
      rw [← insert_eq, card_pair h]
    rw [inner_mono _ _ (by omega), hc]
    simp [h]

lemma inner_sum_mono {k : ℕ} (hk : 2 ≤ k) (c : α → ℝ) (hc : ∑ i, c i = 0) (j : α) :
    ⟪mono k {j}, ∑ i, c i • mono k {i}⟫_ℝ
      = c j * (((Fintype.card α - 1).choose (k - 1) : ℝ) - (Fintype.card α - 2).choose (k - 2)) := by
  rw [inner_sum]
  simp_rw [inner_smul_right, inner_mono_singleton hk, mul_add]
  rw [sum_add_distrib, ← sum_mul, hc, zero_mul, zero_add]
  simp

/-- The component of degree zero. -/
lemma comp_zero {k : ℕ} (hk : k ≤ Fintype.card α) (φ : SliceFun α k) :
    comp (level α k) φ 0
      = (⟪mono k ∅, φ⟫_ℝ / (Fintype.card α).choose k) • mono k (∅ : Finset α) := by
  have hN : ((Fintype.card α).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hk).ne'
  change (level α k 0).starProjection φ = _
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · exact Submodule.smul_mem _ _ (mono_mem_level card_empty)
  · rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨S, hS, rfl⟩ := hu
      have hS' : S = ∅ := card_eq_zero.1 hS
      subst hS'
      rw [inner_sub_right, inner_smul_right, inner_mono _ _ (by simp)]
      simp only [union_idempotent, card_empty, Nat.sub_zero]
      rw [div_mul_cancel₀ _ hN, sub_self]
    | zero => simp
    | add u v _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul c u _ h => rw [inner_smul_left, h, mul_zero]

lemma normSq_comp_zero {k : ℕ} (hk : k ≤ Fintype.card α) (φ : SliceFun α k) :
    ⟪comp (level α k) φ 0, comp (level α k) φ 0⟫_ℝ
      = ⟪mono k ∅, φ⟫_ℝ ^ 2 / (Fintype.card α).choose k := by
  have hN : ((Fintype.card α).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hk).ne'
  rw [comp_zero hk, inner_smul_left, inner_smul_right, inner_mono _ _ (by simp)]
  simp only [union_idempotent, card_empty, Nat.sub_zero, RCLike.conj_to_real]
  field_simp

/-- `N₁ > N₂` for the two consecutive star counts, with the exact ratio. -/
lemma star_ratio {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    ((n - 2).choose (k - 2) : ℝ) * (n - 1) = (n - 1).choose (k - 1) * (k - 1) := by
  have := Nat.add_one_mul_choose_eq (n - 2) (k - 2)
  rw [show n - 2 + 1 = n - 1 by omega, show k - 2 + 1 = k - 1 by omega] at this
  have e1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have e2 : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [← e1, ← e2, mul_comm]; exact_mod_cast this

lemma star_ratio' {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    (n.choose k : ℝ) * k = (n - 1).choose (k - 1) * n := by
  have := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  rw [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] at this
  rw [mul_comm ((n - 1).choose (k - 1) : ℝ)]
  exact_mod_cast this.symm

/-- The coefficients of the component of degree one. -/
noncomputable def coeffOne {k : ℕ} (φ : SliceFun α k) (i : α) : ℝ :=
  (⟪mono k {i}, φ⟫_ℝ
      - ⟪mono k ∅, φ⟫_ℝ / (Fintype.card α).choose k * (Fintype.card α - 1).choose (k - 1))
    / ((Fintype.card α - 1).choose (k - 1) - (Fintype.card α - 2).choose (k - 2))

lemma star_diff_pos {n k : ℕ} (hk : 2 ≤ k) (hn : k < n) :
    (0 : ℝ) < (n - 1).choose (k - 1) - (n - 2).choose (k - 2) := by
  have h := star_ratio hk hn.le
  have h1 : (0 : ℝ) < (n - 1).choose (k - 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have h2 : (k : ℝ) < n := by exact_mod_cast hn
  have h3 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h4 : ((n - 2).choose (k - 2) : ℝ) * (n - 1) < (n - 1).choose (k - 1) * (n - 1) := by
    rw [h]; exact mul_lt_mul_of_pos_left (by linarith) h1
  have := lt_of_mul_lt_mul_right h4 (by linarith)
  linarith

lemma sum_coeffOne {k : ℕ} (hk : 2 ≤ k) (hn : k < Fintype.card α) (φ : SliceFun α k) :
    ∑ i, coeffOne φ i = 0 := by
  have hN : ((Fintype.card α).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hn.le).ne'
  simp_rw [coeffOne]
  rw [← sum_div, sum_sub_distrib, sum_inner_singleton, sum_const, card_univ, nsmul_eq_mul]
  have h := star_ratio' (n := Fintype.card α) (by omega : 1 ≤ k) hn.le
  rw [div_eq_zero_iff]
  left
  field_simp
  linear_combination ⟪mono k ∅, φ⟫_ℝ * h

/-- The component of degree one. -/
lemma comp_one {k : ℕ} (hk : 2 ≤ k) (hn : k < Fintype.card α) (φ : SliceFun α k) :
    comp (level α k) φ 1 = ∑ i, coeffOne φ i • mono k {i} := by
  have hd := star_diff_pos hk hn
  have hs := sum_coeffOne hk hn φ
  have hmem : ∑ i, coeffOne φ i • mono k ({i} : Finset α) ∈ level α k 1 :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mono_mem_level (card_singleton i))
  have h0 : comp (level α k) φ 0 ∈ level α k 1 :=
    level_mono (by omega) (by omega) (Submodule.starProjection_apply_mem _ _)
  have key : (level α k 1).starProjection φ
      = comp (level α k) φ 0 + ∑ i, coeffOne φ i • mono k ({i} : Finset α) := by
    refine Submodule.eq_starProjection_of_mem_orthogonal (Submodule.add_mem _ h0 hmem) ?_
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨S, hS, rfl⟩ := hu
      obtain ⟨j, rfl⟩ := card_eq_one.1 hS
      rw [inner_sub_right, inner_add_right, inner_sum_mono hk _ hs, comp_zero hn.le,
        inner_smul_right, inner_mono _ _ (by simp; omega)]
      simp only [union_empty, card_singleton]
      rw [coeffOne, div_mul_cancel₀ _ hd.ne']
      ring
    | zero => simp
    | add u v _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul c u _ h => rw [inner_smul_left, h, mul_zero]
  change (level α k 1).starProjection φ - comp (level α k) φ 0 = _
  rw [key, add_sub_cancel_left]

lemma normSq_comp_one {k : ℕ} (hk : 2 ≤ k) (hn : k < Fintype.card α) (φ : SliceFun α k) :
    ⟪comp (level α k) φ 1, comp (level α k) φ 1⟫_ℝ
      = (((Fintype.card α - 1).choose (k - 1) : ℝ) - (Fintype.card α - 2).choose (k - 2))
          * ∑ i, coeffOne φ i ^ 2 := by
  rw [comp_one hk hn, sum_inner]
  simp_rw [inner_smul_left, inner_sum_mono hk _ (sum_coeffOne hk hn φ)]
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by simp; ring

/-! ### The eigenvalues -/

lemma lam_nonneg (n k j : ℕ) : 0 ≤ lam n k j := by rw [lam]; positivity

lemma lam_zero {n k : ℕ} (h : 2 * k ≤ n) : lam n k 0 = 1 := by
  rw [lam, Nat.sub_zero, Nat.sub_zero, div_self]
  exact_mod_cast (Nat.choose_pos (by omega)).ne'

lemma lam_succ {n k j : ℕ} (h : 2 * k ≤ n) (hj : j < k) :
    lam n k (j + 1) * (n - k - j) = lam n k j * (k - j) := by
  have h1 := Nat.add_one_mul_choose_eq (n - k - (j + 1)) (k - (j + 1))
  rw [show n - k - (j + 1) + 1 = n - k - j by omega, show k - (j + 1) + 1 = k - j by omega] at h1
  have e1 : ((n - k - j : ℕ) : ℝ) = n - k - j := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have e2 : ((k - j : ℕ) : ℝ) = k - j := by rw [Nat.cast_sub (by omega)]
  have h2 : ((n - k - j : ℕ) : ℝ) * (n - k - (j + 1)).choose (k - (j + 1))
      = (n - k - j).choose (k - j) * ((k - j : ℕ) : ℝ) := by exact_mod_cast h1
  rw [e1, e2] at h2
  rw [lam, lam, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm, h2]

lemma lam_succ_le {n k j : ℕ} (h : 2 * k ≤ n) (hj : j < k) : lam n k (j + 1) ≤ lam n k j := by
  have h1 := lam_succ h hj
  have h2 : (2 : ℝ) * k ≤ n := by exact_mod_cast h
  have h3 : (j : ℝ) < k := by exact_mod_cast hj
  refine le_of_mul_le_mul_right ?_ (by linarith : (0 : ℝ) < n - k - j)
  rw [h1]
  exact mul_le_mul_of_nonneg_left (by linarith) (lam_nonneg _ _ _)

lemma lam_antitone {n k i j : ℕ} (h : 2 * k ≤ n) (hij : i ≤ j) (hj : j ≤ k) :
    lam n k j ≤ lam n k i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (lam_succ_le h (by omega)).trans (ih (by omega))

lemma neg_lam_le_eig (n k j : ℕ) : -lam n k j ≤ eig n k j := by
  have := lam_nonneg n k j
  rw [eig]
  rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> linarith

/-- The norm of the square of a component. -/
noncomputable def wt {k : ℕ} (φ : SliceFun α k) (i : ℕ) : ℝ :=
  ⟪comp (level α k) φ i, comp (level α k) φ i⟫_ℝ

lemma wt_nonneg {k : ℕ} (φ : SliceFun α k) (i : ℕ) : 0 ≤ wt φ i := real_inner_self_nonneg

/-- The spectral inequality with the components of degree zero, one and three separated. -/
theorem spectral_three {k : ℕ} (hk : 4 ≤ k) (hn : 2 * k ≤ Fintype.card α) (φ : SliceFun α k)
    (h0 : ⟪φ, disj α k φ⟫_ℝ = 0) :
    wt φ 0 - lam (Fintype.card α) k 1 * wt φ 1 - lam (Fintype.card α) k 3 * wt φ 3
      - lam (Fintype.card α) k 4 * (⟪φ, φ⟫_ℝ - wt φ 0 - wt φ 1 - wt φ 3) ≤ 0 := by
  obtain ⟨h1, h2⟩ := disj_quadratic φ
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 4 := ⟨k - 4, by omega⟩
  rw [h0] at h2
  rw [h1]
  have hsplit : ∀ g : ℕ → ℝ, ∑ i ∈ range (l + 4 + 1), g i
      = ∑ i ∈ range (l + 1), g (i + 1 + 1 + 1 + 1) + g 3 + g 2 + g 1 + g 0 := by
    intro g
    rw [show l + 4 + 1 = (l + 1) + 1 + 1 + 1 + 1 by omega, sum_range_succ', sum_range_succ',
      sum_range_succ', sum_range_succ']
  rw [hsplit] at h2 ⊢
  change 0 = ∑ i ∈ range (l + 1), eig _ _ (i + 1 + 1 + 1 + 1) * wt φ (i + 1 + 1 + 1 + 1)
    + eig _ _ 3 * wt φ 3 + eig _ _ 2 * wt φ 2 + eig _ _ 1 * wt φ 1 + eig _ _ 0 * wt φ 0 at h2
  change _ - _ - _ - _ * (∑ i ∈ range (l + 1), wt φ (i + 1 + 1 + 1 + 1)
    + wt φ 3 + wt φ 2 + wt φ 1 + wt φ 0 - _ - _ - _) ≤ 0
  have h3 : -lam (Fintype.card α) (l + 4) 4 * ∑ i ∈ range (l + 1), wt φ (i + 1 + 1 + 1 + 1)
      ≤ ∑ i ∈ range (l + 1), eig (Fintype.card α) (l + 4) (i + 1 + 1 + 1 + 1)
          * wt φ (i + 1 + 1 + 1 + 1) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (wt_nonneg _ _)
    refine le_trans ?_ (neg_lam_le_eig _ _ _)
    exact neg_le_neg (lam_antitone hn (by omega) (by have := mem_range.1 hi; omega))
  have e0 : eig (Fintype.card α) (l + 4) 0 = 1 := by rw [eig, lam_zero hn]; norm_num
  have e1 : eig (Fintype.card α) (l + 4) 1 = -lam (Fintype.card α) (l + 4) 1 := by
    rw [eig]; norm_num
  have e2 : eig (Fintype.card α) (l + 4) 2 = lam (Fintype.card α) (l + 4) 2 := by
    rw [eig]; norm_num
  have e3 : eig (Fintype.card α) (l + 4) 3 = -lam (Fintype.card α) (l + 4) 3 := by
    rw [eig]; norm_num
  rw [e0, e1, e2, e3] at h2
  have p1 := mul_nonneg (lam_nonneg (Fintype.card α) (l + 4) 2) (wt_nonneg φ 2)
  have p2 := mul_nonneg (lam_nonneg (Fintype.card α) (l + 4) 4) (wt_nonneg φ 2)
  linarith

/-- Display (4), before dividing by the number of `k`-sets. -/
theorem spectral_one {k : ℕ} (hk : 4 ≤ k) (hn : 2 * k ≤ Fintype.card α) (φ : SliceFun α k)
    (h0 : ⟪φ, disj α k φ⟫_ℝ = 0) :
    wt φ 0 - lam (Fintype.card α) k 1 * wt φ 1
      - lam (Fintype.card α) k 3 * (⟪φ, φ⟫_ℝ - wt φ 0 - wt φ 1) ≤ 0 := by
  have h := spectral_three hk hn φ h0
  have h1 : 0 ≤ ⟪φ, φ⟫_ℝ - wt φ 0 - wt φ 1 - wt φ 3 := by
    rw [(disj_quadratic φ).1]
    have : ∑ i ∈ ({0, 1, 3} : Finset ℕ), wt φ i ≤ ∑ i ∈ range (k + 1), wt φ i := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => wt_nonneg _ _
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rw [mem_range]; omega
    rw [sum_insert (by simp), sum_insert (by simp), sum_singleton] at this
    change 0 ≤ ∑ i ∈ range (k + 1), wt φ i - _ - _ - _
    linarith
  have h2 := mul_le_mul_of_nonneg_right (lam_succ_le hn (by omega : 3 < k)) h1
  linarith

/-! ### The indicator of a family -/

/-- The indicator function of a family on the `k`-sets. -/
noncomputable def ind (k : ℕ) (F : Finset (Finset α)) : SliceFun α k :=
  WithLp.toLp 2 fun K => if K.1 ∈ F then 1 else 0

@[simp] lemma ind_apply {k : ℕ} (F : Finset (Finset α)) (K : {K : Finset α // #K = k}) :
    ind k F K = if K.1 ∈ F then 1 else 0 := rfl

lemma inner_mono_ind {k : ℕ} {F : Finset (Finset α)} (hF : F ⊆ powersetCard k univ)
    (S : Finset α) : ⟪mono k S, ind k F⟫_ℝ = #(F.filter (fun K => S ⊆ K)) := by
  rw [inner_mono_left]
  simp only [ind_apply]
  rw [sum_slice (k := k) (fun K => if S ⊆ K then (if K ∈ F then (1 : ℝ) else 0) else 0),
    card_filter]
  push_cast
  rw [← sum_subset hF]
  · exact sum_congr rfl fun K hK => by simp [hK]
  · intro K _ hK
    simp [hK]

lemma inner_ind_self {k : ℕ} {F : Finset (Finset α)} (hF : F ⊆ powersetCard k univ) :
    ⟪ind k F, ind k F⟫_ℝ = #F := by
  have h := inner_mono_ind hF ∅
  simp only [empty_subset, filter_true] at h
  rw [← h, inner_eq, inner_eq]
  exact sum_congr rfl fun K _ => by simp

lemma inner_ind_disj {k : ℕ} {F : Finset (Finset α)} (hF : (F : Set (Finset α)).Intersecting) :
    ⟪ind k F, disj α k (ind k F)⟫_ℝ = 0 := by
  rw [inner_eq]
  refine sum_eq_zero fun K _ => ?_
  rw [ind_apply]
  split_ifs with hK
  · rw [one_mul, disj_apply, div_eq_zero_iff]
    left
    refine sum_eq_zero fun L _ => ?_
    split_ifs with hd
    · rw [ind_apply, ite_eq_right]
      exact fun hL => hF (mem_coe.2 hK) (mem_coe.2 hL) hd
    · rfl
  · rw [zero_mul]

end IntersectingFamilyDegree
