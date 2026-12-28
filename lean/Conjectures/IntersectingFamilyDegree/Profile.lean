import Conjectures.IntersectingFamilyDegree.Influence
import Conjectures.IntersectingFamilyDegree.Deficit

/-!
# Normalized degrees of an intersecting family

The density of a family, the excess of the normalized degree of a point over the density, and the
inequalities between them that hold for each large family.
-/

open Finset
open scoped InnerProductSpace

namespace IntersectingFamilyDegree

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The density of a family of `k`-sets. -/
noncomputable def prob (F : Finset (Finset α)) (k : ℕ) : ℝ := #F / (Fintype.card α).choose k

/-- The excess of the normalized degree of a point over the density. -/
noncomputable def exc (F : Finset (Finset α)) (k : ℕ) (i : α) : ℝ :=
  degree F i / (Fintype.card α - 1).choose (k - 1) - prob F k

/-- The numerical conditions on the parameters and the family. -/
structure Sized (F : Finset (Finset α)) (k : ℕ) : Prop where
  sub : F ⊆ powersetCard k univ
  two_le : 2 ≤ k
  lt : k < Fintype.card α

omit [DecidableEq α] in
lemma prob_nonneg (F : Finset (Finset α)) (k : ℕ) : 0 ≤ prob F k := by rw [prob]; positivity

namespace Sized

variable {F : Finset (Finset α)} {k : ℕ} (h : Sized F k)

include h

omit [DecidableEq α] in
lemma N_pos : (0 : ℝ) < (Fintype.card α).choose k := by exact_mod_cast Nat.choose_pos h.lt.le

omit [DecidableEq α] in
lemma N1_pos : (0 : ℝ) < (Fintype.card α - 1).choose (k - 1) := by
  have := h.lt
  exact_mod_cast Nat.choose_pos (by omega)

omit [DecidableEq α] in
lemma k_pos : (0 : ℝ) < k := by have := h.two_le; exact_mod_cast (by omega : 0 < k)

omit [DecidableEq α] in
lemma n_pos : (0 : ℝ) < Fintype.card α := h.k_pos.trans (by exact_mod_cast h.lt)

omit [DecidableEq α] in
lemma nk_pos : (0 : ℝ) < Fintype.card α - k := sub_pos.2 (by exact_mod_cast h.lt)

omit [DecidableEq α] in
lemma n1_pos : (0 : ℝ) < Fintype.card α - 1 := by
  have h1 := h.two_le
  have h2 := h.lt
  have : (1 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 1 < Fintype.card α)
  linarith

omit [DecidableEq α] in
lemma N1_eq : ((Fintype.card α - 1).choose (k - 1) : ℝ)
    = (Fintype.card α).choose k * (k / Fintype.card α) := by
  have := star_ratio' (n := Fintype.card α) (by have := h.two_le; omega : 1 ≤ k) h.lt.le
  have hn := h.n_pos
  field_simp
  linarith

omit [DecidableEq α] in
lemma card_eq : (#F : ℝ) = prob F k * (Fintype.card α).choose k := by
  rw [prob, div_mul_cancel₀ _ h.N_pos.ne']

lemma degree_eq (i : α) :
    (degree F i : ℝ) = (exc F k i + prob F k) * (Fintype.card α - 1).choose (k - 1) := by
  rw [exc, sub_add_cancel, div_mul_cancel₀ _ h.N1_pos.ne']

omit [DecidableEq α] in
lemma N2_eq : ((Fintype.card α - 2).choose (k - 2) : ℝ)
    = (Fintype.card α - 1).choose (k - 1) * ((k - 1) / (Fintype.card α - 1)) := by
  have := star_ratio (n := Fintype.card α) h.two_le h.lt.le
  have hn := h.n1_pos
  field_simp
  linarith

lemma sum_exc : ∑ i, exc F k i = 0 := by
  have h1 : ∑ i, (degree F i : ℝ) = k * #F := by
    have : ∑ i, degree F i = k * #F := by
      rw [sum_degree, sum_congr rfl (g := fun _ => k), sum_const, smul_eq_mul, mul_comm]
      intro K hK; rw [univ_inter]; exact (mem_powersetCard.1 (h.sub hK)).2
    exact_mod_cast this
  simp_rw [exc]
  rw [sum_sub_distrib, ← sum_div, h1, sum_const, card_univ, nsmul_eq_mul, h.card_eq, h.N1_eq]
  have a1 := h.N_pos; have a2 := h.k_pos; have a3 := h.n_pos
  field_simp
  ring

lemma coeffOne_ind (i : α) :
    coeffOne (ind k F) i = (Fintype.card α - 1) / (Fintype.card α - k) * exc F k i := by
  have e1 : ⟪mono k {i}, ind k F⟫_ℝ = degree F i := by
    rw [inner_mono_ind h.sub, degree]; simp only [singleton_subset_iff]
  have e2 : ⟪mono k ∅, ind k F⟫_ℝ = #F := by
    rw [inner_mono_ind h.sub]; simp
  rw [coeffOne, e1, e2, h.N2_eq, h.degree_eq, ← prob]
  have a1 := h.N1_pos; have a2 := h.nk_pos; have a3 := h.n1_pos
  have : ((Fintype.card α - 1).choose (k - 1) : ℝ)
      - (Fintype.card α - 1).choose (k - 1) * ((k - 1) / (Fintype.card α - 1))
      = (Fintype.card α - 1).choose (k - 1) * ((Fintype.card α - k) / (Fintype.card α - 1)) := by
    field_simp; ring
  rw [this]
  field_simp
  ring

lemma wt_zero : wt (ind k F) 0 = prob F k ^ 2 * (Fintype.card α).choose k := by
  rw [wt, normSq_comp_zero h.lt.le, inner_mono_ind h.sub]
  simp only [empty_subset, filter_true]
  rw [h.card_eq]
  have := h.N_pos
  field_simp

lemma wt_one : wt (ind k F) 1 = (k / Fintype.card α * ((Fintype.card α - 1) / (Fintype.card α - k))
    * ∑ i, exc F k i ^ 2) * (Fintype.card α).choose k := by
  rw [wt, normSq_comp_one h.two_le h.lt]
  simp_rw [h.coeffOne_ind, mul_pow]
  rw [← mul_sum, h.N2_eq, h.N1_eq]
  have a1 := h.n_pos; have a2 := h.nk_pos; have a3 := h.n1_pos
  field_simp
  ring

lemma inner_self : ⟪ind k F, ind k F⟫_ℝ = prob F k * (Fintype.card α).choose k := by
  rw [inner_ind_self h.sub, h.card_eq]

lemma up_eq : up univ F k = F := by
  rw [up_self fun K hK => (mem_powersetCard.1 (h.sub hK)).2, filter_eq_self]
  exact fun K _ => subset_univ K

lemma dens_eq : dens univ F k = prob F k := by rw [dens, h.up_eq, card_univ, prob]

lemma cov_eq_exc (T : Finset α) : cov F T k = k / Fintype.card α * ∑ i ∈ T, exc F k i := by
  have e1 : devSum F T k = ∑ i ∈ T, (degree F i : ℝ) - #F * (#T * k / Fintype.card α) := by
    have : ∑ i ∈ T, (degree F i : ℝ) = ∑ K ∈ F, (#(T ∩ K) : ℝ) := by exact_mod_cast sum_degree F T
    rw [devSum, h.up_eq, this, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    exact sum_congr rfl fun K hK => by rw [dev, (mem_powersetCard.1 (h.sub hK)).2]
  have e2 : ∑ i ∈ T, (degree F i : ℝ)
      = (∑ i ∈ T, exc F k i + #T * prob F k) * (Fintype.card α - 1).choose (k - 1) := by
    rw [sum_congr rfl fun i _ => h.degree_eq i, ← sum_mul, sum_add_distrib, sum_const,
      nsmul_eq_mul]
  rw [cov_eq, e1, e2, h.N1_eq, h.card_eq]
  have a1 := h.N_pos; have a2 := h.n_pos
  field_simp
  ring

lemma prob_le (hI : (F : Set (Finset α)).Intersecting) (hn : 2 * k ≤ Fintype.card α) :
    prob F k ≤ k / Fintype.card α := by
  have h1 := ekr h.sub hI (by rwa [card_univ])
  rw [card_univ] at h1
  have h2 : (#F : ℝ) ≤ (Fintype.card α - 1).choose (k - 1) := by exact_mod_cast h1
  rw [h.card_eq, h.N1_eq, mul_comm] at h2
  exact le_of_mul_le_mul_left h2 h.N_pos

/-- The members that avoid a point, in normalized form. -/
lemma avoid_eq (i : α) : ((#F - degree F i : ℕ) : ℝ)
    = (prob F k * (1 - k / Fintype.card α) - k / Fintype.card α * exc F k i)
      * (Fintype.card α).choose k := by
  rw [Nat.cast_sub (degree_le_card F i), h.card_eq, h.degree_eq, h.N1_eq]; ring

/-- Degrees are not much smaller than average, by the Erdős-Ko-Rado theorem after deletion of a
point. -/
lemma le_exc (hI : (F : Set (Finset α)).Intersecting) (hn : 2 * k + 1 ≤ Fintype.card α) {D : ℝ}
    (hD0 : 0 ≤ D) (hD : ((Fintype.card α - 1).choose (k - 1) - #F : ℝ) * Fintype.card α
      ≤ D * (Fintype.card α - 1).choose (k - 1)) (i : α) :
    -((D + 2) / Fintype.card α) ≤ exc F k i ∧
      k / Fintype.card α * (1 - D / Fintype.card α) ≤ prob F k := by
  have a1 := h.N_pos; have a2 := h.n_pos; have a3 := h.n1_pos; have a4 := h.nk_pos
  have a5 := h.k_pos
  obtain ⟨n, hnd⟩ : ∃ n : ℝ, n = Fintype.card α := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (Fintype.card α).choose k := ⟨_, rfl⟩
  have hp : k / Fintype.card α * (1 - D / Fintype.card α) ≤ prob F k := by
    rw [h.card_eq, h.N1_eq, ← hN, ← hnd] at hD
    rw [← hN] at a1
    rw [← hnd] at a2 ⊢
    refine le_of_mul_le_mul_right ?_ (mul_pos a1 a2)
    have : k / n * (1 - D / n) * (N * n) = (N * (k / n)) * n - D * (N * (k / n)) := by
      field_simp
    rw [this]; linarith
  refine ⟨?_, hp⟩
  have hsub : F.filter (fun K => i ∉ K) ⊆ powersetCard k (univ.erase i) := by
    intro K hK
    rw [mem_filter] at hK
    exact mem_powersetCard.2 ⟨subset_erase.2 ⟨subset_univ _, hK.2⟩,
      (mem_powersetCard.1 (h.sub hK.1)).2⟩
  have hc : #((univ : Finset α).erase i) = Fintype.card α - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
  have h1 := ekr hsub (hI.mono (by exact_mod_cast filter_subset _ _)) (by rw [hc]; omega)
  rw [card_filter_notMem, hc, show Fintype.card α - 1 - 1 = Fintype.card α - 2 by omega] at h1
  have h2 : ((#F - degree F i : ℕ) : ℝ) ≤ (Fintype.card α - 2).choose (k - 1) := by
    exact_mod_cast h1
  have h3 : ((Fintype.card α - 2).choose (k - 1) : ℝ)
      = (Fintype.card α).choose k * (k / Fintype.card α)
        * ((Fintype.card α - k) / (Fintype.card α - 1)) := by
    have e1 := Nat.choose_succ_succ' (Fintype.card α - 2) (k - 2)
    have := h.two_le
    rw [show Fintype.card α - 2 + 1 = Fintype.card α - 1 by omega,
      show k - 2 + 1 = k - 1 by omega] at e1
    have e2 : ((Fintype.card α - 1).choose (k - 1) : ℝ)
        = (Fintype.card α - 2).choose (k - 2) + (Fintype.card α - 2).choose (k - 1) := by
      exact_mod_cast e1
    rw [h.N2_eq, h.N1_eq] at e2
    have e3 : ((Fintype.card α : ℝ) - k) / (Fintype.card α - 1)
        = 1 - (k - 1) / (Fintype.card α - 1) := by field_simp; ring
    rw [e3]; linarith
  rw [h.avoid_eq, h3, ← hN, ← hnd] at h2
  rw [← hN] at a1
  rw [← hnd] at a2 a3 a4 hp ⊢
  have h4 : prob F k * (1 - k / n) - k / n * exc F k i ≤ k / n * ((n - k) / (n - 1)) := by
    refine le_of_mul_le_mul_right ?_ a1; linarith
  have hk1 : (0 : ℝ) < k / n := by positivity
  have hk2 : 0 ≤ 1 - k / n := by
    rw [sub_nonneg, div_le_one a2]; linarith
  have h5 := mul_le_mul_of_nonneg_right hp hk2
  have h6 : (1 - D / n) * (1 - k / n) - (n - k) / (n - 1) ≤ exc F k i := by
    refine le_of_mul_le_mul_left ?_ hk1
    calc _ = k / n * (1 - D / n) * (1 - k / n) - k / n * ((n - k) / (n - 1)) := by ring
      _ ≤ _ := by linarith
  refine le_trans ?_ h6
  have h7 : (n - k) / (n - 1) ≤ (1 - k / n) + 2 / n := by
    have e : (1 - k / n) + 2 / n = (n - k + 2) / n := by field_simp
    rw [e, div_le_div_iff₀ a3 a2]
    have : (2 : ℝ) ≤ n := by
      rw [hnd]; exact_mod_cast (by have := h.two_le; omega : 2 ≤ Fintype.card α)
    nlinarith
  have h8 : D / n * (1 - k / n) ≤ D / n := by
    refine mul_le_of_le_one_right (by positivity) ?_; linarith
  have h9 : (D + 2) / n = D / n + 2 / n := by ring
  rw [h9]
  linarith

/-- The jumps at a point in normalized form. -/
lemma jumpsAt_le (hI : (F : Set (Finset α)).Intersecting) (hn : 2 * k + 1 ≤ Fintype.card α)
    (i : α) : (#(jumpsAt k F i) : ℝ)
      ≤ ((1 - 2 * prob F k) + 2 * (k / Fintype.card α) * exc F k i) * (Fintype.card α).choose k := by
  have h1 := card_jumpsAt_le h.sub hI hn i
  have h2 : (#(jumpsAt k F i) : ℝ) + 2 * ((#F - degree F i : ℕ) : ℝ)
      ≤ (Fintype.card α - 1).choose k := by exact_mod_cast h1
  have h3 : ((Fintype.card α - 1).choose k : ℝ)
      = (Fintype.card α).choose k * (1 - k / Fintype.card α) := by
    have e1 := Nat.choose_succ_succ' (Fintype.card α - 1) (k - 1)
    have := h.two_le
    rw [show Fintype.card α - 1 + 1 = Fintype.card α by omega,
      show k - 1 + 1 = k by omega] at e1
    have e2 : ((Fintype.card α).choose k : ℝ)
        = (Fintype.card α - 1).choose (k - 1) + (Fintype.card α - 1).choose k := by
      exact_mod_cast e1
    rw [h.N1_eq] at e2
    linarith
  rw [h.avoid_eq, h3] at h2
  have hp := h.prob_le hI (by omega)
  have hk : (k : ℝ) / Fintype.card α ≤ 1 / 2 := by
    rw [div_le_div_iff₀ h.n_pos (by norm_num)]
    have : ((2 * k + 1 : ℕ) : ℝ) ≤ Fintype.card α := by exact_mod_cast hn
    push_cast at this; linarith
  have hk0 : 0 ≤ (k : ℝ) / Fintype.card α := by positivity
  have h4 : 0 ≤ (k : ℝ) / Fintype.card α * (1 - 2 * prob F k) := mul_nonneg hk0 (by linarith)
  have h5 := mul_nonneg h4 h.N_pos.le
  linarith

/-- The spectral inequality for the components of degree one and at least two. -/
lemma spectral_one' (hI : (F : Set (Finset α)).Intersecting) (hk : 4 ≤ k)
    (hn : 2 * k ≤ Fintype.card α) {W : ℝ}
    (hW : wt (ind k F) 1 = W * (Fintype.card α).choose k) :
    prob F k ^ 2 - lam (Fintype.card α) k 1 * W
      - lam (Fintype.card α) k 3 * (prob F k - prob F k ^ 2 - W) ≤ 0 := by
  have h1 := spectral_one hk hn (ind k F) (inner_ind_disj hI)
  rw [h.wt_zero, hW, h.inner_self] at h1
  refine le_of_mul_le_mul_right ?_ h.N_pos
  rw [zero_mul]
  refine le_trans (le_of_eq ?_) h1
  ring

/-- The spectral inequality with the component of degree three separated. -/
lemma spectral_three' (hI : (F : Set (Finset α)).Intersecting) (hk : 4 ≤ k)
    (hn : 2 * k ≤ Fintype.card α) {W W₃ : ℝ}
    (hW : wt (ind k F) 1 = W * (Fintype.card α).choose k)
    (hW₃ : wt (ind k F) 3 = W₃ * (Fintype.card α).choose k) :
    prob F k ^ 2 - lam (Fintype.card α) k 1 * W - lam (Fintype.card α) k 3 * W₃
      - lam (Fintype.card α) k 4 * (prob F k - prob F k ^ 2 - W - W₃) ≤ 0 := by
  have h1 := spectral_three hk hn (ind k F) (inner_ind_disj hI)
  rw [h.wt_zero, hW, hW₃, h.inner_self] at h1
  refine le_of_mul_le_mul_right ?_ h.N_pos
  rw [zero_mul]
  refine le_trans (le_of_eq ?_) h1
  ring

end Sized

end IntersectingFamilyDegree
