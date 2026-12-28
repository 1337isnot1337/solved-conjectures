import Conjectures.IntersectingFamilyDegree.Profile
import Conjectures.IntersectingFamilyDegree.Limits

/-!
# Large counterexamples are close to a star

A sequence of counterexamples with `k → ∞` and `n` at most a constant multiple of `k` has, in the
limit, a point whose degree is almost the degree of the centre of a full star.
-/

open Finset
open scoped InnerProductSpace

namespace IntersectingFamilyDegree

variable {α : Type*} [DecidableEq α] [Fintype α]

/-! ### The part of degree at most one -/

lemma normSq_sub_proj_one {k : ℕ} (hk : 1 ≤ k) (φ : SliceFun α k) :
    ⟪φ - (level α k 1).starProjection φ, φ - (level α k 1).starProjection φ⟫_ℝ
      = ⟪φ, φ⟫_ℝ - wt φ 0 - wt φ 1 := by
  have h1 := (filtration (U := level α k) (disj_symmetric k) (e := eig (Fintype.card α) k)
    (fun i hi => level_le_succ hi) (fun u hu => disj_level_zero hu)
    (fun i hi u hu => disj_level_succ hi hu) φ 1 hk).1
  rw [sum_range_succ, sum_range_one, ← wt, ← wt] at h1
  have h2 := Submodule.sub_starProjection_mem_orthogonal (K := level α k 1) φ
  rw [Submodule.mem_orthogonal'] at h2
  have h3 := h2 _ (Submodule.starProjection_apply_mem (level α k 1) φ)
  rw [inner_sub_left] at h3
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h1]
  rw [h1] at h3
  linarith [real_inner_comm φ ((level α k 1).starProjection φ)]

lemma wt_le {k : ℕ} (hk : 1 ≤ k) (φ : SliceFun α k) : wt φ 0 + wt φ 1 ≤ ⟪φ, φ⟫_ℝ := by
  have h1 := normSq_sub_proj_one hk φ
  have h2 : 0 ≤ ⟪φ - (level α k 1).starProjection φ, φ - (level α k 1).starProjection φ⟫_ℝ :=
    real_inner_self_nonneg
  linarith

lemma normSq_diff_le_four {k : ℕ} (i j : α) (φ : SliceFun α k) :
    ⟪diff i j φ, diff i j φ⟫_ℝ ≤ 4 * ⟪φ, φ⟫_ℝ := by
  have h1 : ⟪swapFun i j φ, swapFun i j φ⟫_ℝ = ⟪φ, φ⟫_ℝ := by rw [inner_swapFun, swapFun_swapFun]
  have h2 : 0 ≤ ⟪φ + swapFun i j φ, φ + swapFun i j φ⟫_ℝ := real_inner_self_nonneg
  rw [diff, inner_sub_left, inner_sub_right, inner_sub_right, h1]
  rw [inner_add_left, inner_add_right, inner_add_right, h1] at h2
  linarith

/-- The differences of the part of degree at most one, at a set with `z` and without `i`. -/
lemma diff_proj_one {k : ℕ} (hk : 2 ≤ k) (hn : k < Fintype.card α) (φ : SliceFun α k) {z i : α}
    (hzi : z ≠ i) (K : {K : Finset α // #K = k}) (hz : z ∈ K.1) (hi : i ∉ K.1) :
    diff z i ((level α k 1).starProjection φ) K = coeffOne φ z - coeffOne φ i := by
  have e : (level α k 1).starProjection φ
      = (⟪mono k ∅, φ⟫_ℝ / (Fintype.card α).choose k) • mono k (∅ : Finset α)
        + ∑ j, coeffOne φ j • mono k {j} := by
    rw [← comp_zero hn.le, ← comp_one hk hn, comp, comp]; abel
  rw [e, diff, PiLp.sub_apply, swapFun_apply, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply,
    PiLp.smul_apply, mono_apply, mono_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply]
  simp only [empty_subset, ite_true, PiLp.smul_apply, mono_apply, singleton_subset_iff,
    smul_eq_mul]
  rw [add_sub_add_left_eq_sub, ← sum_sub_distrib,
    ← sum_subset (subset_univ {z, i}), sum_pair hzi]
  · have m1 : z ∉ (swapSet z i K).1 := by rw [mem_swapSet, Equiv.swap_apply_left]; exact hi
    have m2 : i ∈ (swapSet z i K).1 := by rw [mem_swapSet, Equiv.swap_apply_right]; exact hz
    simp [hz, hi, m1, m2]; ring
  · intro j _ hj
    rw [mem_insert, mem_singleton, not_or] at hj
    have : j ∈ (swapSet z i K).1 ↔ j ∈ K.1 := by
      rw [mem_swapSet, Equiv.swap_apply_of_ne_of_ne hj.1 hj.2]
    simp [this]

namespace Sized

variable {F : Finset (Finset α)} {k : ℕ} (h : Sized F k)

include h

omit [DecidableEq α] in
/-- The sets that contain one point and avoid another. -/
lemma choose_avoid : ((Fintype.card α - 2).choose (k - 1) : ℝ)
    = (Fintype.card α).choose k * (k / Fintype.card α)
      * ((Fintype.card α - k) / (Fintype.card α - 1)) := by
  have e1 := Nat.choose_succ_succ' (Fintype.card α - 2) (k - 2)
  have h1 := h.two_le
  have h2 := h.lt
  have a3 := h.n1_pos
  rw [show Fintype.card α - 2 + 1 = Fintype.card α - 1 by omega,
    show k - 2 + 1 = k - 1 by omega] at e1
  have e2 : ((Fintype.card α - 1).choose (k - 1) : ℝ)
      = (Fintype.card α - 2).choose (k - 2) + (Fintype.card α - 2).choose (k - 1) := by
    exact_mod_cast e1
  rw [h.N2_eq, h.N1_eq] at e2
  have e3 : ((Fintype.card α : ℝ) - k) / (Fintype.card α - 1)
      = 1 - (k - 1) / (Fintype.card α - 1) := by field_simp; ring
  rw [e3]; linarith

/-- The value of the first component. -/
lemma first_le : k / Fintype.card α * ((Fintype.card α - 1) / (Fintype.card α - k))
    * ∑ i, exc F k i ^ 2 ≤ prob F k * (1 - prob F k) := by
  have h1 := wt_le (by have := h.two_le; omega : 1 ≤ k) (ind k F)
  rw [h.wt_zero, h.wt_one, h.inner_self] at h1
  refine le_of_mul_le_mul_right ?_ h.N_pos
  linarith

/-- If the family is close to its part of degree at most one, the difference of two coefficients is
close to `-1`, `0` or `1`. -/
lemma exists_near {z i : α} (hzi : z ≠ i) : ∃ θ : ℝ, (θ = -1 ∨ θ = 0 ∨ θ = 1) ∧
    ((Fintype.card α - 1) / (Fintype.card α - k) * (exc F k z - exc F k i) - θ) ^ 2
        * (k / Fintype.card α * (1 - k / Fintype.card α))
      ≤ 4 * (prob F k * (1 - prob F k)
        - k / Fintype.card α * ((Fintype.card α - 1) / (Fintype.card α - k))
          * ∑ i, exc F k i ^ 2) := by
  have a1 := h.N_pos; have a2 := h.n_pos; have a3 := h.n1_pos; have a4 := h.nk_pos
  have hk1 : 1 ≤ k := by have := h.two_le; omega
  obtain ⟨y, hy⟩ : ∃ y, y = (Fintype.card α - 1) / (Fintype.card α - k)
    * (exc F k z - exc F k i) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ind k F - (level α k 1).starProjection (ind k F) := ⟨_, rfl⟩
  have hRn := normSq_sub_proj_one hk1 (ind k F)
  rw [← hR, h.wt_zero, h.wt_one, h.inner_self] at hRn
  have hd := normSq_diff_le_four z i R
  rw [hRn] at hd
  obtain ⟨C, hC⟩ : ∃ C, C = univ.filter fun K : {K : Finset α // #K = k} => z ∈ K.1 ∧ i ∉ K.1 :=
    ⟨_, rfl⟩
  have hCc : (#C : ℝ) = (Fintype.card α - 2).choose (k - 1) := by
    have e1 : #C = #((powersetCard k (univ.erase i)).filter fun K => {z} ⊆ K) := by
      refine card_bij (fun K _ => K.1) ?_ ?_ ?_
      · intro K hK
        rw [hC, mem_filter] at hK
        rw [mem_filter, mem_powersetCard, singleton_subset_iff]
        exact ⟨⟨subset_erase.2 ⟨subset_univ _, hK.2.2⟩, K.2⟩, hK.2.1⟩
      · intro K _ K' _ he; exact Subtype.ext he
      · intro K hK
        rw [mem_filter, mem_powersetCard, singleton_subset_iff] at hK
        refine ⟨⟨K, hK.1.2⟩, ?_, rfl⟩
        rw [hC, mem_filter]
        exact ⟨mem_univ _, hK.2, fun hh => notMem_erase _ _ (hK.1.1 hh)⟩
    rw [e1, card_supersets (singleton_subset_iff.2 (mem_erase.2 ⟨hzi, mem_univ _⟩)) k
      (by rw [card_singleton]; exact hk1), card_erase_of_mem (mem_univ _), card_univ,
      card_singleton]
    rfl
  have hCpos : (0 : ℝ) < #C := by
    rw [hCc, h.choose_avoid]
    have := h.k_pos
    positivity
  have hval : ∀ K ∈ C, diff z i R K = diff z i (ind k F) K - y := by
    intro K hK
    rw [hC, mem_filter] at hK
    have e1 : diff z i R = diff z i (ind k F)
        - diff z i ((level α k 1).starProjection (ind k F)) := by
      rw [hR]; simp only [diff, map_sub]; abel
    rw [e1, PiLp.sub_apply, diff_proj_one h.two_le h.lt _ hzi K hK.2.1 hK.2.2, h.coeffOne_ind,
      h.coeffOne_ind, hy]
    ring
  have hsum : ∑ K ∈ C, (diff z i (ind k F) K - y) ^ 2 ≤ ⟪diff z i R, diff z i R⟫_ℝ := by
    rw [inner_eq, ← sum_congr rfl (f := fun K => diff z i R K ^ 2) fun K hK => by rw [hval K hK]]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ C) fun _ _ _ => sq_nonneg _).trans ?_
    exact le_of_eq (sum_congr rfl fun K _ => sq _)
  have hne : C.Nonempty := card_pos.1 (by exact_mod_cast hCpos)
  obtain ⟨K, hK, hKmin⟩ := exists_min_image C (fun K => (diff z i (ind k F) K - y) ^ 2) hne
  have hmin : (#C : ℝ) * (diff z i (ind k F) K - y) ^ 2
      ≤ ∑ K ∈ C, (diff z i (ind k F) K - y) ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hKmin
  refine ⟨diff z i (ind k F) K, ?_, ?_⟩
  · rw [diff, PiLp.sub_apply, swapFun_apply, ind_apply, ind_apply]
    split_ifs <;> simp
  · rw [← hy]
    have h1 := (hmin.trans hsum).trans hd
    rw [hCc, h.choose_avoid] at h1
    have h2 : (1 : ℝ) - k / Fintype.card α
        ≤ (Fintype.card α - k) / (Fintype.card α - 1) := by
      rw [one_sub_div a2.ne']
      exact div_le_div_of_nonneg_left a4.le a3 (by linarith)
    refine le_of_mul_le_mul_left ?_ a1
    have h3 : 0 ≤ (Fintype.card α).choose k * (k / Fintype.card α : ℝ)
        * (y - diff z i (ind k F) K) ^ 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    have h5 : (y - diff z i (ind k F) K) ^ 2 = (diff z i (ind k F) K - y) ^ 2 := by ring
    rw [h5] at h4 ⊢
    linarith

/-- The parameters of a family satisfy the inequalities of `LargeData`. -/
lemma exists_largeData (hI : (F : Set (Finset α)).Intersecting) {D ε : ℝ} (hD0 : 0 ≤ D)
    (hD : ((Fintype.card α - 1).choose (k - 1) - #F : ℝ) * Fintype.card α
      ≤ D * (Fintype.card α - 1).choose (k - 1)) {i c : ℕ} (hi : i + 1 + 2 * k ≤ Fintype.card α)
    (hc : Fintype.card α ≤ c * k) (hk : 4 ≤ k) {z : α} (hz : ∀ j, exc F k j ≤ exc F k z)
    (hε : ε < 1 - prob F k - exc F k z) :
    ∃ n k p u W S θ y, LargeData c D ε i n k p u W S θ y := by
  have a1 := h.N_pos; have a2 := h.n_pos; have a3 := h.n1_pos; have a4 := h.nk_pos
  have a5 := h.k_pos
  have hnR : (i : ℝ) + 1 + 2 * k ≤ Fintype.card α := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hmu : ∀ j, -((D + 2) / Fintype.card α) ≤ exc F k j := fun j =>
    (h.le_exc hI (by omega) hD0 hD j).1
  have hpg := (h.le_exc hI (by omega) hD0 hD z).2
  have hpl := h.prob_le hI (by omega)
  have hsum := h.sum_exc
  have hne : (univ : Finset α).Nonempty := ⟨z, mem_univ z⟩
  obtain ⟨j, -, hj⟩ := exists_min_image univ (exc F k) hne
  have hj0 : exc F k j ≤ 0 := by
    by_contra hh
    push Not at hh
    exact (sum_pos (fun x hx => hh.trans_le (hj x hx)) hne).ne' hsum
  have hz0 : 0 ≤ exc F k z := by
    by_contra hh
    push Not at hh
    exact (sum_neg (fun x _ => (hz x).trans_lt hh) hne).ne hsum
  have hfl := h.first_le
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card α := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (D + 2) / n := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, exc F k i ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ sum_nonneg fun _ _ => sq_nonneg _
  have hμ0 : 0 ≤ μ := by rw [hμ, hn]; positivity
  have hnμ : n * μ = D + 2 := by
    rw [hμ]; exact mul_div_cancel₀ _ (hn ▸ a2.ne')
  have hSle : S ≤ exc F k z * (D + 2) + (D + 2) ^ 2 / n := by
    have h1 : ∀ x ∈ (univ : Finset α), exc F k x ^ 2
        ≤ exc F k z * exc F k x + (exc F k z * μ + μ ^ 2) := by
      intro x _
      have b1 := hz x
      have b2 := hmu x
      rw [← hn, ← hμ] at b2
      rcases le_or_gt 0 (exc F k x) with b3 | b3
      · have := mul_le_mul_of_nonneg_right b1 b3
        have := mul_nonneg hz0 hμ0
        nlinarith
      · have := mul_nonneg hz0 (by linarith : 0 ≤ exc F k x + μ)
        nlinarith
    have h2 := sum_le_sum h1
    rw [sum_add_distrib, ← mul_sum, hsum, sum_const, card_univ, nsmul_eq_mul, ← hS, ← hn] at h2
    have h3 : n * (exc F k z * μ + μ ^ 2) = exc F k z * (n * μ) + (n * μ) ^ 2 / n := by
      rw [← hn] at a2; field_simp
    rw [h3, hnμ] at h2
    linarith
  -- the comparison with the values `-1, 0, 1`
  have hθ : ∃ θ y : ℝ, (θ = -1 ∨ θ = 0 ∨ θ = 1) ∧ (y - θ) ^ 2 * (k / n * (1 - k / n))
        ≤ 4 * (prob F k * (1 - prob F k) - k / n * ((n - 1) / (n - k)) * S) ∧
      |y - (n - 1) / (n - k) * exc F k z| ≤ 2 * ((D + 2) / n) := by
    by_cases hzj : z = j
    · refine ⟨0, 0, Or.inr (Or.inl rfl), ?_, ?_⟩
      · rw [hn, hS]; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_mul]; linarith
      · have : exc F k z = 0 := le_antisymm (hzj ▸ hj0) hz0
        rw [this, mul_zero, sub_zero, abs_zero, ← hμ]; linarith
    · obtain ⟨θ, h1, h2⟩ := h.exists_near hzj
      refine ⟨θ, _, h1, by rw [hn, hS]; exact h2, ?_⟩
      have b2 := hmu j
      rw [← hn, ← hμ] at b2
      rw [← hn]
      have e : (n - 1) / (n - k) * (exc F k z - exc F k j) - (n - 1) / (n - k) * exc F k z
          = (n - 1) / (n - k) * (- exc F k j) := by ring
      rw [← hn] at a3 a4 hnR
      have hr : (n - 1) / (n - k) ≤ 2 := by
        rw [div_le_iff₀ a4]; linarith
      have hr0 : 0 ≤ (n - 1) / (n - k) := div_nonneg a3.le a4.le
      rw [e, abs_of_nonneg (mul_nonneg hr0 (by linarith)), ← hμ]
      exact mul_le_mul hr (by linarith) (by linarith) (by norm_num)
  obtain ⟨θ, y, hθ1, hθ2, hθ3⟩ := hθ
  refine ⟨n, k, prob F k, exc F k z, k / n * ((n - 1) / (n - k)) * S, S, θ, y, ?_⟩
  -- the spectral bound
  have hsp := h.spectral_one' hI hk (by omega) h.wt_one
  rw [← hS] at hsp
  rw [← hn] at hsp hfl hpl hpg a2 a3 a4 hnR
  rw [← hS] at hfl
  have hW : prob F k * (1 - prob F k) - k / n * ((n - 1) / (n - k)) * S ≤ D / (n - 2 * k) := by
    obtain ⟨E, hE⟩ : ∃ E, E = prob F k * (1 - prob F k) - k / n * ((n - 1) / (n - k)) * S :=
      ⟨_, rfl⟩
    have hE0 : 0 ≤ E := by linarith
    rw [← hE]
    have hm : 0 < n - 2 * k := by linarith
    have l1 := lam_succ (n := Fintype.card α) (k := k) (j := 0) (by omega) (by omega)
    have l2 := lam_succ (n := Fintype.card α) (k := k) (j := 1) (by omega) (by omega)
    have l3 := lam_antitone (n := Fintype.card α) (k := k) (i := 2) (j := 3) (by omega) (by omega)
      (by omega)
    rw [lam_zero (by omega), ← hn] at l1
    rw [← hn] at l2
    norm_num at l1 l2
    obtain ⟨x₁, hx1⟩ : ∃ x, x = lam (Fintype.card α) k 1 := ⟨_, rfl⟩
    obtain ⟨x₂, hx2⟩ : ∃ x, x = lam (Fintype.card α) k 2 := ⟨_, rfl⟩
    obtain ⟨x₃, hx3⟩ : ∃ x, x = lam (Fintype.card α) k 3 := ⟨_, rfl⟩
    rw [← hx1] at l1 l2 hsp
    rw [← hx2] at l2 l3
    rw [← hx3] at l3 hsp
    have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have hx1p : 0 < x₁ := by
      refine pos_of_mul_pos_left ?_ a4.le; rw [l1]; exact a5
    -- `(x₁ - x₃) E ≤ x₁ p - p² (1 + x₁) ... `
    have g1 : (x₁ - x₃) * E ≤ prob F k * (x₁ * (1 - prob F k) - prob F k) := by
      rw [hE]; linarith
    have g2 : (x₁ - x₂) * (n - k - 1) = x₁ * (n - 2 * k) := by linarith
    have hp0 := prob_nonneg F k
    have hp1 : prob F k ≤ 1 := hpl.trans ((div_le_one a2).2 (by linarith))
    have g3 : x₁ * (1 - prob F k) - prob F k ≤ x₁ * (D / n) := by
      refine le_of_mul_le_mul_right ?_ a4
      have e1 : (x₁ * (1 - prob F k) - prob F k) * (n - k) = k - prob F k * n := by
        linear_combination (1 - prob F k) * l1
      have e2 : x₁ * (D / n) * (n - k) = k * (D / n) := by linear_combination (D / n) * l1
      rw [e1, e2]
      have := mul_le_mul_of_nonneg_right hpg a2.le
      have e3 : k / n * (1 - D / n) * n = k - k * (D / n) := by field_simp
      rw [e3] at this
      linarith
    have g4 : (x₁ - x₂) * E ≤ x₁ * (D / n) := by
      have b1 : (x₁ - x₂) * E ≤ (x₁ - x₃) * E := mul_le_mul_of_nonneg_right (by linarith) hE0
      have b2 : prob F k * (x₁ * (1 - prob F k) - prob F k) ≤ prob F k * (x₁ * (D / n)) :=
        mul_le_mul_of_nonneg_left g3 hp0
      have b3 : prob F k * (x₁ * (D / n)) ≤ 1 * (x₁ * (D / n)) :=
        mul_le_mul_of_nonneg_right hp1 (by positivity)
      linarith
    rw [le_div_iff₀ hm]
    refine le_of_mul_le_mul_left ?_ hx1p
    have hnk1 : 0 ≤ n - k - 1 := by linarith
    calc x₁ * (E * (n - 2 * k)) = ((x₁ - x₂) * E) * (n - k - 1) := by
          linear_combination (-E) * g2
      _ ≤ x₁ * (D / n) * (n - k - 1) := mul_le_mul_of_nonneg_right g4 hnk1
      _ = x₁ * (D * ((n - k - 1) / n)) := by ring
      _ ≤ x₁ * (D * 1) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hD0) hx1p.le
          rw [div_le_one a2]; linarith
      _ = x₁ * D := by rw [mul_one]
  have hcR : n ≤ c * k := by rw [hn]; exact_mod_cast hc
  exact
    { n_ge := by linarith
      m_ge := by linarith
      a_ge := by
        have hc0 : (0 : ℝ) < c := by
          refine pos_of_mul_pos_left ?_ a5.le; linarith
        rw [div_le_div_iff₀ hc0 a2]; linarith
      p_le := hpl
      p_ge := hpg
      u_nonneg := hz0
      u_lt := hε
      W_nonneg := by
        have := div_nonneg a3.le a4.le
        positivity
      W_le := hfl
      W_eq := rfl
      W_ge := hW
      S_le := hSle
      θ_eq := hθ1
      θ_near := hθ2
      y_near := hθ3 }

set_option maxHeartbeats 800000 in
-- one long record of inequalities
/-- The parameters of a family satisfy the inequalities of `SmallData`. -/
lemma exists_smallData (hI : (F : Set (Finset α)).Intersecting) {D ε : ℝ} (hD0 : 0 ≤ D)
    (hD : ((Fintype.card α - 1).choose (k - 1) - #F : ℝ) * Fintype.card α
      ≤ D * (Fintype.card α - 1).choose (k - 1)) {i m : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k)
    (hn : Fintype.card α = 2 * k + m) (hk : i + 676 ≤ k) {z : α}
    (hz : ∀ j, exc F k j ≤ exc F k z) (hε : ε < 1 - prob F k - exc F k z)
    {T : Finset α} (hT : ∀ j, j ∈ T ↔ (Fintype.card α - 2).choose (k - 2) < degree F j)
    (hTk : k ≤ #T)
    (hcov : 2 * m * (cov F T k - 1 / ((i : ℝ) + 1))
      ≤ (k + m) * (1 - #T / Fintype.card α) * (1 - 2 * dens univ F k)) :
    ∃ k p u S W₃ V t x₁ x₂ x₃ x₄,
      SmallData m D (hyperConst 3 m) ε i k p u S W₃ V t x₁ x₂ x₃ x₄ := by
  have a1 := h.N_pos; have a2 := h.n_pos; have a3 := h.n1_pos; have a4 := h.nk_pos
  have a5 := h.k_pos
  have hnR : (Fintype.card α : ℝ) = 2 * k + m := by exact_mod_cast hn
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hkR : (i : ℝ) + 676 ≤ k := by exact_mod_cast hk
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmkR : (m : ℝ) ≤ k := by exact_mod_cast hmk
  have hmu : ∀ j, -((D + 2) / Fintype.card α) ≤ exc F k j := fun j =>
    (h.le_exc hI (by omega) hD0 hD j).1
  have hpg := (h.le_exc hI (by omega) hD0 hD z).2
  have hpl := h.prob_le hI (by omega)
  have hsum := h.sum_exc
  have hne : (univ : Finset α).Nonempty := ⟨z, mem_univ z⟩
  have hz0 : 0 ≤ exc F k z := by
    by_contra hh
    push Not at hh
    exact (sum_neg (fun x _ => (hz x).trans_lt hh) hne).ne hsum
  have hfl := h.first_le
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, exc F k i ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨n, hnd⟩ : ∃ n : ℝ, n = Fintype.card α := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (D + 2) / n := ⟨_, rfl⟩
  have hμ0 : 0 ≤ μ := by rw [hμ, hnd]; positivity
  have hnμ : n * μ = D + 2 := by
    rw [hμ]; exact mul_div_cancel₀ _ (hnd ▸ a2.ne')
  obtain ⟨l, hl⟩ : ∃ l, l = (k - 1) / (n - 1) - prob F k := ⟨_, rfl⟩
  have hTl : ∀ j, j ∈ T ↔ l < exc F k j := by
    intro j
    have e1 : (degree F j : ℝ) = _ := h.degree_eq j
    have e2 := h.N2_eq
    have e3 := h.N1_pos
    rw [hT, ← Nat.cast_lt (α := ℝ), e1, e2, mul_comm, mul_lt_mul_iff_left₀ e3, hl, hnd,
      sub_lt_iff_lt_add]
  have hSle : S ≤ exc F k z * (∑ j ∈ T, exc F k j - #T * l) + (D + 2) * (μ + |l|) := by
    have h1 : S = ∑ j, exc F k j * (exc F k j - l) := by
      have : ∀ j, exc F k j * (exc F k j - l) = exc F k j ^ 2 - exc F k j * l := fun j => by ring
      rw [sum_congr rfl fun j _ => this j, sum_sub_distrib, ← sum_mul, hsum, hS]; ring
    have h2 : ∑ j ∈ T, exc F k j * (exc F k j - l)
        ≤ exc F k z * (∑ j ∈ T, exc F k j - #T * l) := by
      rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, mul_sum]
      exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hz j)
        (sub_nonneg.2 ((hTl j).1 hj).le)
    have h3 : ∑ j ∈ univ \ T, exc F k j * (exc F k j - l) ≤ (D + 2) * (μ + |l|) := by
      have h4 : ∀ j ∈ univ \ T, exc F k j * (exc F k j - l) ≤ μ * (μ + |l|) := by
        intro j hj
        have b1 : exc F k j ≤ l := not_lt.1 fun hh => (mem_sdiff.1 hj).2 ((hTl j).2 hh)
        have b2 := hmu j
        rw [← hnd, ← hμ] at b2
        have b3 := abs_nonneg l
        rcases le_or_gt 0 (exc F k j) with b4 | b4
        · exact (mul_nonpos_of_nonneg_of_nonpos b4 (by linarith)).trans (by positivity)
        · have b5 := le_abs_self l
          calc exc F k j * (exc F k j - l) = (- exc F k j) * (l - exc F k j) := by ring
            _ ≤ μ * (μ + |l|) := mul_le_mul (by linarith) (by linarith) (by linarith) hμ0
      refine (sum_le_sum h4).trans ?_
      rw [sum_const, nsmul_eq_mul, ← hnμ, mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [hnd]; exact_mod_cast card_le_univ _
    rw [h1, ← sum_sdiff (subset_univ T)]
    linarith
  have hVge : #T * l ≤ ∑ j ∈ T, exc F k j := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun j hj => ((hTl j).1 hj).le
  have ha : (k : ℝ) / n ≤ 1 / 2 := by
    rw [hnd, div_le_div_iff₀ a2 (by norm_num), hnR]; linarith
  have hn2k : k / n * n = k := div_mul_cancel₀ _ (hnd ▸ a2.ne')
  have hp1 : (1 - 2 * prob F k) * n ≤ m + D := by
    have a2' := a2
    rw [← hnd] at hpg a2'
    have h1 := mul_le_mul_of_nonneg_right hpg a2'.le
    have e3 : k / n * (1 - D / n) * n = k - k / n * D := by field_simp
    rw [e3] at h1
    have h2 := mul_le_mul_of_nonneg_right ha hD0
    rw [hnd] at h1 h2 ⊢
    linarith
  have hJ0 : 0 ≤ (1 - 2 * prob F k) + exc F k z := by
    rw [← hnd] at hpl; linarith
  obtain ⟨W₃, hW₃⟩ : ∃ W₃, W₃ = wt (ind k F) 3 / (Fintype.card α).choose k := ⟨_, rfl⟩
  have hW₃e : wt (ind k F) 3 = W₃ * (Fintype.card α).choose k := by
    rw [hW₃, div_mul_cancel₀ _ a1.ne']
  have hthird := third_component hn le_rfl (by omega) (by omega) (by omega) h.sub hI
    (D := m + D) (J := (1 - 2 * prob F k) + exc F k z)
    (by rw [h.dens_eq, ← hnd]; exact hp1) hJ0 fun j => by
      refine (h.jumpsAt_le hI (by omega) j).trans (mul_le_mul_of_nonneg_right ?_ a1.le)
      rw [← hnd]
      have b1 := hz j
      have b0 : 0 ≤ (k : ℝ) / n := by rw [hnd]; positivity
      have b2 := mul_le_mul_of_nonneg_left b1 b0
      have b3 := mul_le_mul_of_nonneg_right ha hz0
      linarith
  rw [hW₃e] at hthird
  have hlam : ∀ j : ℕ, j < k → lam (Fintype.card α) k (j + 1)
      = lam (Fintype.card α) k j * ((k - j) / (k + m - j)) := by
    intro j hj
    have l1 := lam_succ (n := Fintype.card α) (k := k) (j := j) (by omega) hj
    have hjR : (j : ℝ) < k := by exact_mod_cast hj
    have e : (Fintype.card α : ℝ) - k - j = k + m - j := by rw [hnR]; ring
    rw [e] at l1
    rw [mul_div_assoc', eq_div_iff (by linarith), l1]
  have hsp1 := h.spectral_one' hI (by omega) (by omega) h.wt_one
  have hsp3 := h.spectral_three' hI (by omega) (by omega) h.wt_one hW₃e
  rw [← hS] at hsp1 hsp3 hfl
  rw [h.cov_eq_exc, h.dens_eq] at hcov
  have hnk : (2 * k + m - k : ℝ) = k + m := by ring
  rw [hnd] at hμ
  rw [hnd, hnR] at hl
  rw [hnR] at hsp1 hsp3 hfl hcov hpl hpg hμ
  rw [hnk] at hsp1 hsp3 hfl
  refine ⟨k, prob F k, exc F k z, S, W₃, ∑ j ∈ T, exc F k j, #T, lam (Fintype.card α) k 1,
    lam (Fintype.card α) k 2, lam (Fintype.card α) k 3, lam (Fintype.card α) k 4, ?_⟩
  exact
    { k_ge := by linarith
      p_le := hpl
      p_ge := hpg
      u_nonneg := hz0
      u_lt := hε
      sq_le := by
        rw [hS]
        exact single_le_sum (f := fun j => exc F k j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ z)
      S_bd := by
        have b1 : (1 : ℝ) / 4 ≤ k / (2 * k + m) * ((2 * k + m - 1) / (k + m)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith
        have b2 := mul_le_mul_of_nonneg_right b1 hS0
        nlinarith [sq_nonneg (prob F k - 1 / 2)]
      W₃_nonneg := by rw [hW₃]; exact div_nonneg (wt_nonneg _ _) a1.le
      W₃_le := le_of_mul_le_mul_right hthird a1
      t_ge := by exact_mod_cast hTk
      t_le := by rw [← hnR]; exact_mod_cast card_le_univ T
      V_ge := by rw [← hl]; exact hVge
      V_le := hcov
      S_le := by rw [← hl, ← hμ]; exact hSle
      x₁_eq := by
        rw [hlam 0 (by omega), lam_zero (by omega)]; simp
      x₂_eq := by rw [hlam 1 (by omega)]; push_cast; rfl
      x₃_eq := by rw [hlam 2 (by omega)]; push_cast; rfl
      x₄_eq := by rw [hlam 3 (by omega)]; push_cast; rfl
      spec_one := hsp1
      spec_three := hsp3 }

end Sized

/-- The degree of some point is at least `1 - ε` times the degree of the centre of a full star. -/
def Close (F : Finset (Finset α)) (k : ℕ) (ε : ℝ) : Prop :=
  ∃ z, ((Fintype.card α - 1).choose (k - 1) - degree F z : ℝ)
    ≤ ε * (Fintype.card α - 1).choose (k - 1)

lemma lt_of_not_close {F : Finset (Finset α)} {k : ℕ} {ε : ℝ} (h : Sized F k)
    (hc : ¬ Close F k ε) (z : α) : ε < 1 - prob F k - exc F k z := by
  by_contra hh
  push Not at hh
  refine hc ⟨z, ?_⟩
  rw [h.degree_eq]
  have := mul_le_mul_of_nonneg_right hh h.N1_pos.le
  linarith

/-- **Stability.** Large counterexamples with `n ≤ ck` are close to a star. -/
theorem stability (c : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ k₀ : ℕ, ∀ {α : Type} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {T : Finset α} {k : ℕ}, k₀ ≤ k → 2 * k + 2 ≤ Fintype.card α →
    Fintype.card α ≤ c * k → Counterexample F T k → Close F k ε := by
  obtain ⟨D, hD0, kD, hdef⟩ := Counterexample.deficit c
  -- a large difference `n - 2k`
  have hlarge : ∃ M : ℕ, ∀ {α : Type} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
      {T : Finset α} {k : ℕ}, kD + 4 ≤ k → M + 1 + 2 * k ≤ Fintype.card α →
      Fintype.card α ≤ c * k → Counterexample F T k → Close F k ε := by
    by_contra hh
    push Not at hh
    have hdata : ∀ i : ℕ, ∃ n k p u W S θ y, LargeData c D ε i n k p u W S θ y := by
      intro i
      obtain ⟨α, _, _, F, T, k, hk, hn, hnc, hce, hcl⟩ := hh (i + 1)
      have hs : Sized F k := ⟨hce.sized, by omega, by omega⟩
      have hne : (univ : Finset α).Nonempty := card_pos.1 (by rw [card_univ]; omega)
      obtain ⟨z, -, hz⟩ := exists_max_image univ (exc F k) hne
      exact hs.exists_largeData hce.inter hD0.le (hdef (by omega) (by omega) hnc hce) (by omega) hnc
        (by omega) (fun j => hz j (mem_univ j)) (lt_of_not_close hs hcl z)
    choose n k p u W S θ y hd using hdata
    have hc0 : (0 : ℝ) < c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · exfalso
        obtain ⟨α, _, _, F, T, k, hk, hn, hnc, -⟩ := hh 0
        rw [h0] at hnc; omega
      · exact_mod_cast h0
    exact large_absurd hc0 hD0.le hε n k p u W S θ y hd
  obtain ⟨M, hM⟩ := hlarge
  -- a fixed difference
  have hsmall : ∀ m : ℕ, ∃ K : ℕ, 2 ≤ m → ∀ {α : Type} [DecidableEq α] [Fintype α]
      {F : Finset (Finset α)} {T : Finset α} {k : ℕ}, K ≤ k → Fintype.card α = 2 * k + m →
      Fintype.card α ≤ c * k → Counterexample F T k → Close F k ε := by
    intro m
    by_cases hm : 2 ≤ m
    swap
    · exact ⟨0, fun h => absurd h hm⟩
    by_contra hh
    push Not at hh
    choose K hK using fun i : ℕ => cov_bound m (m + D) (1 / ((i : ℝ) + 1)) (by positivity)
    have hdata : ∀ i : ℕ, ∃ k p u S W₃ V t x₁ x₂ x₃ x₄,
        SmallData m D (hyperConst 3 m) ε i k p u S W₃ V t x₁ x₂ x₃ x₄ := by
      intro i
      obtain ⟨-, α, _, _, F, T, k, hk, hn, hnc, hce, hcl⟩ := hh (i + 676 + m + kD + K i)
      have hs : Sized F k := ⟨hce.sized, by omega, by omega⟩
      have hne : (univ : Finset α).Nonempty := card_pos.1 (by rw [card_univ]; omega)
      obtain ⟨z, -, hz⟩ := exists_max_image univ (exc F k) hne
      have hd := hdef (by omega) (by omega) hnc hce
      obtain ⟨T', hT'⟩ : ∃ T' : Finset α, ∀ j, j ∈ T' ↔
          (Fintype.card α - 2).choose (k - 2) < degree F j := 
        ⟨univ.filter fun j => (Fintype.card α - 2).choose (k - 2) < degree F j, fun j => by simp⟩
      have hTT : T ⊆ T' := fun j hj => (hT' j).2 (hce.large j hj)
      have hTk : k ≤ #T' := by
        have := card_le_card hTT
        rw [hce.card_T] at this; omega
      refine hs.exists_smallData hce.inter hD0.le hd hm (by omega) hn (by omega)
        (fun j => hz j (mem_univ j)) (lt_of_not_close hs hcl z) hT' hTk ?_
      refine hK i T' (by omega) le_rfl hn hce.inter ?_
      have hpg := (hs.le_exc hce.inter (by omega) hD0.le hd z).2
      have a2 := hs.n_pos
      have a5 := hs.k_pos
      have hnR : (Fintype.card α : ℝ) = 2 * k + m := by exact_mod_cast hn
      have h1 := mul_le_mul_of_nonneg_right hpg a2.le
      have e3 : (k : ℝ) / Fintype.card α * (1 - D / Fintype.card α) * Fintype.card α
          = k - k / Fintype.card α * D := by field_simp
      have ha : (k : ℝ) / Fintype.card α ≤ 1 / 2 := by
        rw [div_le_div_iff₀ a2 (by norm_num), hnR]
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      have h2 := mul_le_mul_of_nonneg_right ha hD0.le
      rw [e3] at h1
      rw [hs.dens_eq]
      linarith
    choose k p u S W₃ V t x₁ x₂ x₃ x₄ hd using hdata
    exact small_absurd (by exact_mod_cast hm) hD0.le (hyperConst_pos _ _).le hε
      k p u S W₃ V t x₁ x₂ x₃ x₄ hd
  choose K hK using hsmall
  refine ⟨kD + 4 + ∑ m ∈ range (M + 1), K m, ?_⟩
  intro α _ _ F T k hk hn hnc hce
  by_cases hm : M + 1 + 2 * k ≤ Fintype.card α
  · exact hM (by omega) hm hnc hce
  · have h1 : K (Fintype.card α - 2 * k) ≤ ∑ m ∈ range (M + 1), K m :=
      single_le_sum (f := K) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
    exact hK (Fintype.card α - 2 * k) (by omega) (by omega) (by omega) hnc hce

end IntersectingFamilyDegree
