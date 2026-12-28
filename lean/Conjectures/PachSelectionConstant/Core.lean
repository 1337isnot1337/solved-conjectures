import Conjectures.PachSelectionConstant.Cells
import Conjectures.PachSelectionConstant.Cyclic
import Conjectures.PachSelectionConstant.Position

/-!
# The common positive combination

This file contains Sections 3 to 5 of the written proof: the stable level (`exists_stable_level`),
the heavy cells and the reference transversal, Claims 5 and 6 for the coordinates in the reference
basis, and the linear system that shows that one vector is a positive combination of every
transversal of the chosen cells (`exists_common_combination`).
-/

namespace PachSelectionConstant

open Matrix Finset

variable {D n : ℕ}

/-- The matrix whose rows are the vectors of the transversal `g`. -/
def trans (z : Fin D → Fin n → Fin D → ℝ) (g : Fin D → Fin n) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i => z i (g i)

/-- The loss `e^(-D) / (8 D²)` allowed at one level. -/
noncomputable def loss (D : ℕ) : ℝ := Real.exp (-D) / (8 * (D : ℝ) ^ 2)

theorem loss_pos (hD : 2 ≤ D) : 0 < loss D := by
  have : (0 : ℝ) < D := by positivity
  unfold loss; positivity

theorem card_avoid (S : Fin D → Finset (Fin n)) (i : Fin D) :
    (((univ : Finset (Fin D → Fin n)).filter fun g => g i ∉ S i).card : ℝ) * n =
      ((n : ℝ) - (S i).card) * (n : ℝ) ^ D := by
  have hD : 0 < D := i.pos
  have h1 : ((univ : Finset (Fin D → Fin n)).filter fun g => g i ∉ S i) =
      Fintype.piFinset (Function.update (fun _ => univ) i (S i)ᶜ) := by
    ext g
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h j
      by_cases hj : j = i
      · subst hj; simpa using h
      · simp [hj]
    · intro h
      simpa using h i
  have h2 : ((S i)ᶜ.card : ℝ) = (n : ℝ) - (S i).card := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ (S i))]
  rw [h1, Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  have h3 : ∀ j ∈ univ.erase i,
      ((Function.update (fun _ => univ) i (S i)ᶜ : Fin D → Finset (Fin n)) j).card = n := by
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_erase hj)]; simp
  rw [prod_congr rfl h3, prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  push_cast
  rw [h2, mul_assoc, ← pow_succ, Nat.sub_add_cancel hD]

/-- **The stable level.**  There are a level `l < 4 D` and large subfamilies `S i` such that all
transversals of `S` have determinant at most `M`, and all families of the next level have a
transversal with determinant at least `(5 / 6) M`. -/
theorem exists_stable_level (hD : 2 ≤ D) (hn : 0 < n) (z : Fin D → Fin n → Fin D → ℝ)
    (h1 : ∀ g, |(trans z g).det| ≤ 1)
    (h2 : Real.exp (-D) * (n : ℝ) ^ D ≤ ∑ g, (trans z g).det ^ 2) :
    ∃ (l : ℕ) (M : ℝ) (S : Fin D → Finset (Fin n)), 0 < M ∧
      (∀ i, (1 - l * loss D) * n ≤ (S i).card) ∧
      (∀ g, (∀ i, g i ∈ S i) → |(trans z g).det| ≤ M) ∧
      ∀ S' : Fin D → Finset (Fin n), (∀ i, (1 - (l + 1 : ℕ) * loss D) * n ≤ (S' i).card) →
        ∃ g, (∀ i, g i ∈ S' i) ∧ 5 / 6 * M ≤ |(trans z g).det| := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hD' : (0 : ℝ) < D := by positivity
  by_contra hcon
  push Not at hcon
  have key : ∀ l : ℕ, ∃ S : Fin D → Finset (Fin n), (∀ i, (1 - l * loss D) * n ≤ (S i).card) ∧
      ∀ g, (∀ i, g i ∈ S i) → |(trans z g).det| ≤ (5 / 6) ^ l := by
    intro l
    induction l with
    | zero => exact ⟨fun _ => univ, by simp, fun g _ => by simpa using h1 g⟩
    | succ l ih =>
      obtain ⟨S, hS, hSg⟩ := ih
      obtain ⟨S', hS', hSg'⟩ := hcon l _ S (by positivity) hS hSg
      exact ⟨S', hS', fun g hg => by rw [pow_succ']; exact (hSg' g hg).le⟩
  obtain ⟨S, hS, hSg⟩ := key (4 * D)
  have h3 : ∀ g, (trans z g).det ^ 2 ≤ ((5 / 6 : ℝ) ^ (4 * D)) ^ 2 +
      ∑ i, if g i ∉ S i then (1 : ℝ) else 0 := by
    intro g
    by_cases hg : ∀ i, g i ∈ S i
    · have : ∑ i, (if g i ∉ S i then (1 : ℝ) else 0) = 0 := sum_eq_zero fun i _ => by simp [hg i]
      rw [this, add_zero, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hSg g hg) 2
    · push Not at hg
      obtain ⟨i, hi⟩ := hg
      have h4 : (1 : ℝ) ≤ ∑ i, if g i ∉ S i then (1 : ℝ) else 0 := by
        have := single_le_sum (f := fun i => if g i ∉ S i then (1 : ℝ) else 0)
          (fun j _ => by positivity) (mem_univ i)
        simpa [hi] using this
      have h5 : (trans z g).det ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (h1 g)
      have : (0 : ℝ) ≤ ((5 / 6 : ℝ) ^ (4 * D)) ^ 2 := by positivity
      linarith
  have h4 : ∑ g : Fin D → Fin n, ∑ i, (if g i ∉ S i then (1 : ℝ) else 0) ≤
      Real.exp (-D) / 2 * (n : ℝ) ^ D := by
    rw [sum_comm]
    have h5 : ∀ i, ∑ g : Fin D → Fin n, (if g i ∉ S i then (1 : ℝ) else 0) ≤
        Real.exp (-D) / (2 * D) * (n : ℝ) ^ D := by
      intro i
      rw [sum_boole]
      refine le_of_mul_le_mul_right ?_ hn'
      rw [card_avoid S i]
      have h6 := hS i
      have h7 : ((4 * D : ℕ) : ℝ) * loss D = Real.exp (-D) / (2 * D) := by
        unfold loss; push_cast; field_simp; norm_num
      rw [h7] at h6
      calc ((n : ℝ) - (S i).card) * (n : ℝ) ^ D ≤ (Real.exp (-D) / (2 * D) * n) * (n : ℝ) ^ D := by
            gcongr; linarith
        _ = _ := by ring
    refine (sum_le_card_nsmul _ _ _ fun i _ => h5 i).trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have h5 := h2.trans (sum_le_sum fun g _ => h3 g)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul] at h5
  push_cast at h5
  have hp : (0 : ℝ) < (n : ℝ) ^ D := by positivity
  have h6 : Real.exp (-D) / 2 ≤ ((5 / 6 : ℝ) ^ (4 * D)) ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hp
    linarith
  have h7 : ((5 / 6 : ℝ) ^ (4 * D)) ^ 2 * Real.exp D < 1 / 2 := by
    have h8 : ((5 / 6 : ℝ) ^ (4 * D)) ^ 2 * Real.exp D = ((5 / 6 : ℝ) ^ 8 * Real.exp 1) ^ D := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_one, ← pow_mul, ← pow_mul]
      congr 2; ring
    have h9 : (5 / 6 : ℝ) ^ 8 * Real.exp 1 ≤ 0.65 := by
      have := Real.exp_one_lt_d9
      calc (5 / 6 : ℝ) ^ 8 * Real.exp 1 ≤ (5 / 6 : ℝ) ^ 8 * 2.7182818286 := by gcongr
        _ ≤ _ := by norm_num
    rw [h8]
    calc ((5 / 6 : ℝ) ^ 8 * Real.exp 1) ^ D ≤ 0.65 ^ D := by gcongr
      _ ≤ 0.65 ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hD
      _ < 1 / 2 := by norm_num
  have h10 : Real.exp (-D) * Real.exp D = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (D : ℝ)]

/-- The linear system of Section 5. -/
theorem exists_pos_solution (hD : 1 ≤ D) (N : Matrix (Fin D) (Fin D) ℝ)
    (hN : ∀ j i, |N j i| ≤ 2 / (5 * D)) :
    ∃ g : Fin D → ℝ, (∀ i, 0 < g i) ∧ ∀ j, g j + ∑ i, N j i * g i = 1 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have hsum : ∀ (g : Fin D → ℝ) (B : ℝ), (∀ i, |g i| ≤ B) →
      ∀ j, |∑ i, N j i * g i| ≤ 2 / 5 * B := by
    intro g B hB j
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ⟨0, hD⟩)
    refine (sum_le_card_nsmul _ _ (2 / (5 * D) * B) fun i _ => ?_).trans (le_of_eq ?_)
    · rw [abs_mul]; exact mul_le_mul (hN j i) (hB i) (abs_nonneg _) (by positivity)
    · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hdet : (1 + N).det ≠ 0 := by
    intro h0
    obtain ⟨x, hx0, hx⟩ := exists_mulVec_eq_zero_iff.2 h0
    obtain ⟨j, -, hj⟩ := exists_max_image univ (fun i => |x i|) univ_nonempty
    have h1 := hsum x _ (fun i => hj i (mem_univ i)) j
    have h2 := congrFun hx j
    rw [add_mulVec, one_mulVec, Pi.add_apply, Pi.zero_apply] at h2
    have h3 : x j = -∑ i, N j i * x i := by
      simp only [mulVec, dotProduct] at h2; linarith
    have h4 : |x j| ≤ 2 / 5 * |x j| := by
      nth_rewrite 1 [h3]; rw [abs_neg]; exact h1
    have h5 : |x j| = 0 := by linarith [abs_nonneg (x j)]
    refine hx0 (funext fun i => ?_)
    have := hj i (mem_univ i)
    rw [h5] at this
    exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
  let g : Fin D → ℝ := (1 + N)⁻¹ *ᵥ fun _ => 1
  have hg : ∀ j, g j + ∑ i, N j i * g i = 1 := by
    intro j
    have h1 : (1 + N) *ᵥ g = fun _ => 1 := by
      simp only [g, mulVec_mulVec]
      rw [mul_nonsing_inv _ hdet.isUnit, one_mulVec]
    have := congrFun h1 j
    rwa [add_mulVec, one_mulVec, Pi.add_apply] at this
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun i => |g i|) univ_nonempty
  have h1 := hsum g _ (fun i => hj i (mem_univ i))
  have h2 : |g j| ≤ 5 / 3 := by
    have h3 : |g j| ≤ 1 + 2 / 5 * |g j| := by
      have e : g j = 1 - ∑ i, N j i * g i := by linarith [hg j]
      calc |g j| = |1 - ∑ i, N j i * g i| := by rw [← e]
        _ ≤ |1| + |∑ i, N j i * g i| := abs_sub _ _
        _ ≤ _ := by rw [abs_one]; linarith [h1 j]
    linarith
  refine ⟨g, fun i => ?_, hg⟩
  have h3 := (abs_le.1 (h1 i)).2
  linarith [hg i]

/-- Exchanging several vectors of the reference transversal `g0` for vectors of `S` multiplies the
determinant by at most `6 / 5`.  In coordinates this bounds principal minors. -/
theorem minor_bound {z : Fin D → Fin n → Fin D → ℝ} {S : Fin D → Finset (Fin n)} {M : ℝ}
    (hM : 0 < M) (hS : ∀ g, (∀ i, g i ∈ S i) → |(trans z g).det| ≤ M) {g0 κ : Fin D → Fin n}
    (hg0 : ∀ i, g0 i ∈ S i) (hdet : 5 / 6 * M ≤ |(trans z g0).det|) (hκ : ∀ i, κ i ∈ S i)
    (t : Finset (Fin D)) :
    |((trans z κ * (trans z g0)⁻¹).submatrix (Subtype.val : t → Fin D)
      (Subtype.val : t → Fin D)).det| ≤ 6 / 5 := by
  classical
  have h0 : 0 < |(trans z g0).det| := lt_of_lt_of_le (by positivity) hdet
  have hu : IsUnit (trans z g0).det := (abs_pos.1 h0).isUnit
  let g' : Fin D → Fin n := fun i => if i ∈ t then κ i else g0 i
  have h1 : trans z g' * (trans z g0)⁻¹ =
      Matrix.of (t.piecewise (trans z κ * (trans z g0)⁻¹).row
        (1 : Matrix (Fin D) (Fin D) ℝ).row) := by
    rw [← mul_nonsing_inv (trans z g0) hu]
    ext i j
    by_cases hi : i ∈ t
    · rw [of_apply, piecewise_eq_of_mem _ _ _ hi]
      simp only [row, mul_apply, trans, of_apply, g', ite_eq_left hi]
    · rw [of_apply, piecewise_eq_of_notMem _ _ _ hi]
      simp only [row, mul_apply, trans, of_apply, g', ite_eq_right hi]
  rw [← det_piecewise_one_eq_submatrix_det, ← h1, det_mul, abs_mul]
  have h2 := hS g' fun i => by
    by_cases hi : i ∈ t
    · simpa [g', hi] using hκ i
    · simpa [g', hi] using hg0 i
  have h3 : |(trans z g0)⁻¹.det| = |(trans z g0).det|⁻¹ := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv', abs_inv]
  rw [h3, ← div_eq_mul_inv, div_le_iff₀ h0]
  linarith

/-- **Claim 5.**  Cyclic products of the coordinate bounds are at most `(4 D) ^ L`. -/
theorem claim_five {z : Fin D → Fin n → Fin D → ℝ} {S : Fin D → Finset (Fin n)} {M : ℝ}
    (hM : 0 < M) (hS : ∀ g, (∀ i, g i ∈ S i) → |(trans z g).det| ≤ M) {g0 : Fin D → Fin n}
    (hg0 : ∀ i, g0 i ∈ S i) (hdet : 5 / 6 * M ≤ |(trans z g0).det|)
    {κ : Fin D → Fin D → Fin n} (hκ : ∀ j i, κ j i ∈ S i) (m : ℕ) (f : Fin (m + 1) → Fin D)
    (hf : Function.Injective f) :
    (∏ i : Fin m, |(z (f i.castSucc) (κ (f i.succ) (f i.castSucc)) ᵥ* (trans z g0)⁻¹) (f i.succ)|) *
      |(z (f (Fin.last m)) (κ (f 0) (f (Fin.last m))) ᵥ* (trans z g0)⁻¹) (f 0)| ≤
      (4 * (D : ℝ)) ^ (m + 1) := by
  classical
  let κ' : Fin D → Fin n := Function.extend f (fun k => κ (f (k + 1)) (f k)) g0
  have hκ'f : ∀ k, κ' (f k) = κ (f (k + 1)) (f k) := fun k => hf.extend_apply _ _ k
  have hκ' : ∀ i, κ' i ∈ S i := by
    intro i
    by_cases hi : ∃ k, f k = i
    · obtain ⟨k, rfl⟩ := hi
      rw [hκ'f]; exact hκ _ _
    · have : κ' i = g0 i := Function.extend_apply' _ _ _ hi
      rw [this]; exact hg0 i
  set R := trans z κ' * (trans z g0)⁻¹ with hR
  let V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun j k => ((R (f k) (f j) : ℝ) : ℂ)
  have hV : ∀ j k, ‖V j k‖ = |(z (f k) (κ (f (k + 1)) (f k)) ᵥ* (trans z g0)⁻¹) (f j)| := by
    intro j k
    simp only [V, Complex.norm_real, Real.norm_eq_abs, hR]
    congr 1
    rw [mul_apply, ← hκ'f]
    rfl
  have h1 := cyclic_product_le_of_minors V fun s => by
    let e : s ≃ s.map ⟨f, hf⟩ :=
      { toFun := fun k => ⟨f k, mem_map_of_mem ⟨f, hf⟩ k.2⟩
        invFun := fun j => ⟨(mem_map.1 j.2).choose, (mem_map.1 j.2).choose_spec.1⟩
        left_inv := fun k => Subtype.ext (hf (mem_map.1
          (mem_map_of_mem ⟨f, hf⟩ k.2)).choose_spec.2)
        right_inv := fun j => Subtype.ext (mem_map.1 j.2).choose_spec.2 }
    have h2 := minor_bound hM hS hg0 hdet hκ' (s.map ⟨f, hf⟩)
    have h3 : (V.submatrix (Subtype.val : s → Fin (m + 1)) (Subtype.val : s → Fin (m + 1))).det =
        (((R.submatrix (Subtype.val : s.map ⟨f, hf⟩ → Fin D)
          (Subtype.val : s.map ⟨f, hf⟩ → Fin D)).det : ℝ) : ℂ) := by
      rw [← det_transpose, ← det_submatrix_equiv_self e (R.submatrix _ _)]
      exact ((Complex.ofRealHom).map_det _).symm
    rw [h3, Complex.norm_real]
    exact h2
  rw [norm_mul, norm_prod] at h1
  simp only [hV, Fin.coeSucc_eq_succ, Fin.last_add_one] at h1
  refine h1.trans ?_
  have : m + 1 ≤ D := by simpa using Fintype.card_le_of_injective f hf
  gcongr

theorem coords_eq {U : Matrix (Fin D) (Fin D) ℝ} (hU : IsUnit U.det) {v w : Fin D → ℝ}
    (h : v ᵥ* U⁻¹ = w ᵥ* U⁻¹) : v = w := by
  have := congrArg (· ᵥ* U) h
  simpa [vecMul_vecMul, nonsing_inv_mul _ hU] using this

/-- Sections 3 to 5 of the written proof.  For families in balanced position there are large
subfamilies `Y i` and one vector `q` that is a positive combination of every transversal of `Y`. -/
theorem exists_common_combination (hD : 2 ≤ D) (hn : 0 < n) (z : Fin D → Fin n → Fin D → ℝ)
    (h1 : ∀ g, |(trans z g).det| ≤ 1)
    (h2 : Real.exp (-D) * (n : ℝ) ^ D ≤ ∑ g, (trans z g).det ^ 2)
    (hgp : ∀ i, ∀ S : Finset (Fin n), S.card < D ∨ Submodule.span ℝ (z i '' S) = ⊤) :
    ∃ Y : Fin D → Finset (Fin n),
      (∀ i, loss D / (1 + 40 * (D : ℝ) ^ 2) ^ D * n ≤ (Y i).card) ∧
      ∃ q : Fin D → ℝ, ∀ g : Fin D → Fin n, (∀ i, g i ∈ Y i) →
        ∃ c : Fin D → ℝ, (∀ i, 0 < c i) ∧ ∑ i, c i • z i (g i) = q := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hD' : (0 : ℝ) < D := by positivity
  have hloss := loss_pos hD
  obtain ⟨l, M, S, hM, hS, hSg, hnext⟩ := exists_stable_level hD hn z h1 h2
  set ε : ℝ := 1 / (10 * (D : ℝ) ^ 2) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
    nlinarith
  have hK : 1 + 4 / ε = 1 + 40 * (D : ℝ) ^ 2 := by rw [hε]; field_simp; ring
  set K : ℝ := (1 + 40 * (D : ℝ) ^ 2) ^ D with hKdef
  have hK0 : 0 < K := by positivity
  choose c hcard hc using fun i => exists_cells (S i) (z i) (hgp i (S i)) hε0 hε1
  set η : ℝ := loss D / K with hη
  -- remove the light cells
  let S' : Fin D → Finset (Fin n) := fun i =>
    (S i).filter fun a => η * n ≤ (((S i).filter fun b => c i b = c i a).card : ℝ)
  have hS' : ∀ i, (1 - (l + 1 : ℕ) * loss D) * n ≤ (S' i).card := by
    intro i
    have h3 : (((S i).filter fun a =>
        ¬ η * n ≤ (((S i).filter fun b => c i b = c i a).card : ℝ)).card : ℝ) ≤ K * (η * n) := by
      set T := (S i).filter fun a => ¬ η * n ≤ (((S i).filter fun b => c i b = c i a).card : ℝ)
      have h4 : (T.card : ℝ) ≤ ∑ p ∈ T.image (c i), η * n := by
        rw [card_eq_sum_card_image (c i) T]
        push_cast
        refine sum_le_sum fun p hp => ?_
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hp
        have h5 := not_le.1 (mem_filter.1 ha).2
        refine le_trans ?_ h5.le
        exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _))
      refine h4.trans ?_
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h6 : ((T.image (c i)).card : ℝ) ≤ ((S i).image (c i)).card := by
        exact_mod_cast card_le_card (image_subset_image (filter_subset _ _))
      have h7 := hcard i
      rw [hK] at h7
      exact h6.trans h7
    have h4 := card_filter_add_card_filter_not (s := S i)
      (fun a => η * n ≤ (((S i).filter fun b => c i b = c i a).card : ℝ))
    have h5 : ((S' i).card : ℝ) + ((S i).filter fun a =>
        ¬ η * n ≤ (((S i).filter fun b => c i b = c i a).card : ℝ)).card = (S i).card := by
      exact_mod_cast h4
    have h6 : K * (η * n) = loss D * n := by rw [hη]; field_simp
    have h7 := hS i
    push_cast
    nlinarith
  obtain ⟨g0, hg0', hdet⟩ := hnext S' hS'
  have hg0 : ∀ i, g0 i ∈ S i := fun i => (mem_filter.1 (hg0' i)).1
  have hU : IsUnit (trans z g0).det :=
    (abs_pos.1 (lt_of_lt_of_le (by positivity : 0 < 5 / 6 * M) hdet)).isUnit
  set W := (trans z g0)⁻¹ with hW
  have hcoord : ∀ (v : Fin D → ℝ) j, (v ᵥ* W) j = v ⬝ᵥ fun k => W k j := fun v j => rfl
  choose κ hκ hκmax using fun j i : Fin D =>
    exists_max_image (S i) (fun k => |(z i k ᵥ* W) j|) ⟨g0 i, hg0 i⟩
  let A : Fin D → Fin D → ℝ := fun j i => |(z i (κ j i) ᵥ* W) j|
  obtain ⟨s, hs0, hs⟩ := exists_potential (a := fun j i => A j i / (4 * D))
    (fun j i => by positivity) (fun m f hf => by
      have h3 := claim_five hM hSg hg0 hdet hκ m f hf
      rw [prod_div_distrib, div_mul_div_comm, prod_const, card_univ, Fintype.card_fin, ← pow_succ,
        div_le_one (by positivity)]
      exact h3)
  refine ⟨fun i => (S i).filter fun b => c i b = c i (g0 i), fun i => (mem_filter.1 (hg0' i)).2,
    ∑ j, s j • z j (g0 j), fun g hg => ?_⟩
  let N : Matrix (Fin D) (Fin D) ℝ := fun j i => ((z i (g i) - z i (g0 i)) ᵥ* W) j
  have hN : ∀ j i, |N j i| ≤ ε * A j i := by
    intro j i
    obtain ⟨hgS, hgc⟩ := mem_filter.1 (hg i)
    exact hc i (fun k => W k j) (A j i) (fun k hk => hκmax j i k hk) (g i) hgS (g0 i) (hg0 i) hgc
  obtain ⟨x, hx0, hx⟩ := exists_pos_solution (by omega) (fun j i => N j i * s i / s j) (by
    intro j i
    rw [abs_div, abs_mul, abs_of_pos (hs0 i), abs_of_pos (hs0 j), div_le_iff₀ (hs0 j)]
    have h3 := hs j i
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h3
    calc |N j i| * s i ≤ ε * A j i * s i := mul_le_mul_of_nonneg_right (hN j i) (hs0 i).le
      _ = ε * (A j i * s i) := by ring
      _ ≤ ε * (s j * (4 * D)) := by gcongr
      _ = 2 / (5 * D) * s j := by rw [hε]; field_simp; ring)
  refine ⟨fun i => s i * x i, fun i => mul_pos (hs0 i) (hx0 i), coords_eq hU ?_⟩
  have hu : ∀ i j, (z i (g0 i) ᵥ* W) j = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun (mul_nonsing_inv (trans z g0) hU) i) j
    rw [one_apply] at this
    rw [← this]; rfl
  funext j
  rw [← hW]
  simp only [sum_vecMul, smul_vecMul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hu]
  have h3 : ∀ i, (z i (g i) ᵥ* W) j = N j i + if i = j then 1 else 0 := by
    intro i
    simp only [N, sub_vecMul, Pi.sub_apply, hu, sub_add_cancel]
  simp only [h3, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ,
    ite_true]
  have h4 := congrArg (s j * ·) (hx j)
  simp only [mul_add, mul_sum, mul_one] at h4
  refine Eq.trans ?_ h4
  rw [add_comm, add_right_inj]
  refine sum_congr rfl fun i _ => ?_
  have := (hs0 j).ne'
  field_simp

end PachSelectionConstant
