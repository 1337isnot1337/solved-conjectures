import Conjectures.KMMIntervals

/-!
# Combining the intervals

The local inequalities control both the loss inside each interval and the
interference between intervals. The final constant depends only on the
normalized distance between the two spectral sets.
-/

namespace KMM

open Complex ContinuousLinearMap Set
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B : H →L[ℂ] H} {S₀ S₁ : Set ℝ} {D : ℝ}

theorem wt_ge_one {r a : ℝ} (hr : 0 ≤ r) (h : r+1 ≤ a) : 1 ≤ wt r a := by
  unfold wt
  have h₁ : a-r ≤ max (a-r) 0 := le_max_left _ _
  have h₂ : 0 ≤ max (max (a-r) 0*(max (a-r) 0-2)) 0/(r+1) :=
    div_nonneg (le_max_right _ _) (by linarith)
  linarith

omit [CompleteSpace H] in
theorem norm_sum_sq {ι : Type*} [DecidableEq ι] (J : Finset ι) (u : ι → H)
    (h : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ⟪u i, u j⟫_ℂ = 0) :
    ‖∑ i ∈ J, u i‖^2 = ∑ i ∈ J, ‖u i‖^2 := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert i J hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, @norm_add_sq ℂ,
      ih fun j hj k hk => h j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)]
    have : ⟪u i, ∑ j ∈ J, u j⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun j hj => h i (Finset.mem_insert_self _ _) j
        (Finset.mem_insert_of_mem hj) fun e => hi (e ▸ hj)
    rw [this]; simp

/-- The constant in the bound for the selected component. -/
noncomputable def margin (D : ℝ) : ℝ := √(3/8)*(1-√((2*D-1)⁻¹))

theorem margin_pos (hD : 1 < D) : 0 < margin D := by
  have : √((2*D-1)⁻¹) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  unfold margin
  have h2 : 0 < √(3/8:ℝ) := by positivity
  exact mul_pos h2 (by linarith)

/-- The estimate for vectors in the sum of the perturbed interval subspaces. -/
theorem lower_bound (hS : Split A S₀ S₁ D) {J : Finset (ℝ × ℝ)}
    (hJ : ∀ p ∈ J, Isolated S₀ S₁ D p.1 p.2) (hcov : ∀ s ∈ S₁, ∃ p ∈ J, |s-p.1| ≤ p.2)
    (hap : ∀ p ∈ J, ∀ q ∈ J, p ≠ q → Apart D p q)
    (_hB : IsSelfAdjoint B)
    (hB2 : ∀ p ∈ J, ∀ z ∈ spectrum ℝ B, |z-p.1| ≤ p.2+1/2 ∨ p.2+D-1/2 ≤ |z-p.1|)
    (hloc : ∀ p ∈ J, ∀ x, cfc (cut p.1 p.2 D) B x = x →
      ‖copart A S₁ x‖^2 ≤ 1/2*‖x‖^2 ∧ form (weight A S₁ p.1 p.2 0) x ≤ 0)
    {y : H} (hy : ∑ p ∈ J, cfc (cut p.1 p.2 D) B y = y) :
    margin D*‖y‖ ≤ ‖part A S₁ y‖ := by
  classical
  have hA := hS.selfAdjoint
  have hD := hS.one_lt
  let κ := (2*D-1)⁻¹
  have hκ : 0 < κ := inv_pos.mpr (by linarith)
  let χ : ℝ × ℝ → ℝ → ℝ := fun p => cut p.1 p.2 D
  have hχ (p : ℝ × ℝ) : Continuous (χ p) := cut_continuous _ _ _
  let w : ℝ × ℝ → ℝ → ℝ := fun p s => wt p.2 (|s-p.1|)
  have hw (p : ℝ × ℝ) : Continuous (w p) := by simp only [w]; fun_prop
  let R : ℝ × ℝ → H →L[ℂ] H := fun p => cfc (χ p) A
  let Y : ℝ × ℝ → H := fun p => cfc (χ p) B y
  have hYy : ∑ p ∈ J, Y p = y := hy
  -- cutoff values on the original spectrum
  have χin (p) (_ : p ∈ J) (s : ℝ) (h : |s-p.1| ≤ p.2) : χ p s = 1 :=
    cut_inside hD (by linarith)
  have χout (p) (_ : p ∈ J) (s : ℝ) (h : p.2+D ≤ |s-p.1|) : χ p s = 0 :=
    cut_outside hD (by linarith)
  have χ0 (p) (hp : p ∈ J) (s : ℝ) (hs : s ∈ S₀) : χ p s = 0 :=
    χout p hp s ((hJ p hp).opposite s hs)
  have χne (p) (hp : p ∈ J) (q) (hq : q ∈ J) (hpq : p ≠ q) (s : ℝ) (h : |s-p.1| ≤ p.2) :
      q.2+2*D ≤ |s-q.1| := by
    have h1 := abs_le.mp h
    rcases hap p hp q hq hpq with h2 | h2
    · rw [abs_of_nonpos (by linarith [(hJ q hq).nonneg])]; linarith
    · rw [abs_of_nonneg (by linarith [(hJ q hq).nonneg])]; linarith
  have χcase (p) (hp : p ∈ J) (s : ℝ) (hs : s ∈ S₁) :
      (|s-p.1| ≤ p.2 ∧ χ p s = 1) ∨ (p.2+2*D ≤ |s-p.1| ∧ χ p s = 0) := by
    rcases (hJ p hp).selected s hs with h | h
    · exact Or.inl ⟨h, χin p hp s h⟩
    · exact Or.inr ⟨h, χout p hp s (by linarith)⟩
  have χsum (s : ℝ) (hs : s ∈ S₁) : ∑ p ∈ J, χ p s = 1 := by
    obtain ⟨p, hp, h⟩ := hcov s hs
    rw [Finset.sum_eq_single_of_mem p hp fun q hq hqp =>
      χout q hq s (by linarith [χne p hp q hq hqp.symm s h]), χin p hp s h]
  have χmul (p) (hp : p ∈ J) (q) (hq : q ∈ J) (hpq : p ≠ q) :
      ∀ s ∈ spectrum ℝ A, χ p s*χ q s = 0 :=
    hS.cases (fun s hs => by rw [χ0 p hp s hs, zero_mul]) fun s hs => by
      rcases χcase p hp s hs with ⟨h, _⟩ | ⟨_, h⟩
      · rw [χout q hq s (by linarith [χne p hp q hq hpq s h]), mul_zero]
      · rw [h, zero_mul]
  have χsq (p) (hp : p ∈ J) : ∀ s ∈ spectrum ℝ A, χ p s^2 = χ p s :=
    hS.cases (fun s hs => by rw [χ0 p hp s hs]; norm_num) fun s hs => by
      rcases χcase p hp s hs with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> norm_num
  have χnn (p) (s : ℝ) : 0 ≤ χ p s := le_max_left _ _
  have Rsa (p) : IsSelfAdjoint (R p) := sa _ _
  have Rn (p) (hp : p ∈ J) (u : H) : ‖R p u‖^2 = form (R p) u := by
    simp only [R]
    rw [norm_cfc_sq (hχ p).continuousOn]
    exact form_congr (χsq p hp) u
  have Rorth (p) (hp : p ∈ J) (q) (hq : q ∈ J) (hpq : p ≠ q) (u v : H) :
      ⟪R p u, R q v⟫_ℂ = 0 := by
    rw [← sa_inner (Rsa q)]
    simp only [R]
    rw [cfc_apply_mul (hχ q).continuousOn (hχ p).continuousOn,
      cfc_congr (g := fun _ => 0) (χmul q hq p hp hpq.symm)]
    simp
  have P1R (u : H) : part A S₁ u = ∑ p ∈ J, R p u := by
    have : part A S₁ = ∑ p ∈ J, R p := by
      simp only [R]
      rw [← cfc_sum_at J χ (fun p _ => (hχ p).continuousOn), part]
      refine cfc_congr (hS.cases (fun s hs => ?_) fun s hs => ?_)
      · rw [glue_not_mem (hS.not_mem hs)]
        exact (Finset.sum_eq_zero fun p hp => χ0 p hp s hs).symm
      · rw [glue_mem hs]; exact (χsum s hs).symm
    rw [this, sum_apply]
  -- the interaction terms
  let G : ℝ × ℝ → ℝ × ℝ → ℝ := fun j k => form (cfc (fun s => χ k s*w j s) A) (Y j)
  have Yfix (p) (hp : p ∈ J) : cfc (cut p.1 p.2 D) B (Y p) = Y p := by
    simp only [Y, χ]
    rw [cfc_apply_mul (by fun_prop) (by fun_prop)]
    refine cfc_congr_at (fun z hz => ?_) y
    rcases hB2 p hp z hz with h | h
    · simp [cut_inside hD h]
    · simp [cut_outside hD h]
  have Ysum : ∑ p ∈ J, ‖Y p‖^2 = ‖y‖^2 := by
    have h1 (p) (hp : p ∈ J) : ‖Y p‖^2 = (⟪Y p, y⟫_ℂ).re := by
      have : ⟪Y p, Y p⟫_ℂ = ⟪Y p, y⟫_ℂ := by
        conv_lhs => rw [show ⟪Y p, Y p⟫_ℂ = ⟪Y p, cfc (χ p) B y⟫_ℂ from rfl, ← sa_inner (sa _ _)]
        rw [show cfc (χ p) B (Y p) = Y p from Yfix p hp]
      rw [← this]; simp [← ofReal_pow]
    rw [Finset.sum_congr rfl h1, ← re_sum, ← sum_inner, hYy]
    simp [← ofReal_pow]
  have local1 (j) (hj : j ∈ J) : ∑ k ∈ J.erase j, G j k ≤ ‖R j (Y j)‖^2 := by
    have h1 := (hloc j hj _ (Yfix j hj)).2
    have h2 : form (weight A S₁ j.1 j.2 0) (Y j) =
        ∑ k ∈ J.erase j, G j k-form (R j) (Y j) := by
      have : weight A S₁ j.1 j.2 0 =
          ∑ k ∈ J.erase j, cfc (fun s => χ k s*w j s) A-R j := by
        simp only [R]
        rw [← cfc_sum_at _ (fun k s => χ k s*w j s) (fun k _ => by fun_prop),
          ← cfc_sub _ _ A (continuousOn_finsetSum _ fun k _ => by fun_prop) (by fun_prop), weight]
        refine cfc_congr (hS.cases (fun s hs => ?_) fun s hs => ?_)
        · rw [glue_not_mem (hS.not_mem hs)]
          beta_reduce
          rw [χ0 j hj s hs, sub_zero]
          exact (Finset.sum_eq_zero fun p hp => by
            rw [χ0 p (Finset.mem_of_mem_erase hp) s hs, zero_mul]).symm
        · rw [glue_mem hs]
          beta_reduce
          rw [← Finset.sum_mul]
          have h3 : ∑ k ∈ J.erase j, χ k s = 1-χ j s := by
            rw [← χsum s hs, ← Finset.add_sum_erase J _ hj]; ring
          rw [h3]
          rcases χcase j hj s hs with ⟨h, h4⟩ | ⟨h, h4⟩
          · rw [h4, wt_inside h]; ring
          · rw [h4]; simp [w]
      rw [this, form_sub, form_sum]
    rw [Rn j hj]
    linarith
  have Gge (j) (hj : j ∈ J) (k) (hk : k ∈ J) (hkj : k ≠ j) : 3*‖R k (Y j)‖^2 ≤ G j k := by
    rw [Rn k hk, ← form_cfc_smul _ (hχ k).continuousOn]
    refine form_mono (by fun_prop) (by fun_prop) (hS.cases (fun s hs => ?_) fun s hs => ?_) _
    · simp [χ0 k hk s hs]
    · rcases χcase k hk s hs with ⟨h, h4⟩ | ⟨_, h4⟩
      · rw [h4]
        have := wt_ge_three (hJ j hj).nonneg (a := |s-j.1|) (by linarith [χne k hk j hj hkj s h])
        simpa [w] using this
      · simp [h4]
  have local2 (j) (hj : j ∈ J) : 3/8*‖Y j‖^2 ≤ ‖R j (Y j)‖^2 := by
    have h1 := (hloc j hj _ (Yfix j hj)).1
    have h2 := norm_split hS (Y j)
    have h3 : ‖part A S₁ (Y j)‖^2 = ∑ k ∈ J, ‖R k (Y j)‖^2 := by
      rw [P1R, norm_sum_sq J _ fun p hp q hq hpq => Rorth p hp q hq hpq _ _]
    rw [← Finset.add_sum_erase J _ hj] at h3
    have h4 : 3*∑ k ∈ J.erase j, ‖R k (Y j)‖^2 ≤ ∑ k ∈ J.erase j, G j k := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => Gge j hj k (Finset.mem_of_mem_erase hk)
        (Finset.ne_of_mem_erase hk)
    have h5 := local1 j hj
    linarith
  -- diagonal and off-diagonal sums
  let z := ∑ k ∈ J, R k (Y k)
  let U : ℝ × ℝ → H := fun k => ∑ j ∈ J.erase k, R k (Y j)
  have UR (k) : U k = R k (∑ j ∈ J.erase k, Y j) := by simp [U]
  have hz : ‖z‖^2 = ∑ k ∈ J, ‖R k (Y k)‖^2 :=
    norm_sum_sq J _ fun p hp q hq hpq => Rorth p hp q hq hpq _ _
  have hz' : ‖∑ k ∈ J, U k‖^2 = ∑ k ∈ J, ‖U k‖^2 :=
    norm_sum_sq J _ fun p hp q hq hpq => by rw [UR, UR]; exact Rorth p hp q hq hpq _ _
  have split : part A S₁ y = z+∑ k ∈ J, U k := by
    rw [P1R, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [U]
    rw [Finset.add_sum_erase J (fun j => R k (Y j)) hk, ← map_sum, hYy]
  have row (k) (hk : k ∈ J) : ‖U k‖^2 ≤ κ*∑ j ∈ J.erase k, G j k := by
    have wne (j) (hj : j ∈ J) : ∀ s ∈ spectrum ℝ A, w j s ≠ 0 :=
      hS.cases (fun s hs => by
        have := wt_ge_one (hJ j hj).nonneg (a := |s-j.1|)
          (by linarith [(hJ j hj).opposite s hs])
        exact (by linarith : (0:ℝ) < w j s).ne') fun s hs => by
        rcases χcase j hj s hs with ⟨h, _⟩ | ⟨h, _⟩
        · simp [w, wt_inside h]
        · have := wt_ge_one (hJ j hj).nonneg (a := |s-j.1|) (by linarith)
          exact (by linarith : (0:ℝ) < w j s).ne'
    have wc (j) (hj : j ∈ J) : ContinuousOn (fun s => (w j s)⁻¹) (spectrum ℝ A) :=
      (hw j).continuousOn.inv₀ (wne j hj)
    have Ufix : R k (U k) = U k := by
      rw [UR]
      simp only [R]
      rw [cfc_apply_mul (hχ k).continuousOn (hχ k).continuousOn]
      exact cfc_congr_at (fun s hs => by rw [← sq]; exact χsq k hk s hs) _
    have each (j) (hj : j ∈ J.erase k) :
        2*(⟪R k (Y j), U k⟫_ℂ).re ≤ κ*G j k+form (cfc (fun s => κ⁻¹*(χ k s*(w j s)⁻¹)) A) (U k) := by
      have hj' := Finset.mem_of_mem_erase hj
      have hjk := Finset.ne_of_mem_erase hj
      have c1 := wc j hj'
      have pos : ∀ s ∈ spectrum ℝ A, 0 ≤ χ k s*w j s ∧ 0 ≤ χ k s*(w j s)⁻¹ ∧
          (χ k s)^2 = (χ k s*w j s)*(χ k s*(w j s)⁻¹) := fun s hs => by
        have hne := wne j hj' s hs
        have : 0 ≤ χ k s*w j s := by
          rcases hS.cover hs with h | h
          · simp [χ0 k hk s h]
          · rcases χcase k hk s h with ⟨h1, _⟩ | ⟨_, h2⟩
            · have := wt_ge_three (hJ j hj').nonneg (a := |s-j.1|)
                (by linarith [χne k hk j hj' hjk.symm s h1])
              exact mul_nonneg (χnn k s) (by simp only [w]; linarith)
            · simp [h2]
        refine ⟨this, ?_, by field_simp⟩
        have e : χ k s*(w j s)⁻¹ = χ k s*w j s*((w j s)⁻¹)^2 := by field_simp
        rw [e]; positivity
      have h := two_nonneg hA (f := fun s => κ*(χ k s*w j s)) (g := fun s => (-1)*χ k s)
        (h := fun s => κ⁻¹*(χ k s*(w j s)⁻¹)) (by fun_prop) (by fun_prop) (by fun_prop)
        (fun s hs => mul_nonneg hκ.le (pos s hs).1)
        (fun s hs => mul_nonneg (inv_nonneg.mpr hκ.le) (pos s hs).2.1)
        (fun s hs => by
          have := (pos s hs).2.2
          have e : κ*(χ k s*w j s)*(κ⁻¹*(χ k s*(w j s)⁻¹)) =
            (χ k s*w j s)*(χ k s*(w j s)⁻¹) := by field_simp
          rw [e, ← this]; linarith [sq_nonneg (χ k s)]) (Y j) (U k)
      rw [form_cfc_smul _ (by fun_prop), cfc_const_mul (-1) _ A (hχ k).continuousOn] at h
      have h2 : pair ((-1:ℝ) • cfc (χ k) A) (Y j) (U k) = -(⟪R k (Y j), U k⟫_ℂ).re := by
        rw [pair, smul_apply, inner_smul_left_eq_smul]
        simp only [real_smul, re_ofReal_mul, neg_one_mul, R]
      rw [h2] at h
      linarith
    have total := Finset.sum_le_sum each
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at total
    have h1 : ∑ j ∈ J.erase k, (⟪R k (Y j), U k⟫_ℂ).re = ‖U k‖^2 := by
      rw [← re_sum, ← sum_inner]; simp [U, ← ofReal_pow]
    have h2 : ∑ j ∈ J.erase k, form (cfc (fun s => κ⁻¹*(χ k s*(w j s)⁻¹)) A) (U k) ≤ ‖U k‖^2 := by
      have e : ∑ j ∈ J.erase k, form (cfc (fun s => κ⁻¹*(χ k s*(w j s)⁻¹)) A) (U k) =
          form (cfc (fun s => ∑ j ∈ J.erase k, κ⁻¹*(χ k s*(w j s)⁻¹)) A) (U k) := by
        rw [cfc_sum_at (J.erase k) (fun j s => κ⁻¹*(χ k s*(w j s)⁻¹)) (fun j hj => by
          have := wc j (Finset.mem_of_mem_erase hj)
          fun_prop), form_sum]
      rw [e]
      calc
        _ ≤ form (cfc (χ k) A) (U k) := by
          refine form_mono (continuousOn_finsetSum _ fun j hj => by
              have := wc j (Finset.mem_of_mem_erase hj)
              fun_prop) (hχ k).continuousOn (hS.cases (fun s hs => ?_) fun s hs => ?_) _
          · simp [χ0 k hk s hs]
          · rcases χcase k hk s hs with ⟨h3, h4⟩ | ⟨_, h4⟩
            · rw [h4, ← Finset.mul_sum]
              simp only [one_mul]
              have := sum_inv_wt (J := J.erase k) hD
                (fun p hp => (hJ p (Finset.mem_of_mem_erase hp)).nonneg)
                (fun p hp q hq => hap p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq))
                (s := s) (fun p hp => χne k hk p (Finset.mem_of_mem_erase hp)
                  (Finset.ne_of_mem_erase hp).symm s h3)
              rw [inv_mul_le_iff₀ hκ, mul_one]
              exact this
            · simp [h4]
        _ = ‖U k‖^2 := by rw [← show R k = cfc (χ k) A from rfl, ← Rn k hk, Ufix]
    linarith
  have total' : ‖∑ k ∈ J, U k‖^2 ≤ κ*‖z‖^2 := by
    rw [hz', hz]
    calc
      ∑ k ∈ J, ‖U k‖^2 ≤ ∑ k ∈ J, κ*∑ j ∈ J.erase k, G j k := Finset.sum_le_sum row
      _ = κ*∑ j ∈ J, ∑ k ∈ J.erase j, G j k := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_comm' fun x y => ?_
        simp only [Finset.mem_erase]
        tauto
      _ ≤ _ := by gcongr with j hj; exact local1 j hj
  have zlow : 3/8*‖y‖^2 ≤ ‖z‖^2 := by
    rw [hz, ← Ysum, Finset.mul_sum]
    exact Finset.sum_le_sum local2
  have h1 : √(3/8)*‖y‖ ≤ ‖z‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rwa [mul_pow, Real.sq_sqrt (by norm_num)]
  have h2 : ‖∑ k ∈ J, U k‖ ≤ √κ*‖z‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rwa [mul_pow, Real.sq_sqrt hκ.le]
  have h3 : ‖z‖ ≤ ‖part A S₁ y‖+‖∑ k ∈ J, U k‖ := by
    have : z = part A S₁ y-∑ k ∈ J, U k := by rw [split]; abel
    rw [this]; exact norm_sub_le _ _
  have h4 : √κ ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact inv_le_one_of_one_le₀ (by linarith)
  calc
    margin D*‖y‖ = (1-√κ)*(√(3/8)*‖y‖) := by unfold margin; ring
    _ ≤ (1-√κ)*‖z‖ := by gcongr
    _ ≤ _ := by linarith

end KMM
