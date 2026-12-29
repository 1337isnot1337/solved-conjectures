import Mathlib.Analysis.Complex.AbsMax
import Conjectures.DiscriminantsAndCapacity.Area
import Conjectures.DiscriminantsAndCapacity.Basic
import Conjectures.DiscriminantsAndCapacity.Constant

/-!
# The upper bound for connected sets, Theorem 2

For every `R` above the capacity, a connected compact set `E` with more than one point lies in a
lemniscate `|p| < R ^ m`, where `p` is monic of degree `m` with all zeros in `E`. The exterior map
of this lemniscate, constructed in `ExteriorMap`, and its Faber polynomials give the bound with `R`
in place of the capacity. Then `R` tends to the capacity.
-/

open Finset Filter Topology

namespace DiscriminantsAndCapacity

noncomputable section

/-- The maximum principle, applied to one variable after the other. -/
lemma exists_level_points {p : Polynomial ℂ} (hp : 0 < p.degree) {ρ : ℝ} {n : ℕ} (z : Fin n → ℂ)
    (hz : ∀ i, ‖p.eval (z i)‖ < ρ) :
    ∃ z' : Fin n → ℂ, (∀ i, ‖p.eval (z' i)‖ = ρ) ∧ pairProduct z ≤ pairProduct z' := by
  set U : Set ℂ := {w | ‖p.eval w‖ < ρ} with hU
  have hUo : IsOpen U := isOpen_lt p.continuous.norm continuous_const
  have hUb : Bornology.IsBounded U := by
    rw [← Bornology.isCobounded_compl_iff]
    have := (p.tendsto_norm_atTop hp tendsto_norm_cobounded_atTop).eventually_ge_atTop ρ
    filter_upwards [this] with w hw hw'
    exact absurd hw' (not_lt.2 hw)
  have hfr : ∀ w ∈ frontier U, ‖p.eval w‖ = ρ := by
    intro w hw
    rw [hUo.frontier_eq] at hw
    refine le_antisymm ?_ (not_lt.1 hw.2)
    exact closure_minimal (fun v (hv : ‖p.eval v‖ < ρ) => hv.le)
      (isClosed_le p.continuous.norm continuous_const) hw.1
  have key : ∀ s : Finset (Fin n), ∃ z' : Fin n → ℂ, (∀ i ∈ s, ‖p.eval (z' i)‖ = ρ) ∧
      (∀ i ∉ s, z' i = z i) ∧ pairProduct z ≤ pairProduct z' := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨z, by simp, fun _ _ => rfl, le_rfl⟩
    | insert i s his ih =>
      obtain ⟨y, hy1, hy2, hy3⟩ := ih
      let q : ℂ → ℂ := fun w => ∏ a, ∏ b ∈ univ.erase a,
        (Function.update y i w a - Function.update y i w b)
      have hq : Differentiable ℂ q := by
        have h1 : ∀ a, Differentiable ℂ fun w => Function.update y i w a := by
          intro a
          by_cases h : a = i
          · subst h; simp only [Function.update_self]; exact differentiable_id
          · simp only [Function.update_of_ne h]; exact differentiable_const _
        exact Differentiable.fun_finsetProd fun a _ => Differentiable.fun_finsetProd fun b _ =>
          (h1 a).sub (h1 b)
      have hqn : ∀ w, ‖q w‖ = pairProduct (Function.update y i w) := by
        intro w; simp only [q, norm_prod, pairProduct]
      have hyi : y i ∈ U := by rw [hy2 i his]; exact hz i
      obtain ⟨w, hw, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm hUb ⟨_, hyi⟩
        hq.diffContOnCl
      refine ⟨Function.update y i w, fun a ha => ?_, fun a ha => ?_, hy3.trans ?_⟩
      · by_cases h : a = i
        · subst h; rw [Function.update_self]; exact hfr w hw
        · rw [Function.update_of_ne h]; exact hy1 a (Finset.mem_of_mem_insert_of_ne ha h)
      · have h : a ≠ i := fun h => ha (h ▸ Finset.mem_insert_self _ _)
        rw [Function.update_of_ne h]
        exact hy2 a fun h' => ha (Finset.mem_insert_of_mem h')
      · have := hmax (subset_closure hyi)
        simp only [Function.comp_apply, Set.mem_ofPred_eq, hqn, Function.update_eq_self] at this
        exact this
  obtain ⟨z', h1, -, h3⟩ := key univ
  exact ⟨z', fun i => h1 i (mem_univ i), h3⟩

/-- The determinant estimate: if `|ζ j| = e^{1/(2n)}` and the coefficients `β k l` satisfy
the area inequality, then the determinant with the entries `ζ_j ^ k + ∑_l β_{kl} ζ_j ^ (-(l+1))`
has the bound `16 ^ n * n ^ n` for its square. -/
lemma det_bound {n : ℕ} (hn : 1 ≤ n) (ζ : Fin n → ℂ)
    (hζ : ∀ j, ‖ζ j‖ = Real.exp (1 / (2 * n))) (β : Fin n → ℕ → ℂ)
    (hβ : ∀ (k : Fin n) (L : ℕ), ∑ l ∈ range L, (l + 1) * ‖β k l‖ ^ 2 ≤ (k : ℝ))
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ k j, HasSum (fun l => β k l * (ζ j)⁻¹ ^ (l + 1)) (A k j - ζ j ^ (k : ℕ))) :
    ‖A.det‖ ^ 2 ≤ 16 ^ n * (n : ℝ) ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hζ2 : ∀ (j : Fin n) (i : ℕ), ‖ζ j ^ i‖ ^ 2 = Real.exp (i / n) := by
    intro j i
    rw [norm_pow, hζ, ← pow_mul, ← Real.exp_nat_mul]
    congr 1; push_cast; field_simp
  -- the two factors for the truncated series
  let B : (L : ℕ) → Matrix (Fin n) (Fin (n + L)) ℂ := fun L => Matrix.of fun k =>
    Fin.addCases (fun i => if k = i then 1 else 0)
      fun l => β k l * ((Real.sqrt (l + 1) / Real.sqrt (n / 3) : ℝ) : ℂ)
  let C : (L : ℕ) → Matrix (Fin (n + L)) (Fin n) ℂ := fun L => Matrix.of fun α j =>
    Fin.addCases (fun i : Fin n => ζ j ^ (i : ℕ))
      (fun l : Fin L => ((Real.sqrt (n / 3) / Real.sqrt (l + 1) : ℝ) : ℂ) *
        (ζ j)⁻¹ ^ ((l : ℕ) + 1)) α
  have hBC : ∀ L k j, (B L * C L) k j =
      ζ j ^ (k : ℕ) + ∑ l ∈ range L, β k l * (ζ j)⁻¹ ^ (l + 1) := by
    intro L k j
    rw [Matrix.mul_apply, Fin.sum_univ_add, ← Fin.sum_univ_eq_sum_range]
    simp only [B, C, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, mem_univ, ite_true]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : (Real.sqrt (l + 1) / Real.sqrt (n / 3)) *
        (Real.sqrt (n / 3) / Real.sqrt (l + 1)) = 1 := by
      have : Real.sqrt ((l : ℝ) + 1) ≠ 0 := by positivity
      have : Real.sqrt ((n : ℝ) / 3) ≠ 0 := by positivity
      field_simp
    calc _ = β k l * (((Real.sqrt (l + 1) / Real.sqrt (n / 3)) *
          (Real.sqrt (n / 3) / Real.sqrt (l + 1)) : ℝ) : ℂ) * (ζ j)⁻¹ ^ ((l : ℕ) + 1) := by
          push_cast; ring
      _ = _ := by rw [h1, Complex.ofReal_one, mul_one]
  have hbound : ∀ L, ‖(B L * C L).det‖ ^ 2 ≤ 16 ^ n * (n : ℝ) ^ n := by
    intro L
    have h := norm_det_mul_sq_le (B L) (C L) (fun k => 1 + 3 * (k : ℕ) / n)
      (Fin.addCases (fun i : Fin n => Real.exp ((i : ℕ) / n))
        fun l : Fin L => n / (3 * ((l : ℕ) + 1)) * Real.exp (-(((l : ℕ) + 1) / n)))
      (fun α => by
        refine Fin.addCases (fun i => ?_) (fun l => ?_) α
        · simp only [Fin.addCases_left]; positivity
        · simp only [Fin.addCases_right]; positivity)
      (fun k => by
        rw [Fin.sum_univ_add]
        simp only [B, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
        have h1 : ∑ i : Fin n, ‖(if k = i then (1 : ℂ) else 0)‖ ^ 2 = 1 := by
          simp [apply_ite]
        have h2 : ∀ l : Fin L, ‖β k l * ((Real.sqrt (l + 1) / Real.sqrt (n / 3) : ℝ) : ℂ)‖ ^ 2 =
            3 / n * (((l : ℕ) + 1) * ‖β k l‖ ^ 2) := by
          intro l
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
            Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp
        rw [h1, Finset.sum_congr rfl fun l _ => h2 l, ← Finset.mul_sum,
          Fin.sum_univ_eq_sum_range (fun l => ((l : ℝ) + 1) * ‖β k l‖ ^ 2)]
        have h3 := mul_le_mul_of_nonneg_left (hβ k L) (show (0 : ℝ) ≤ 3 / n by positivity)
        rw [show 3 * ((k : ℕ) : ℝ) / n = 3 / n * k by ring]
        linarith)
      (fun α => by
        refine Fin.addCases (fun i => ?_) (fun l => ?_) α
        · simp only [C, Matrix.of_apply, Fin.addCases_left, hζ2]
          simp
        · simp only [C, Matrix.of_apply, Fin.addCases_right]
          have h1 : ∀ j, ‖((Real.sqrt (n / 3) / Real.sqrt (l + 1) : ℝ) : ℂ) *
              (ζ j)⁻¹ ^ ((l : ℕ) + 1)‖ ^ 2 =
              n / (3 * ((l : ℕ) + 1)) * Real.exp (-(((l : ℕ) + 1) / n)) := by
            intro j
            rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
              Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), inv_pow, norm_inv,
              inv_pow, hζ2, Real.exp_neg]
            push_cast
            field_simp
          rw [Finset.sum_congr rfl fun j _ => h1 j]
          simp)
    refine h.trans ?_
    rw [Fin.prod_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    rw [Fin.prod_univ_eq_prod_range (fun k => (1 + 3 * (k : ℝ) / n)),
      Fin.prod_univ_eq_prod_range (fun k => (1 + Real.exp ((k : ℝ) / n))),
      Fin.prod_univ_eq_prod_range
        (fun l => (1 + n / (3 * ((l : ℝ) + 1)) * Real.exp (-(((l : ℝ) + 1) / n))))]
    have := mul_le_mul_of_nonneg_right (products_le n hn L) (show 0 ≤ (n : ℝ) ^ n by positivity)
    linarith
  have hlim : Tendsto (fun L => ‖(B L * C L).det‖ ^ 2) atTop (𝓝 (‖A.det‖ ^ 2)) := by
    have h1 : Tendsto (fun L => B L * C L) atTop (𝓝 A) := by
      refine tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.2 fun j => ?_
      simp_rw [hBC]
      have := (hA k j).tendsto_sum_nat.const_add (ζ j ^ (k : ℕ))
      rwa [add_sub_cancel] at this
    exact (((continuous_id.matrix_det).tendsto A).comp h1).norm.pow 2
  exact le_of_tendsto' hlim hbound

/-- Theorem 2 for points in a connected set `E` inside the lemniscate `|p| < 1`, where the zeros
of the monic polynomial `p` lie in `E`. -/
theorem lemniscate_bound {E : Set ℂ} (hE : IsCompact E) (hEc : IsPreconnected E) {m : ℕ}
    (hm : 1 ≤ m) (x : Fin m → ℂ) (hx : ∀ i, x i ∈ E)
    (hp : ∀ z ∈ E, ‖(rootPoly x).eval z‖ < 1) {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ)
    (hz : ∀ i, z i ∈ E) : pairProduct z ≤ 16 ^ n * (n : ℝ) ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨f, hf, hinj, him, hpf, hlim⟩ := exists_exterior_map hE hEc hm x hx hp
  have hpd := rootPoly_natDegree x
  have hdeg : 0 < (rootPoly x).degree := Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)
  choose F B hFm hFd hB hFB using exists_faber hf hlim
  choose β hβs hβ using fun k => area_inequality hm hpd hf hinj him hpf (F k)
    (E := fun u => u * B k u) (k := k) (differentiableOn_id.mul (hB k)) (by simp) (hFB k)
  set r := Real.exp (1 / (2 * n)) with hr
  have hr1 : 1 < r := Real.one_lt_exp_iff.2 (by positivity)
  obtain ⟨z', hz', hle⟩ := exists_level_points hdeg z (ρ := r ^ m)
    fun i => (hp _ (hz i)).trans (one_lt_pow₀ hr1 (by omega))
  have hex : ∀ j, ∃ ζ ∈ exterior, f ζ = z' j := by
    intro j
    have : z' j ∈ outside (rootPoly x) := by
      change 1 < ‖(rootPoly x).eval (z' j)‖
      rw [hz' j]; exact one_lt_pow₀ hr1 (by omega)
    rwa [← him] at this
  choose ζ hζ hfζ using hex
  have hζr : ∀ j, ‖ζ j‖ = r := by
    intro j
    have h1 := hz' j
    rw [← hfζ j, hpf _ (hζ j), norm_pow] at h1
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) (by omega)).1 h1
  refine hle.trans ?_
  rw [pairProduct_eq_det z' (fun k => F k) (fun k => hFd k) (fun k => hFm k), ← Matrix.det_transpose]
  refine det_bound hn ζ hζr (fun k => β k) (fun k L => hβ k L) _ fun k j => ?_
  simp only [Matrix.transpose_apply, Matrix.of_apply, ← hfζ j]
  exact hβs k _ (hζ j)

lemma pairProduct_smul {n : ℕ} (t : ℂ) (w : Fin n → ℂ) :
    pairProduct (fun i => t * w i) = ‖t‖ ^ (n * (n - 1)) * pairProduct w := by
  unfold pairProduct
  simp_rw [← mul_sub, norm_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, mul_comm n]

/-- The scaled version of `lemniscate_bound`. -/
theorem lemniscate_bound_scaled {E : Set ℂ} (hE : IsCompact E) (hEc : IsPreconnected E) {m : ℕ}
    (hm : 1 ≤ m) (x : Fin m → ℂ) (hx : ∀ i, x i ∈ E) {R : ℝ} (hR : 0 < R)
    (hp : ∀ z ∈ E, ∏ i, ‖z - x i‖ < R ^ m) {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ)
    (hz : ∀ i, z i ∈ E) : pairProduct z ≤ 16 ^ n * (n : ℝ) ^ n * R ^ (n * (n - 1)) := by
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hcont : Continuous fun z : ℂ => (R : ℂ)⁻¹ * z := continuous_const.mul continuous_id
  have h := lemniscate_bound (hE.image hcont) (hEc.image _ hcont.continuousOn) hm
    (fun i => (R : ℂ)⁻¹ * x i) (fun i => ⟨_, hx i, rfl⟩) (by
      rintro _ ⟨w, hw, rfl⟩
      rw [rootPoly_eval, norm_prod]
      simp_rw [← mul_sub, norm_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le]
      rw [inv_pow, inv_mul_lt_iff₀ (by positivity), mul_one]
      exact hp w hw) hn (fun i => (R : ℂ)⁻¹ * z i) (fun i => ⟨_, hz i, rfl⟩)
  rw [pairProduct_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le, inv_pow,
    inv_mul_le_iff₀ (by positivity)] at h
  linarith

lemma pairProduct_pos {n : ℕ} {w : Fin n → ℂ} (hw : Function.Injective w) : 0 < pairProduct w :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ hj =>
    norm_pos_iff.2 (sub_ne_zero.2 fun h => Finset.ne_of_mem_erase hj (hw h).symm)

lemma discriminant_pos_of_infinite {E : Set ℂ} (hE : IsCompact E) (hinf : E.Infinite) (n : ℕ) :
    0 < discriminant E n := by
  obtain ⟨s, hs, hcard⟩ := hinf.exists_subset_card_eq n
  have hw : Function.Injective fun i : Fin n => ((s.equivFinOfCardEq hcard).symm i : ℂ) :=
    Subtype.val_injective.comp (Equiv.injective _)
  exact (pairProduct_pos hw).trans_le (pairProduct_le hE _ fun i => hs (Subtype.coe_prop _))

/-- **Theorem 2.** For every connected compact set `E` in the plane and every `n ≥ 2` we have
`Δ_n(E) ≤ 16 ^ n * n ^ n * capacity E ^ (n (n - 1))`. -/
theorem theorem_two {E : Set ℂ} (hE : IsCompact E) (hEc : IsConnected E) {n : ℕ} (hn : 2 ≤ n) :
    discriminant E n ≤ 16 ^ n * (n : ℝ) ^ n * capacity E ^ (n * (n - 1)) := by
  have hκ := capacity_nonneg E
  by_cases hsub : E.Subsingleton
  · refine discriminant_le (by positivity) fun w hw => ?_
    have h0 : pairProduct w = 0 := by
      have h01 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp
      refine Finset.prod_eq_zero (mem_univ (⟨0, by omega⟩ : Fin n))
        (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h01, mem_univ _⟩) ?_)
      rw [hsub (hw ⟨0, by omega⟩) (hw ⟨1, by omega⟩), sub_self, norm_zero]
    rw [h0]; positivity
  have hinf : E.Infinite :=
    fun hfin => hsub (hEc.isPreconnected.isDiscrete_iff_subsingleton.1 hfin.isDiscrete)
  have key : ∀ R, capacity E < R →
      discriminant E n ≤ 16 ^ n * (n : ℝ) ^ n * R ^ (n * (n - 1)) := by
    intro R hR
    have hR0 : 0 < R := hκ.trans_lt hR
    obtain ⟨N, hN, hdN⟩ := exists_diameter_lt E hR
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    obtain ⟨x, hx, hxE⟩ := exists_zeros hE m (by omega) (discriminant_pos_of_infinite hE hinf _)
      hEc.nonempty
    refine discriminant_le (by positivity) fun w hw => ?_
    refine lemniscate_bound_scaled hE hEc.isPreconnected (by omega) x hx hR0 (fun z hz => ?_)
      (by omega) w hw
    exact (hxE z hz).trans_lt (pow_lt_pow_left₀ hdN (diameter_nonneg _ _) (by omega))
  have hlim : Tendsto (fun R : ℝ => 16 ^ n * (n : ℝ) ^ n * R ^ (n * (n - 1)))
      (𝓝[>] capacity E) (𝓝 (16 ^ n * (n : ℝ) ^ n * capacity E ^ (n * (n - 1)))) :=
    ((by fun_prop : Continuous fun R : ℝ => 16 ^ n * (n : ℝ) ^ n * R ^ (n * (n - 1))).tendsto
      _).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun R hR => key R hR)

end

end DiscriminantsAndCapacity
