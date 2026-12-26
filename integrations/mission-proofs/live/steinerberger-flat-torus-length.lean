import Mathlib
import Definitions.Def_Prove2MeSteinerbergerFlatTorusLength

open Prove2MeSteinerbergerFlatTorusLength

open scoped BigOperators

set_option autoImplicit false

namespace FlatTorusAux

open UnitAddTorus Filter

abbrev T (d : ℕ) := UnitAddTorus (Fin d)

/-- the closed one-parameter line -/
noncomputable def ln {d : ℕ} (v : Fin d → ℤ) (t : ℝ) : T d :=
  fun i => ((t * (v i : ℝ) : ℝ) : UnitAddCircle)

lemma ln_cont {d : ℕ} (v : Fin d → ℤ) : Continuous (ln v) := by
  unfold ln
  exact continuous_pi fun i =>
    (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_id.mul continuous_const)

noncomputable def A {d : ℕ} (v : Fin d → ℤ) (F : T d → ℂ) (z : T d) : ℂ :=
  ∫ t in (0 : ℝ)..1, F (z + ln v t)

lemma A_cont {d : ℕ} (v : Fin d → ℤ) {F : T d → ℂ} (hF : Continuous F) :
    Continuous (A v F) := by
  unfold A
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hF.comp (continuous_fst.add ((ln_cont v).comp continuous_snd))

lemma line_int {d : ℕ} (v : Fin d → ℤ) {F : T d → ℂ} (hF : Continuous F) (z : T d) :
    IntervalIntegrable (fun t => F (z + ln v t)) MeasureTheory.volume 0 1 :=
  (hF.comp (continuous_const.add (ln_cont v))).intervalIntegrable _ _

lemma A_add {d : ℕ} (v : Fin d → ℤ) {F G : T d → ℂ} (hF : Continuous F) (hG : Continuous G) :
    A v (fun z => F z + G z) = fun z => A v F z + A v G z := by
  funext z
  exact intervalIntegral.integral_add (line_int v hF z) (line_int v hG z)

lemma A_smul {d : ℕ} (v : Fin d → ℤ) (c : ℂ) (F : T d → ℂ) :
    A v (fun z => c * F z) = fun z => c * A v F z := by
  funext z
  exact intervalIntegral.integral_const_mul _ _

lemma A_sub {d : ℕ} (v : Fin d → ℤ) {F G : T d → ℂ} (hF : Continuous F) (hG : Continuous G)
    (z : T d) : A v (fun z => F z - G z) z = A v F z - A v G z :=
  intervalIntegral.integral_sub (line_int v hF z) (line_int v hG z)

lemma A_bound {d : ℕ} (v : Fin d → ℤ) {F : T d → ℂ} {C : ℝ} (h : ∀ z, ‖F z‖ ≤ C) (z : T d) :
    ‖A v F z‖ ≤ C := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t => F (z + ln v t)) (C := C) (fun t _ => h _)
  simpa [A] using this

lemma mF_add {d : ℕ} (k : Fin d → ℤ) (z w : T d) :
    mFourier k (z + w) = mFourier k z * mFourier k w := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [fourier_apply, smul_add, AddCircle.toCircle_add]

lemma mF_ln {d : ℕ} (k v : Fin d → ℤ) (t : ℝ) :
    mFourier k (ln v t) = Complex.exp ((2 * Real.pi * Complex.I * ((k ⬝ᵥ v : ℤ) : ℂ)) * t) := by
  simp only [mFourier, ContinuousMap.coe_mk, ln, fourier_coe_apply, ← Complex.exp_sum]
  congr 1
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

lemma A_mF {d : ℕ} (k v : Fin d → ℤ) :
    A v (mFourier k) = fun z => if k ⬝ᵥ v = 0 then mFourier k z else 0 := by
  funext z
  simp only [A, mF_add, mF_ln]
  rw [intervalIntegral.integral_const_mul]
  split_ifs with h
  · simp [h]
  · have hc : (2 * Real.pi * Complex.I * ((k ⬝ᵥ v : ℤ) : ℂ)) ≠ 0 := by
      have : ((k ⬝ᵥ v : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h
      exact mul_ne_zero Complex.two_pi_I_ne_zero this
    rw [integral_exp_mul_complex hc]
    have : Complex.exp ((2 * Real.pi * Complex.I * ((k ⬝ᵥ v : ℤ) : ℂ)) * (1 : ℝ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨k ⬝ᵥ v, by push_cast; ring⟩
    rw [this]
    simp

/-- one direction of the sequence absorbs all the others along the ultrafilter -/
lemma exists_absorb {d : ℕ} (v : ℕ → Fin d → ℤ) (U : Ultrafilter ℕ) :
    ∃ J : ℕ, ∀ k : Fin d → ℤ, k ⬝ᵥ v J ≠ 0 → ∀ᶠ j in (U : Filter ℕ), k ⬝ᵥ v j ≠ 0 := by
  let L : Submodule ℤ (Fin d → ℤ) :=
    { carrier := {k | ∀ᶠ j in (U : Filter ℕ), k ⬝ᵥ v j = 0}
      add_mem' := by
        intro a b ha hb
        filter_upwards [ha, hb] with j h1 h2
        rw [add_dotProduct, h1, h2, add_zero]
      zero_mem' := by simp
      smul_mem' := by
        intro c a ha
        filter_upwards [ha] with j h1
        rw [smul_dotProduct, h1, smul_zero] }
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian L
  have h1 : ∀ᶠ j in (U : Filter ℕ), ∀ k ∈ S, k ⬝ᵥ v j = 0 := by
    rw [Filter.eventually_all_finset]
    intro k hk
    have : k ∈ L := hS ▸ Submodule.subset_span hk
    exact this
  obtain ⟨J, hJ⟩ := h1.exists
  refine ⟨J, fun k hk => ?_⟩
  have h2 : k ∉ L := by
    intro hkL
    apply hk
    rw [← hS] at hkL; clear hk
    induction hkL using Submodule.span_induction with
    | mem x hx => exact hJ x hx
    | zero => simp
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]
  exact Ultrafilter.eventually_not.mpr h2

lemma absorb_span {d : ℕ} (v : ℕ → Fin d → ℤ) (U : Ultrafilter ℕ) (J : ℕ)
    (hJ : ∀ k : Fin d → ℤ, k ⬝ᵥ v J ≠ 0 → ∀ᶠ j in (U : Filter ℕ), k ⬝ᵥ v j ≠ 0)
    (P : C(T d, ℂ)) (hP : P ∈ Submodule.span ℂ (Set.range (mFourier (d := Fin d)))) :
    ∀ᶠ j in (U : Filter ℕ), A (v j) (A (v J) P) = A (v j) P := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    by_cases h : k ⬝ᵥ v J = 0
    · refine Eventually.of_forall fun j => ?_
      rw [A_mF k (v J)]
      simp [h]
    · filter_upwards [hJ k h] with j hj
      rw [A_mF k (v J), A_mF k (v j)]
      funext z
      simp [h, hj, A]
  | zero =>
    refine Eventually.of_forall fun j => ?_
    funext z
    simp [A]
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy] with j h1 h2
    have e : ((x + y : C(T d, ℂ)) : T d → ℂ) = fun z => x z + y z := rfl
    rw [e, A_add _ x.continuous y.continuous,
      A_add _ (A_cont _ x.continuous) (A_cont _ y.continuous),
      A_add _ x.continuous y.continuous, h1, h2]
  | smul c x _ hx =>
    filter_upwards [hx] with j h1
    have e : ((c • x : C(T d, ℂ)) : T d → ℂ) = fun z => c * x z := rfl
    rw [e, A_smul, A_smul, A_smul, h1]

lemma torus_max {d : ℕ} (hd : 1 ≤ d) (F : C(T d, ℂ)) :
    ∃ (z : T d) (v : Fin d → ℤ), v ≠ 0 ∧
      ∀ (y : T d) (w : Fin d → ℤ), w ≠ 0 → ‖A w F y‖ ≤ ‖A v F z‖ := by
  let V : Set ℝ := {r | ∃ (y : T d) (w : Fin d → ℤ), w ≠ 0 ∧ r = ‖A w F y‖}
  have hne : V.Nonempty := by
    refine ⟨_, 0, Pi.single ⟨0, hd⟩ 1, ?_, rfl⟩
    intro h
    have := congrFun h ⟨0, hd⟩
    simp at this
  have hbd : BddAbove V := by
    refine ⟨‖F‖, ?_⟩
    rintro r ⟨y, w, _, rfl⟩
    exact A_bound w F.norm_coe_le_norm y
  obtain ⟨u, -, hu, huV⟩ := exists_seq_tendsto_sSup hne hbd
  choose y v hv0 huv using huV
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨J, hJ⟩ := exists_absorb v U
  obtain ⟨z, -, hz⟩ := (isCompact_univ (X := T d)).exists_isMaxOn Set.univ_nonempty
    ((A_cont (v J) F.continuous).norm.continuousOn)
  have hz' : ∀ q, ‖A (v J) F q‖ ≤ ‖A (v J) F z‖ := fun q => hz (Set.mem_univ q)
  refine ⟨z, v J, hv0 J, fun q w hw => ?_⟩
  refine (le_csSup hbd ⟨q, w, hw, rfl⟩).trans ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hFc : F ∈ closure ((Submodule.span ℂ (Set.range (mFourier (d := Fin d))) :
      Submodule ℂ C(T d, ℂ)) : Set C(T d, ℂ)) := by
    have h := span_mFourier_closure_eq_top (d := Fin d)
    rw [← Submodule.topologicalClosure_coe, h]
    trivial
  obtain ⟨P, hP, hFP⟩ := Metric.mem_closure_iff.mp hFc (ε / 2) (half_pos hε)
  have hd1 : ∀ q, ‖F q - P q‖ ≤ ε / 2 := fun q => by
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist q).trans hFP.le
  refine le_of_tendsto (hu.mono_left hU) ?_
  filter_upwards [absorb_span v U J hJ P hP] with j hj
  rw [huv j]
  have c1 := A_cont (v J) F.continuous
  have c2 := A_cont (v J) P.continuous
  have e1 : ‖A (v j) F (y j) - A (v j) P (y j)‖ ≤ ε / 2 := by
    rw [← A_sub _ F.continuous P.continuous]
    exact A_bound _ hd1 _
  have e2 : ‖A (v j) (A (v J) F) (y j) - A (v j) (A (v J) P) (y j)‖ ≤ ε / 2 := by
    rw [← A_sub _ c1 c2]
    refine A_bound _ (fun q => ?_) _
    rw [← A_sub _ F.continuous P.continuous]
    exact A_bound _ hd1 _
  have e3 : ‖A (v j) (A (v J) F) (y j)‖ ≤ ‖A (v J) F z‖ := A_bound _ hz' _
  rw [hj] at e2
  have e4 : A (v j) F (y j) = (A (v j) F (y j) - A (v j) P (y j))
      - (A (v j) (A (v J) F) (y j) - A (v j) P (y j)) + A (v j) (A (v J) F) (y j) := by ring
  rw [e4]
  refine (norm_add_le _ _).trans ?_
  have := norm_sub_le (A (v j) F (y j) - A (v j) P (y j))
    (A (v j) (A (v J) F) (y j) - A (v j) P (y j))
  linarith

/-- the projection to the torus -/
noncomputable def pr {d : ℕ} (x : Fin d → ℝ) : T d := fun i => ((x i : ℝ) : UnitAddCircle)

lemma pr_quot {d : ℕ} : IsOpenQuotientMap (pr (d := d)) :=
  IsOpenQuotientMap.piMap (f := fun (_ : Fin d) (r : ℝ) => (r : UnitAddCircle))
    (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)

lemma exists_lift {d : ℕ} (f : Coordinates d → ℝ) (hf : Continuous f) (hP : Periodic f) :
    ∃ F : C(T d, ℂ), ∀ x, F (pr x) = (f x : ℂ) := by
  have key : ∀ x y : Fin d → ℝ, pr x = pr y → f x = f y := by
    intro x y h
    have h1 : ∀ i, ∃ n : ℤ, x i = y i + n := by
      intro i
      have := congrFun h i
      simp only [pr] at this
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp this)
      refine ⟨-n, ?_⟩
      simp only [zsmul_eq_mul, mul_one] at hn
      push_cast
      linarith
    choose n hn using h1
    rw [← hP y n]
    congr 1
    funext i
    exact hn i
  let G : T d → ℂ := fun z => (f (Function.surjInv pr_quot.surjective z) : ℂ)
  have hG : ∀ x, G (pr x) = (f x : ℂ) := fun x => by
    simp only [G]
    rw [key _ x (Function.surjInv_eq pr_quot.surjective (pr x))]
  refine ⟨⟨G, ?_⟩, hG⟩
  rw [pr_quot.isQuotientMap.continuous_iff]
  have : G ∘ pr = fun x => (f x : ℂ) := funext hG
  rw [this]
  exact Complex.continuous_ofReal.comp hf

lemma avg_eq {d : ℕ} (f : Coordinates d → ℝ) (F : C(T d, ℂ)) (hF : ∀ x, F (pr x) = (f x : ℂ))
    (x : Coordinates d) (v : Direction d) : A v F (pr x) = (average f x v : ℂ) := by
  unfold A average
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [← hF]
  congr 1

lemma avg_mul {d : ℕ} (f : Coordinates d → ℝ) (hf : Continuous f) (hP : Periodic f)
    (x : Coordinates d) (v w : Direction d) (g : ℤ) (hg : g ≠ 0) (h : ∀ i, v i = g * w i) :
    average f x v = average f x w := by
  unfold average
  let H : ℝ → ℝ := fun t => f (fun i => x i + t * (w i : ℝ))
  have hHc : Continuous H := by
    apply hf.comp
    fun_prop
  have hHp : Function.Periodic H 1 := by
    intro t
    simp only [H]
    rw [← hP (fun i => x i + t * (w i : ℝ)) w]
    congr 1
    funext i
    ring
  have e1 : (fun t : ℝ => f (fun i => x i + t * (v i : ℝ))) = fun t => H (t * (g : ℝ)) := by
    funext t
    simp only [H]
    congr 1
    funext i
    rw [h i]
    push_cast
    ring
  have hg' : (g : ℝ) ≠ 0 := by exact_mod_cast hg
  rw [e1, intervalIntegral.integral_comp_mul_right H hg']
  have := hHp.intervalIntegral_add_zsmul_eq g 0 (fun a b => hHc.intervalIntegrable a b)
  simp only [zero_add, zsmul_eq_mul, mul_one] at this
  rw [zero_mul, one_mul, this, smul_eq_mul, inv_mul_cancel_left₀ hg']

lemma exists_primitive {d : ℕ} (v : Direction d) (hv : v ≠ 0) :
    ∃ (g : ℤ) (w : Direction d), g ≠ 0 ∧ Primitive w ∧ ∀ i, v i = g * w i := by
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hv
  obtain ⟨w, hw, hw1⟩ := Finset.extract_gcd v (s := Finset.univ) ⟨i0, Finset.mem_univ _⟩
  have hw' : ∀ i, v i = Finset.univ.gcd v * w i := fun i => hw i (Finset.mem_univ i)
  refine ⟨Finset.univ.gcd v, w, ?_, ⟨?_, ?_⟩, hw'⟩
  · intro h0
    apply hi0
    rw [hw' i0, h0, zero_mul]
    rfl
  · rintro rfl
    apply hi0
    rw [hw' i0]
    simp
  · intro g hg
    have : g ∣ 1 := hw1 ▸ Finset.dvd_gcd fun i _ => hg i
    exact Int.isUnit_iff.mp (isUnit_of_dvd_one this)

end FlatTorusAux

open FlatTorusAux in
theorem solution (d : ℕ) (hd : 1 ≤ d) (f : Coordinates d → ℝ) (hf : Continuous f) (hP : Periodic f) :
    ∃ x : Coordinates d, ∃ v : Direction d, Primitive v ∧ Maximizes f x v := by
  obtain ⟨F, hF⟩ := exists_lift f hf hP
  obtain ⟨z, v, hv, hmax⟩ := torus_max hd F
  obtain ⟨x, rfl⟩ := pr_quot.surjective z
  obtain ⟨g, w, hg, hw, hvw⟩ := exists_primitive v hv
  refine ⟨x, w, hw, hw.1, fun y u hu => ?_⟩
  have := hmax (pr y) u hu
  rw [avg_eq f F hF, avg_eq f F hF, Complex.norm_real, Complex.norm_real,
    avg_mul f hf hP x v w g hg hvw] at this
  exact this
