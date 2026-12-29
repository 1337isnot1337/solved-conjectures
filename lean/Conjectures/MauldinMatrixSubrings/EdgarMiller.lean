import Conjectures.MauldinMatrixSubrings.Projection
import Mathlib.RingTheory.NonUnitalSubring.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The theorem of Edgar and Miller

An analytic subring of the real or complex field, one of whose finite Cartesian powers has positive
Hausdorff dimension, is a real linear subspace. For the reals it is therefore the whole field.
The proof follows G. A. Edgar and C. Miller, *Borel subrings of the reals*.
-/

namespace MauldinMatrixSubrings

open Set MeasureTheory Filter Topology Metric Module
open scoped ENNReal NNReal Pointwise

noncomputable section

section pow

variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]

theorem pi_closedBall_le {μ : Measure V} [IsProbabilityMeasure μ] {d : ℝ} {C : ℝ≥0∞}
    (hb : ∀ (x : V) (r : ℝ), 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal (r ^ d)) (j : ℕ)
    (x : Fin j → V) {r : ℝ} (hr : 0 < r) :
    Measure.pi (fun _ : Fin j => μ) (closedBall x r) ≤ C ^ j * ENNReal.ofReal (r ^ (j * d)) := by
  rw [closedBall_pi x hr.le, Measure.pi_pi]
  refine (Finset.prod_le_prod fun i _ => hb (x i) r hr).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
    ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast (r ^ d), ← Real.rpow_mul hr.le,
    mul_comm d]

end pow

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

/-- A finite Cartesian power of a set. -/
def cpow (E : Set 𝕜) (n : ℕ) : Set (Fin n → 𝕜) := {x | ∀ i, x i ∈ E}

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem analyticSet_cpow {E : Set 𝕜} (hE : AnalyticSet E) (n : ℕ) : AnalyticSet (cpow E n) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · have : cpow E 0 = univ := by ext x; simp [cpow]
    rw [this]; exact isClosed_univ.analyticSet
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have e : cpow E n = ⋂ i, (fun x : Fin n → 𝕜 => x i) ⁻¹' E := by ext x; simp [cpow]
    rw [e]
    exact AnalyticSet.iInter fun i => hE.preimage (continuous_apply i)

theorem analyticSet_inter {X : Type*} [TopologicalSpace X] [T2Space X] {s t : Set X}
    (hs : AnalyticSet s) (ht : AnalyticSet t) : AnalyticSet (s ∩ t) := by
  rw [inter_eq_iInter]
  exact AnalyticSet.iInter fun b => by cases b <;> assumption

/-- Some linear functional maps a power of `E` onto the field. -/
theorem exists_dotp_surj (E : NonUnitalSubring 𝕜) (hE : AnalyticSet (E : Set 𝕜)) {k : ℕ}
    (h : 0 < dimH (cpow (E : Set 𝕜) k)) :
    ∃ (n : ℕ) (θ : Fin n → 𝕜), ∀ t, ∃ a ∈ cpow (E : Set 𝕜) n, dotp θ a = t := by
  obtain ⟨d, hd0, hd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  obtain ⟨K, hKE, hK, μ, hμ, hμK, C, hC, hb⟩ := exists_frostman_ball (analyticSet_cpow hE k) hd0'
    (by rwa [ENNReal.ofReal_coe_nnreal])
  have hk : 0 < k := by
    rcases k.eq_zero_or_pos with rfl | hk
    · rw [dimH_subsingleton (fun x _ y _ => Subsingleton.elim x y)] at h
      exact absurd h (lt_irrefl _)
    · exact hk
  obtain ⟨j, hj⟩ := exists_nat_gt ((finrank ℝ 𝕜 : ℝ) / d)
  rw [div_lt_iff₀ hd0'] at hj
  have hj0 : 0 < j := by
    rcases j.eq_zero_or_pos with rfl | hj0
    · have : (0 : ℝ) ≤ finrank ℝ 𝕜 := by positivity
      simp at hj; linarith
    · exact hj0
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = j * k := ⟨j * k - 1, Nat.sub_add_cancel (Nat.mul_pos hj0 hk)⟩
  let e : Fin (n + 1) ≃ Fin j × Fin k := (finCongr hn).trans finProdFinEquiv.symm
  let flat : (Fin j → Fin k → 𝕜) → (Fin (n + 1) → 𝕜) := fun x i => x (e i).1 (e i).2
  have hflat : Continuous flat := by fun_prop
  set P := Measure.pi (fun _ : Fin j => μ) with hP
  have hprob : IsProbabilityMeasure (P.map flat) :=
    (Measure.isProbabilityMeasure_map_iff hflat.measurable.aemeasurable).2 inferInstance
  have hK' : IsCompact (flat '' (univ.pi fun _ => K)) :=
    (isCompact_univ_pi fun _ => hK).image hflat
  have hnull : P.map flat (flat '' (univ.pi fun _ => K))ᶜ = 0 := by
    rw [Measure.map_apply hflat.measurable hK'.measurableSet.compl]
    refine measure_mono_null (t := (univ.pi fun _ => K)ᶜ)
      (fun x hx hxK => hx (mem_image_of_mem _ hxK)) ?_
    rw [prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ => hK.measurableSet), Measure.pi_pi]
    refine Finset.prod_eq_one fun _ _ => ?_
    rwa [← prob_compl_eq_zero_iff hK.measurableSet]
  have hball : BallBound (P.map flat) (j * d) := by
    refine ⟨C ^ j, by finiteness, fun y r hr => ?_⟩
    rw [Measure.map_apply hflat.measurable measurableSet_closedBall]
    refine le_trans (measure_mono ?_) (pi_closedBall_le hb j (fun a b => y (e.symm (a, b))) hr)
    intro x hx
    refine (dist_pi_le_iff hr.le).2 fun a => (dist_pi_le_iff hr.le).2 fun b => ?_
    have := (dist_le_pi_dist (flat x) y (e.symm (a, b))).trans hx
    simpa [flat] using this
  obtain ⟨θ, hθ⟩ := exists_dotp_image_pos hK' hnull hj hball
  refine ⟨n + 1, θ, ?_⟩
  have hcont : Continuous (dotp θ) := by unfold dotp; fun_prop
  have hnhds := Measure.sub_mem_nhds_zero_of_addHaar_pos_ne_top Measure.addHaar _
    (hK'.image hcont).measurableSet hθ (hK'.image hcont).measure_lt_top.ne
  have hsub : flat '' (univ.pi fun _ => K) ⊆ cpow (E : Set 𝕜) (n + 1) := by
    rintro _ ⟨x, hx, rfl⟩ i
    exact hKE (hx (e i).1 (mem_univ _)) (e i).2
  intro t
  have hlim : Tendsto (fun N : ℕ => t * ((N : 𝕜) + 1)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := 𝕜)).comp (tendsto_add_atTop_nat 1)
    simpa using this.const_mul t
  obtain ⟨N, hN⟩ := (hlim.eventually hnhds).exists
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩ := hN
  refine ⟨(N + 1) • (x - y), fun i => ?_, ?_⟩
  · exact nsmul_mem (sub_mem (hsub hx i) (hsub hy i)) _
  · have h1 : dotp θ ((N + 1) • (x - y)) = ((N : 𝕜) + 1) * dotp θ (x - y) := by
      simp only [dotp, Finset.mul_sum, Pi.smul_apply, nsmul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
    have hN0 : ((N : 𝕜) + 1) ≠ 0 := by exact_mod_cast N.succ_ne_zero
    rw [h1, dotp_sub, show dotp θ x - dotp θ y = t * ((N : 𝕜) + 1)⁻¹ from hxy]
    field_simp

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- With the fewest variables the functional is injective on the power of the ring. -/
theorem exists_dotp_bij (E : NonUnitalSubring 𝕜)
    (h : ∃ (n : ℕ) (θ : Fin n → 𝕜), ∀ t, ∃ a ∈ cpow (E : Set 𝕜) n, dotp θ a = t) :
    ∃ (n : ℕ) (θ : Fin (n + 1) → 𝕜), (∀ t, ∃ a ∈ cpow (E : Set 𝕜) (n + 1), dotp θ a = t) ∧
      InjOn (dotp θ) (cpow (E : Set 𝕜) (n + 1)) := by
  classical
  obtain ⟨θ, hθ⟩ := Nat.find_spec h
  have hmin := fun m => Nat.find_min (m := m) h
  generalize Nat.find h = n at θ hθ hmin
  cases n with
  | zero =>
    obtain ⟨a, -, ha⟩ := hθ 1
    simp [dotp] at ha
  | succ n =>
    refine ⟨n, θ, hθ, fun a ha b hb hab => ?_⟩
    by_contra hne
    set c := a - b with hc
    have hcE : c ∈ cpow (E : Set 𝕜) (n + 1) := fun i => sub_mem (ha i) (hb i)
    have hc0 : dotp θ c = 0 := by rw [hc, dotp_sub, hab, sub_self]
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (sub_eq_zero.1 (funext hcon))
    refine hmin n n.lt_succ_self ⟨fun j => θ (i.succAbove j), fun t => ?_⟩
    obtain ⟨x, hx, hxt⟩ := hθ (t / c i)
    refine ⟨fun j => c i * x (i.succAbove j) - x i * c (i.succAbove j), fun j =>
      sub_mem (mul_mem (hcE i) (hx _)) (mul_mem (hx i) (hcE _)), ?_⟩
    have h1 : c i * dotp θ x - x i * dotp θ c = t := by
      rw [hxt, hc0, mul_zero, sub_zero, mul_div_cancel₀ _ hi]
    rw [← h1, dotp, dotp, dotp, Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove (fun l => θ l * c l) i,
      mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, add_sub_add_comm, ← Finset.sum_sub_distrib,
      show c i * (θ i * x i) - x i * (θ i * c i) = 0 by ring, zero_add]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- **Edgar–Miller.** An analytic subring with a power of positive dimension is a real subspace. -/
theorem edgar_miller (E : NonUnitalSubring 𝕜) (hE : AnalyticSet (E : Set 𝕜)) {k : ℕ}
    (h : 0 < dimH (cpow (E : Set 𝕜) k)) (r : ℝ) {x : 𝕜} (hx : x ∈ E) : r • x ∈ E := by
  obtain ⟨n, θ, hsurj, hinj⟩ := exists_dotp_bij E (exists_dotp_surj E hE h)
  choose ψ hψE hψ using hsurj
  have hcont : Continuous (dotp θ) := by unfold dotp; fun_prop
  have hadd : ∀ a b : Fin (n + 1) → 𝕜, dotp θ (a + b) = dotp θ a + dotp θ b := fun a b => by
    simp [dotp, mul_add, Finset.sum_add_distrib]
  have huniq : ∀ a ∈ cpow (E : Set 𝕜) (n + 1), ψ (dotp θ a) = a := fun a ha =>
    hinj (hψE _) ha (hψ _)
  let Ψ : 𝕜 →+ (Fin (n + 1) → 𝕜) := AddMonoidHom.mk' ψ fun s t => by
    refine hinj (hψE _) (fun i => add_mem (hψE s i) (hψE t i)) ?_
    rw [hψ, hadd, hψ, hψ]
  have himg : ∀ S : Set (Fin (n + 1) → 𝕜), ψ ⁻¹' S = dotp θ '' (cpow (E : Set 𝕜) (n + 1) ∩ S) := by
    intro S; ext t; constructor
    · exact fun ht => ⟨ψ t, ⟨hψE t, ht⟩, hψ t⟩
    · rintro ⟨a, ⟨ha, haS⟩, rfl⟩
      rw [mem_preimage, huniq a ha]; exact haS
  have hmeas : Measurable Ψ := by
    intro S hS
    refine AnalyticSet.measurableSet_of_compl ?_ ?_
    · rw [show (Ψ : 𝕜 → _) ⁻¹' S = _ from himg S]
      exact (analyticSet_inter (analyticSet_cpow hE _) hS.analyticSet).image_of_continuous hcont
    · rw [← preimage_compl, show (Ψ : 𝕜 → _) ⁻¹' Sᶜ = _ from himg Sᶜ]
      exact (analyticSet_inter (analyticSet_cpow hE _) hS.compl.analyticSet).image_of_continuous hcont
  have hΨ : Continuous Ψ := MeasureTheory.Measure.AddMonoidHom.continuous_of_measurable Ψ hmeas
  have hv : (fun _ => x) ∈ cpow (E : Set 𝕜) (n + 1) := fun _ => hx
  have h1 : Ψ (r • dotp θ fun _ => x) = r • Ψ (dotp θ fun _ => x) := map_real_smul Ψ hΨ r _
  have h2 : Ψ (dotp θ fun _ => x) = fun _ => x := huniq _ hv
  have h3 := hψE (r • dotp θ fun _ => x) 0
  rw [show ψ (r • dotp θ fun _ => x) = _ from h1, h2] at h3
  exact h3

/-- **Edgar–Miller** for the reals: a proper analytic subring has dimension zero in every finite
power. -/
theorem edgar_miller_real (E : NonUnitalSubring ℝ) (hE : AnalyticSet (E : Set ℝ)) {k : ℕ}
    (h : 0 < dimH (cpow (E : Set ℝ) k)) : (E : Set ℝ) = univ := by
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ E, x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine h.ne' (dimH_subsingleton fun a ha b hb => funext fun i => ?_)
    rw [hcon _ (ha i), hcon _ (hb i)]
  refine eq_univ_of_forall fun t => ?_
  have := edgar_miller E hE h (t / x) hx
  rwa [smul_eq_mul, div_mul_cancel₀ _ hx0] at this

/-- **Edgar–Miller** for the complex numbers: an analytic subring one of whose finite powers has
positive dimension is the real line or the whole field. -/
theorem edgar_miller_complex (E : NonUnitalSubring ℂ) (hE : AnalyticSet (E : Set ℂ)) {k : ℕ}
    (h : 0 < dimH (cpow (E : Set ℂ) k)) :
    (E : Set ℂ) = range ((↑) : ℝ → ℂ) ∨ (E : Set ℂ) = univ := by
  have hs : ∀ (r : ℝ) {x : ℂ}, x ∈ E → (r : ℂ) * x ∈ E := fun r x hx => by
    simpa using edgar_miller E hE h r hx
  by_cases hreal : ∀ x ∈ E, x.im = 0
  · left
    obtain ⟨x, hx, hx0⟩ : ∃ x ∈ E, x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine h.ne' (dimH_subsingleton fun a ha b hb => funext fun i => ?_)
      rw [hcon _ (ha i), hcon _ (hb i)]
    have hxr : x = (x.re : ℂ) := by apply Complex.ext <;> simp [hreal x hx]
    ext z; constructor
    · intro hz; exact ⟨z.re, by apply Complex.ext <;> simp [hreal z hz]⟩
    · rintro ⟨t, rfl⟩
      have hre : (x.re : ℂ) ≠ 0 := hxr ▸ hx0
      have := hs (t / x.re) hx
      rw [hxr] at this
      push_cast at this
      rwa [Complex.ofReal_re, div_mul_cancel₀ _ hre] at this
  · right
    push Not at hreal
    obtain ⟨x, hx, him⟩ := hreal
    -- `x` and `x²` span the plane over the reals
    refine eq_univ_of_forall fun z => ?_
    have hx2 := mul_mem hx hx
    have hN : x.re ^ 2 + x.im ^ 2 ≠ 0 := by positivity
    set β : ℝ := (x.re * z.im / x.im - z.re) / (x.re ^ 2 + x.im ^ 2) with hβ
    set α : ℝ := z.im / x.im - 2 * x.re * β with hα
    have e1 : β * (x.re ^ 2 + x.im ^ 2) = x.re * z.im / x.im - z.re := div_mul_cancel₀ _ hN
    have key : z = (α : ℂ) * x + (β : ℂ) * (x * x) := by
      apply Complex.ext
      · rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.mul_re, hα]
        linear_combination e1
      · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.mul_im, hα]
        field_simp; ring
    rw [key]
    exact add_mem (hs _ hx) (hs _ hx2)

end

end MauldinMatrixSubrings
