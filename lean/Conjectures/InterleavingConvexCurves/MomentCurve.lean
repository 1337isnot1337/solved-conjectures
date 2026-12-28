import Conjectures.InterleavingConvexCurves.Curves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# The lower bound on the moment curve

Theorem 2 of the written proof and the remarks after it. On the moment curve of `ℝ^d` there are a
set `A` of `⌊3d/2⌋ - 1` points and three sets, each with one point in every one of the `⌊3d/2⌋` open
arcs into which `A` cuts the curve, whose convex hulls have no common point.
-/

open Real Set

namespace InterleavingConvexCurves

/-- The moment curve `t ↦ (t, t², …, t^d)`. -/
noncomputable def momentCurve (d : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => t ^ ((i : ℕ) + 1)

@[simp] lemma momentCurve_apply (d : ℕ) (t : ℝ) (i : Fin d) :
    momentCurve d t i = t ^ ((i : ℕ) + 1) := rfl

lemma momentCurve_injective {d : ℕ} (hd : 1 ≤ d) : Function.Injective (momentCurve d) := by
  intro s t h
  have := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z ⟨0, hd⟩) h
  simpa using this

lemma continuous_momentCurve (d : ℕ) : Continuous (momentCurve d) := by
  unfold momentCurve
  exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)

/-- The moment curve is a convex curve. -/
theorem momentCurve_isConvexCurve {d : ℕ} (hd : 1 ≤ d) : IsConvexCurve d univ (momentCurve d) where
  interval := ordConnected_univ
  continuousOn := (continuous_momentCurve d).continuousOn
  injOn := (momentCurve_injective hd).injOn
  hyperplane := by
    classical
    intro f hf
    let p : Polynomial ℝ := Polynomial.C (f 0) +
      ∑ i : Fin d, Polynomial.C (f.linear (EuclideanSpace.single i 1)) * Polynomial.X ^ ((i : ℕ) + 1)
    have hev : ∀ t, p.eval t = f (momentCurve d t) := by
      intro t
      rw [affine_apply]
      simp only [p, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, momentCurve_apply]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hdeg : p.natDegree ≤ d := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans i.2
    have hp : p ≠ 0 := by
      intro h0
      apply hf
      have hc : ∀ j : Fin d, f.linear (EuclideanSpace.single j 1) = 0 := by
        intro j
        have h1 : p.coeff ((j : ℕ) + 1) = 0 := by rw [h0]; simp
        simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
          Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          add_left_inj] at h1
        simpa [Fin.val_inj, eq_comm] using h1
      ext z
      have h2 := affine_apply f z
      have h3 := f.linear_apply_vsub z 0
      simp only [hc, mul_zero, Finset.sum_const_zero, add_zero] at h2
      simp only [vsub_eq_sub, sub_zero] at h3
      rw [h3, h2]
      simp
    have hsub : momentCurve d '' univ ∩ {z | f z = 0} ⊆ momentCurve d '' p.roots.toFinset := by
      rintro _ ⟨⟨t, -, rfl⟩, ht⟩
      refine ⟨t, ?_, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp,
        Polynomial.IsRoot.def, hev]
      exact ht
    calc _ ≤ _ := Set.encard_le_encard hsub
      _ ≤ _ := Set.encard_image_le _ _
      _ = (p.roots.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ d := by
        exact_mod_cast (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hdeg)

/-! ### The parameter `-cot θ` -/

/-- The parameter `u = -cot θ`. -/
noncomputable def par (θ : ℝ) : ℝ := -(cos θ / sin θ)

lemma par_lt {θ φ : ℝ} (h0 : 0 < θ) (h : θ < φ) (h1 : φ < π) : par θ < par φ := by
  have s1 : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (h.trans h1)
  have s2 : 0 < sin φ := sin_pos_of_pos_of_lt_pi (h0.trans h) h1
  have s3 : 0 < sin (φ - θ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have : par φ - par θ = sin (φ - θ) / (sin θ * sin φ) := by
    unfold par; rw [sin_sub]; field_simp; ring
  have h2 : 0 < par φ - par θ := by rw [this]; positivity
  linarith

/-! ### The three functions -/

/-- The cube root of unity `exp (-2πi/3)`. -/
noncomputable def om : ℂ := (Complex.exp (2 * π * Complex.I / 3))⁻¹

lemma om_sum : ∑ i : Fin 3, om ^ (i : ℕ) = 0 := by
  have h : IsPrimitiveRoot om 3 := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).inv
  rw [Fin.sum_univ_eq_sum_range fun i => om ^ i]
  exact h.geom_sum_eq_zero (by norm_num)

/-- The polynomial `(-u + i)^d`. -/
noncomputable def pol (d : ℕ) : Polynomial ℂ := (-Polynomial.X + Polynomial.C Complex.I) ^ d

lemma pol_natDegree (d : ℕ) : (pol d).natDegree ≤ d := by
  unfold pol
  refine (Polynomial.natDegree_pow_le).trans ?_
  have : (-Polynomial.X + Polynomial.C Complex.I : Polynomial ℂ).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (by simp)
  nlinarith

/-- The affine function `f_i` with `f_i (u, …, u^d) = -Re (ω^i (-u + √-1)^d)`. -/
noncomputable def fn (d : ℕ) (i : Fin 3) : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ _ (-(om ^ (i : ℕ) * (pol d).coeff 0).re) +
    (∑ j : Fin d, (-(om ^ (i : ℕ) * (pol d).coeff ((j : ℕ) + 1)).re) •
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).toLinearMap).toAffineMap

lemma fn_apply (d : ℕ) (i : Fin 3) (z : EuclideanSpace ℝ (Fin d)) :
    fn d i z = -(om ^ (i : ℕ) * (pol d).coeff 0).re +
      ∑ j : Fin d, (-(om ^ (i : ℕ) * (pol d).coeff ((j : ℕ) + 1)).re) * z j := by
  simp [fn]

lemma fn_sum (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) : ∑ i, fn d i z = 0 := by
  have h : ∀ c : ℂ, ∑ i : Fin 3, -(om ^ (i : ℕ) * c).re = 0 := by
    intro c
    rw [Finset.sum_neg_distrib, ← Complex.re_sum, ← Finset.sum_mul, om_sum]
    simp
  simp only [fn_apply, Finset.sum_add_distrib, h, zero_add]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_mul, h, zero_mul]

lemma fn_moment (d : ℕ) (i : Fin 3) (t : ℝ) :
    fn d i (momentCurve d t) = -(om ^ (i : ℕ) * (-(t : ℂ) + Complex.I) ^ d).re := by
  have h1 : (-(t : ℂ) + Complex.I) ^ d = ∑ n ∈ Finset.range (d + 1), (pol d).coeff n * (t : ℂ) ^ n := by
    rw [← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (pol_natDegree d))]
    simp [pol]
  have h2 : ∀ (c : ℂ) (n : ℕ), (om ^ (i : ℕ) * (c * (t : ℂ) ^ n)).re = (om ^ (i : ℕ) * c).re * t ^ n := by
    intro c n
    rw [← mul_assoc, ← Complex.ofReal_pow, Complex.re_mul_ofReal]
  rw [fn_apply, h1, Finset.mul_sum, Complex.re_sum, Finset.sum_range_succ', neg_add, add_comm]
  simp only [h2, pow_zero, mul_one, momentCurve_apply]
  rw [← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range
    fun n => -((om ^ (i : ℕ) * (pol d).coeff (n + 1)).re * t ^ (n + 1))]
  simp only [neg_mul]

lemma fn_par (d : ℕ) (i : Fin 3) {θ : ℝ} (h : 0 < sin θ) :
    fn d i (momentCurve d (par θ)) = -cos (d * θ - 2 * π * (i : ℕ) / 3) / sin θ ^ d := by
  have hs : (sin θ : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have h1 : -((par θ : ℝ) : ℂ) + Complex.I = Complex.exp (θ * Complex.I) / (sin θ : ℝ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    unfold par
    push_cast at hs ⊢
    field_simp
  have h2 : om ^ (i : ℕ) * (Complex.exp (θ * Complex.I) / (sin θ : ℝ)) ^ d
      = Complex.exp (((d * θ - 2 * π * (i : ℕ) / 3 : ℝ) : ℂ) * Complex.I) / ((sin θ ^ d : ℝ) : ℂ) := by
    rw [om, ← Complex.exp_neg, ← Complex.exp_nat_mul, div_pow, ← Complex.exp_nat_mul,
      ← mul_div_assoc, ← Complex.exp_add]
    push_cast
    congr 2
    ring
  rw [fn_moment, h1, h2, Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re, neg_div]

/-! ### Theorem 2 -/

/-- The offset of the chosen point in an arc, by the residue of `k - i` modulo `3`. -/
noncomputable def offset (n : ℕ) : ℝ := π / 12 * (7 - 3 * n)

/-- The angle `θ` of the point of `B_i` in the arc `k`. -/
noncomputable def ang (d : ℕ) (i : Fin 3) (k : ℕ) : ℝ :=
  (2 * π * k / 3 + offset ((k + 3 - i) % 3)) / d

lemma offset_mem (n : ℕ) (hn : n < 3) : 0 < offset n ∧ offset n < 2 * π / 3 := by
  have := pi_pos
  unfold offset
  interval_cases n <;> norm_num <;> constructor <;> linarith

lemma cos_ang_neg (i : Fin 3) (k : ℕ) :
    cos (2 * π * k / 3 + offset ((k + 3 - i) % 3) - 2 * π * (i : ℕ) / 3) < 0 := by
  have hpi := pi_pos
  set n := (k + 3 - i) % 3 with hn
  set q := (k + 3 - i) / 3 with hq
  have hn3 : n < 3 := Nat.mod_lt _ (by norm_num)
  have hk : k + 3 - i = 3 * q + n := by omega
  have hk' : (k : ℝ) + 3 - (i : ℕ) = 3 * q + n := by
    have : (i : ℕ) ≤ k + 3 := by omega
    have h2 : k + 3 = 3 * q + n + i := by omega
    have h3 : ((k + 3 : ℕ) : ℝ) = ((3 * q + n + i : ℕ) : ℝ) := by rw [h2]
    push_cast at h3
    linarith
  have e : 2 * π * k / 3 + offset n - 2 * π * (i : ℕ) / 3
      = (2 * π * n / 3 + offset n) + q * (2 * π) - 2 * π := by
    have : (k : ℝ) = 3 * q + n - 3 + (i : ℕ) := by linarith
    rw [this]; ring
  rw [e, cos_sub_two_pi, cos_add_nat_mul_two_pi]
  apply cos_neg_of_pi_div_two_lt_of_lt
  · unfold offset
    interval_cases n <;> norm_num <;> linarith
  · unfold offset
    interval_cases n <;> norm_num <;> linarith

/-- **Theorem 2 in parameters.** There are `⌊3d/2⌋ - 1` parameters `a 0 < a 1 < …` and, for
`i = 0, 1, 2`, one parameter `u i k` in each of the `⌊3d/2⌋` open intervals into which they cut the
real line, such that the convex hulls of the three sets of points on the moment curve with these
parameters have no common point. -/
theorem moment_curve_lower_bound_param {d : ℕ} (hd : 1 ≤ d) :
    ∃ (a : Fin (3 * d / 2 - 1) → ℝ) (u : Fin 3 → Fin (3 * d / 2) → ℝ), StrictMono a ∧
      (∀ i (k : Fin (3 * d / 2)) (l : Fin (3 * d / 2 - 1)), ((l : ℕ) < k → a l < u i k) ∧ ((k : ℕ) ≤ l → u i k < a l)) ∧
      ⋂ i, convexHull ℝ (range fun k => momentCurve d (u i k)) = ∅ := by
  have hpi := pi_pos
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set m := 3 * d / 2 with hm
  have hm2 : (2 * m : ℝ) ≤ 3 * d := by
    have : 2 * m ≤ 3 * d := by omega
    exact_mod_cast this
  -- the ends of the arcs
  let e : ℕ → ℝ := fun l => 2 * π * l / 3 / d
  have he0 : ∀ l : ℕ, 0 < l → 0 < e l := by
    intro l hl
    have : (0 : ℝ) < l := by exact_mod_cast hl
    simp only [e]; positivity
  have hemono : ∀ l l' : ℕ, l ≤ l' → e l ≤ e l' := by
    intro l l' h
    have : (l : ℝ) ≤ l' := by exact_mod_cast h
    simp only [e]; gcongr
  have hestrict : ∀ l l' : ℕ, l < l' → e l < e l' := by
    intro l l' h
    have : (l : ℝ) < l' := by exact_mod_cast h
    simp only [e]; gcongr
  have hem : e m ≤ π := by
    simp only [e]
    rw [div_le_iff₀ hd0]
    nlinarith
  have hang : ∀ (i : Fin 3) (k : ℕ), e k < ang d i k ∧ ang d i k < e (k + 1) := by
    intro i k
    obtain ⟨h1, h2⟩ := offset_mem ((k + 3 - i) % 3) (Nat.mod_lt _ (by norm_num))
    simp only [e, ang]
    constructor
    · gcongr; linarith
    · gcongr; push_cast; linarith
  have hpos : ∀ (i : Fin 3) (k : Fin m), 0 < ang d i k ∧ ang d i k < π := by
    intro i k
    obtain ⟨h1, h2⟩ := hang i k
    refine ⟨lt_of_le_of_lt ?_ h1, h2.trans_le ((hemono _ _ k.2).trans hem)⟩
    simp only [e]; positivity
  refine ⟨fun l => par (e (l + 1)), fun i k => par (ang d i k), ?_, ?_, ?_⟩
  · intro l l' h
    refine par_lt (he0 _ (by omega)) (hestrict _ _ (by simpa using h)) ?_
    have : e (l' + 1) < e m := hestrict _ _ (by have := l'.2; omega)
    linarith
  · intro i k l
    constructor
    · intro h
      exact par_lt (he0 _ (by omega)) ((hemono _ _ h).trans_lt (hang i k).1) (hpos i k).2
    · intro h
      refine par_lt (hpos i k).1 ((hang i k).2.trans_le (hemono _ _ (by omega))) ?_
      have : e (l + 1) < e m := hestrict _ _ (by have := l.2; omega)
      linarith
  · rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hxi : ∀ i, 0 < fn d i x := by
      intro i
      have hsub : convexHull ℝ (range fun k : Fin m => momentCurve d (par (ang d i k)))
          ⊆ {z | 0 < fn d i z} := by
        refine convexHull_min ?_ ((convex_Ioi (0 : ℝ)).affine_preimage (fn d i))
        rintro _ ⟨k, rfl⟩
        have hs := sin_pos_of_pos_of_lt_pi (hpos i k).1 (hpos i k).2
        change 0 < fn d i (momentCurve d (par (ang d i k)))
        rw [fn_par d i hs]
        have h1 : (d : ℝ) * ang d i k = 2 * π * (k : ℕ) / 3 + offset (((k : ℕ) + 3 - i) % 3) := by
          unfold ang; field_simp
        rw [h1]
        have := cos_ang_neg i k
        have h2 : 0 < sin (ang d i k) ^ d := by positivity
        exact div_pos (by linarith) h2
      exact hsub (Set.mem_iInter.1 hx i)
    have h0 := fn_sum d x
    have h1 : 0 < ∑ i, fn d i x := Finset.sum_pos (fun i _ => hxi i) Finset.univ_nonempty
    linarith

/-- `B` has a point in every open arc into which the set `A` cuts the curve `γ : ℝ → F`: from every
point of the curve outside `A` one can move along the curve to a point of `B` without meeting `A`.
The two unbounded arcs are included. -/
def MeetsAllArcs {F : Type*} (γ : ℝ → F) (A B : Set F) : Prop :=
  ∀ t, γ t ∉ A → ∃ u, γ u ∈ B ∧ ∀ s ∈ uIcc t u, γ s ∉ A

/-- **Theorem 2.** For every `d ≥ 1` there are a set `A` of `⌊3d/2⌋ - 1` points on the moment curve
and three sets `B 0`, `B 1`, `B 2` of `⌊3d/2⌋` points on it, each interleaving with `A` and with a
point in every one of the open arcs into which `A` cuts the curve, such that the convex hulls of the
three sets have no common point. -/
theorem moment_curve_lower_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ (A : Finset (EuclideanSpace ℝ (Fin d))) (B : Fin 3 → Finset (EuclideanSpace ℝ (Fin d))),
      A.card = 3 * d / 2 - 1 ∧ (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ range (momentCurve d) ∧
      (∀ i, (B i).card = 3 * d / 2 ∧ Interleaving univ (momentCurve d) A (B i) ∧
        MeetsAllArcs (momentCurve d) A (B i)) ∧
      ⋂ i, convexHull ℝ (B i : Set (EuclideanSpace ℝ (Fin d))) = ∅ := by
  classical
  obtain ⟨a, u, ha, hau, hempty⟩ := moment_curve_lower_bound_param hd
  have hinj := momentCurve_injective hd
  have hu : ∀ i, StrictMono (u i) := by
    intro i k k' h
    have h' : (k : ℕ) < k' := h
    have hl : (k : ℕ) < 3 * d / 2 - 1 := by have := k'.2; omega
    exact ((hau i k ⟨k, hl⟩).2 le_rfl).trans ((hau i k' ⟨k, hl⟩).1 h')
  refine ⟨Finset.univ.image fun l => momentCurve d (a l),
    fun i => Finset.univ.image fun k => momentCurve d (u i k), ?_, ?_, fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (Finset.card_image_of_injective _ (hinj.comp ha.injective)).trans (Finset.card_fin _)
  · intro z hz
    simp only [Finset.coe_image, Finset.coe_univ, image_univ] at hz
    obtain ⟨l, rfl⟩ := hz
    exact mem_range_self _
  · exact (Finset.card_image_of_injective _ (hinj.comp (hu i).injective)).trans (Finset.card_fin _)
  · simp only [Interleaving, Finset.coe_image, Finset.coe_univ, image_univ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro _ ⟨l, rfl⟩; exact mem_range_self _
    · rintro _ ⟨l, rfl⟩; exact mem_range_self _
    · rintro s - t - hst ⟨l, hl⟩ ⟨l', hl'⟩
      obtain rfl := hinj hl
      obtain rfl := hinj hl'
      have hll : (l : ℕ) < l' := ha.lt_iff_lt.1 hst
      refine ⟨u i ⟨l + 1, by omega⟩, ⟨(hau i _ l).1 (by simp), (hau i _ l').2 (by simpa using hll)⟩,
        mem_range_self _⟩
    · rintro s - t - hst ⟨k, hk⟩ ⟨k', hk'⟩
      obtain rfl := hinj hk
      obtain rfl := hinj hk'
      have hkk : (k : ℕ) < k' := (hu i).lt_iff_lt.1 hst
      have hl : (k : ℕ) < 3 * d / 2 - 1 := by have := k'.2; omega
      exact ⟨a ⟨k, hl⟩, ⟨(hau i k ⟨k, hl⟩).2 le_rfl, (hau i k' ⟨k, hl⟩).1 hkk⟩, mem_range_self _⟩
  · intro t ht
    simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range, not_exists] at ht ⊢
    have hta : ∀ l, a l ≠ t := fun l h => ht l (by rw [h])
    -- the number of the arc that contains `t`
    have hk : ∃ k : Fin (3 * d / 2), ∀ l : Fin (3 * d / 2 - 1), (l : ℕ) < k ↔ a l < t := by
      let Q : ℕ → Prop := fun k => ∀ l : Fin (3 * d / 2 - 1), (l : ℕ) < k → a l < t
      set k := Nat.findGreatest Q (3 * d / 2 - 1) with hkdef
      have hQ : Q k := Nat.findGreatest_spec (P := Q) (m := 0) (Nat.zero_le _) (by intro l hl; omega)
      have hk1 : k ≤ 3 * d / 2 - 1 := Nat.findGreatest_le _
      refine ⟨⟨k, by omega⟩, fun l => ⟨hQ l, fun hl => ?_⟩⟩
      by_contra hcon
      have h1 : Q (l + 1) := fun l' hl' =>
        (ha.monotone (show l' ≤ l from Nat.lt_succ_iff.1 hl')).trans_lt hl
      have h2 : (l : ℕ) + 1 ≤ k := Nat.le_findGreatest (by have := l.2; omega) h1
      exact hcon (by simp only; omega)
    obtain ⟨k, hk⟩ := hk
    refine ⟨u i k, ⟨k, rfl⟩, fun s hs l hl => ?_⟩
    obtain rfl := hinj hl
    rcases lt_or_ge (l : ℕ) k with h | h
    · have h1 := (hk l).1 h
      have h2 := (hau i k l).1 h
      exact absurd hs.1 (not_le.2 (lt_min h1 h2))
    · have h1 : t < a l := lt_of_le_of_ne (not_lt.1 fun h' => absurd ((hk l).2 h') (not_lt.2 h))
        (hta l).symm
      have h2 := (hau i k l).2 h
      exact absurd hs.2 (not_le.2 (max_lt h1 h2))
  · simpa using hempty

/-- The statement of Lemma 2.2 of Alon et al. fails for `j = ⌊3d/2⌋ - 1` and sets `B` of size
`j + 1`: there is a set `A` of `j` points on the moment curve such that no point lies in the convex
hulls of all sets of `j + 1` points interleaving with `A`. -/
theorem no_common_point_succ {d : ℕ} (hd : 1 ≤ d) :
    ∃ A : Finset (EuclideanSpace ℝ (Fin d)), A.card = 3 * d / 2 - 1 ∧
      (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ range (momentCurve d) ∧
      ∀ x, ∃ B : Finset (EuclideanSpace ℝ (Fin d)), B.card = (3 * d / 2 - 1) + 1 ∧
        Interleaving univ (momentCurve d) A B ∧
        x ∉ convexHull ℝ (B : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨A, B, hA, hA', hB, hempty⟩ := moment_curve_lower_bound hd
  refine ⟨A, hA, hA', fun x => ?_⟩
  have hx : x ∉ ⋂ i, convexHull ℝ (B i : Set (EuclideanSpace ℝ (Fin d))) := by simp [hempty]
  rw [Set.mem_iInter, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  exact ⟨B i, by rw [(hB i).1]; omega, (hB i).2.1, hi⟩

/-- The same with sets `B` of size `j`: for `j = ⌊3d/2⌋ - 1` there is a set `A` of `j` points on the
moment curve such that no point lies in the convex hulls of all sets of `j` points interleaving with
`A`. The sets are those of Theorem 2 without their leftmost points. -/
theorem no_common_point_same {d : ℕ} (hd : 1 ≤ d) :
    ∃ A : Finset (EuclideanSpace ℝ (Fin d)), A.card = 3 * d / 2 - 1 ∧
      (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ range (momentCurve d) ∧
      ∀ x, ∃ B : Finset (EuclideanSpace ℝ (Fin d)), B.card = 3 * d / 2 - 1 ∧
        Interleaving univ (momentCurve d) A B ∧
        x ∉ convexHull ℝ (B : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  obtain ⟨a, u, ha, hau, hempty⟩ := moment_curve_lower_bound_param hd
  have hinj := momentCurve_injective hd
  let v : Fin 3 → Fin (3 * d / 2 - 1) → ℝ := fun i k => u i ⟨k + 1, by omega⟩
  have hv : ∀ i k l, (l ≤ k → a l < v i k) ∧ (k < l → v i k < a l) := fun i k l =>
    ⟨fun h => (hau i _ l).1 (Nat.lt_succ_of_le h), fun h => (hau i _ l).2 h⟩
  have hvm : ∀ i, StrictMono (v i) := fun i k k' h =>
    ((hv i k k').2 h).trans ((hv i k' k').1 le_rfl)
  refine ⟨Finset.univ.image fun l => momentCurve d (a l), ?_, ?_, fun x => ?_⟩
  · exact (Finset.card_image_of_injective _ (hinj.comp ha.injective)).trans (Finset.card_fin _)
  · intro z hz
    simp only [Finset.coe_image, Finset.coe_univ, image_univ] at hz
    obtain ⟨l, rfl⟩ := hz
    exact mem_range_self _
  · have hx : x ∉ ⋂ i, convexHull ℝ (range fun k => momentCurve d (u i k)) := by simp [hempty]
    rw [Set.mem_iInter, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    refine ⟨Finset.univ.image fun k => momentCurve d (v i k), ?_, ?_, fun h => hi ?_⟩
    · exact (Finset.card_image_of_injective _ (hinj.comp (hvm i).injective)).trans (Finset.card_fin _)
    · simp only [Interleaving, Finset.coe_image, Finset.coe_univ, image_univ]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro _ ⟨l, rfl⟩; exact mem_range_self _
      · rintro _ ⟨l, rfl⟩; exact mem_range_self _
      · rintro s - t - hst ⟨l, hl⟩ ⟨l', hl'⟩
        obtain rfl := hinj hl
        obtain rfl := hinj hl'
        exact ⟨v i l, ⟨(hv i l l).1 le_rfl, (hv i l l').2 (ha.lt_iff_lt.1 hst)⟩, mem_range_self _⟩
      · rintro s - t - hst ⟨k, hk⟩ ⟨k', hk'⟩
        obtain rfl := hinj hk
        obtain rfl := hinj hk'
        exact ⟨a k', ⟨(hv i k k').2 ((hvm i).lt_iff_lt.1 hst), (hv i k' k').1 le_rfl⟩,
          mem_range_self _⟩
    · refine convexHull_mono ?_ h
      simp only [Finset.coe_image, Finset.coe_univ, image_univ]
      rintro _ ⟨k, rfl⟩
      exact ⟨_, rfl⟩

end InterleavingConvexCurves
