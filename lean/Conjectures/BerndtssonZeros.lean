import Conjectures.BerndtssonZeros.Hardy
import Conjectures.BerndtssonZeros.Muntz

/-!
# Zeros close to the reals: Berndtsson's conjecture and the sharp exponent

Let `T(K) = {x + iy : x ∈ K}` be the tube over an open convex cone `K ⊆ ℝⁿ`, `n ≥ 2`, and let
`K' ⋐ K` be a smaller cone. For a plurisubharmonic function `u` with Riesz measure `μ = Δu` consider

  `∫_{x ∈ K', |x| ≥ 1, |y| < t(|x|)} |x|⁻ⁿ t(|x|)⁻⁽ⁿ⁻¹⁾ dμ`.        (1)

* `berndtsson_conjecture_false` (Theorem 1): (1) diverges for a bounded analytic function and all
  admissible `t`.
* `berndtsson_false_half_planes`: the example on a product of half-planes, with zeros at real
  points all of whose coordinates but one are integers.
* `shells_sq_summable` (Theorem 2): the squares of the dyadic parts `s_k` of (1) have a finite sum.
* `shells_lower_bound` (Addition to Theorem 1) and `exponent_two_sharp`: the exponent `2` is sharp.
* `zero_of_vanishing_on_separated` and `uniqueness_exponent_sharp` (Corollary 1).
* `muntz_lattice` (Corollary 2) and `muntz_counterexample` (Corollary 3).
-/

open MeasureTheory Set Filter Topology unitInterval
open scoped ENNReal

namespace BerndtssonZeros

variable {n : ℕ} {K K' : Set (Fin n → ℝ)}

/-- `F` is analytic with `|F| ≤ 1` in `T(K)`, not identically zero, and real on `K`. -/
structure Example (K : Set (Fin n → ℝ)) (F : (Fin n → ℂ) → ℂ) : Prop where
  analytic : DifferentiableOn ℂ F (Tube K)
  bounded : ∀ z ∈ Tube K, ‖F z‖ ≤ 1
  ne_zero : ∃ z ∈ Tube K, F z ≠ 0
  real : ∀ x ∈ K, (F (cpx x 0)).im = 0

/-- For such `F` the function `log |F|` belongs to the class `P(K)`, and it has a Riesz measure. -/
theorem Example.classP (hK : IsOpenConvexCone K) {F : (Fin n → ℂ) → ℂ} (h : Example K F) :
    ClassP K (logAbs F) ∧ ∃ μ, IsRieszMeasure (logAbs F) (Tube K) μ := by
  have hP := classP_logAbs hK.isOpen h.analytic h.bounded h.ne_zero
  exact ⟨hP, exists_riesz (isOpen_tube hK.isOpen) (convex_tube hK.convex).isPreconnected hP.psh
    hP.ne_bot⟩

lemma Geo.example' {A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)} {r C : ℝ} (h : Geo K K' A r C) {q : Par}
    {i₀ i₁ : Fin n} (h01 : i₀ ≠ i₁) (hq : 6 * q.η ≤ r) : Example K (FF q A i₀ i₁) :=
  ⟨h.diff, fun z _ => norm_FF_le z, h.ne_zero h01 hq, fun _ hx => h.real hx⟩

/-- **Addition to Theorem 1.** For every sequence `κ_j > 0` with `∑ κ_j² < ∞` there is a bounded
analytic function such that for every admissible `t` the dyadic parts of (1) satisfy
`s_{k_j} ≥ c κ_j` for large `j`, with `c > 0` and `k_1 < k_2 < ⋯`. It vanishes on a separated set
`E ⊆ K'` whose numbers of points in the dyadic shells have the same lower bound. -/
theorem shells_lower_bound (hn : 2 ≤ n) (hK : IsOpenConvexCone K) (hL : ContainsNoLine (closure K))
    (hK' : WellInside K' K) {κ : ℕ → ℝ} (hκ : ∀ j, 0 < κ j) (hs : Summable fun j => κ j ^ 2) :
    ∃ F, Example K F ∧
      (∀ t, Admissible t → ∀ μ, IsRieszMeasure (logAbs F) (Tube K) μ →
        ∃ c > 0, ∃ k : ℕ → ℕ, StrictMono k ∧
          ∀ᶠ j in atTop, ENNReal.ofReal (c * κ j) ≤ shell μ K' t (k j)) ∧
      ∃ E ⊆ K', (∀ a ∈ E, F (cpx a 0) = 0) ∧
        (∃ h > 0, ∀ a ∈ E, ∀ b ∈ E, a ≠ b → h ≤ euc (a - b)) ∧
        (∀ k : ℕ, {a ∈ E | 2 ^ k ≤ euc a ∧ euc a < 2 ^ (k + 1)}.Finite) ∧
        ∃ c > 0, ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ j, c * κ j ≤ shellCount E (k j) / 2 ^ (k j * n) := by
  obtain ⟨A, r, C, h⟩ := exists_geo (by omega) hK hL hK'
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  obtain ⟨q, hq, h1, E, e1, -, e3, -, -, e6, e7, e8⟩ := counterexample h hK hK' (by omega) h01 hκ hs
  have hC : 0 < C := one_pos.trans_le h.C_ge
  refine ⟨_, h.example' h01 hq, h1, E, e1, e3, ⟨1 / C, by positivity, fun a ha b hb hab => ?_⟩, e7, e8⟩
  rw [div_le_iff₀ hC, mul_comm]
  have := h.le₁ (a - b)
  rw [map_sub] at this
  exact (e6 a ha b hb hab).trans this

/-- **Theorem 1.** Berndtsson's convergence condition (1) fails for a bounded analytic function,
for all admissible `t` at the same time. The function vanishes on a separated set `E` of real points
in `K'` with `∑ |a|⁻ⁿ = ∞`. -/
theorem berndtsson_conjecture_false (hn : 2 ≤ n) (hK : IsOpenConvexCone K)
    (hL : ContainsNoLine (closure K)) (hK' : WellInside K' K) :
    ∃ F, Example K F ∧
      (∀ t, Admissible t → ∀ μ, IsRieszMeasure (logAbs F) (Tube K) μ → convIntegral μ K' t = ⊤) ∧
      ∃ E ⊆ K', (∀ a ∈ E, F (cpx a 0) = 0) ∧
        (∃ h > 0, ∀ a ∈ E, ∀ b ∈ E, a ≠ b → h ≤ euc (a - b)) ∧
        ¬ Summable fun a : E => (euc (a : Fin n → ℝ) ^ n)⁻¹ := by
  obtain ⟨s1, s2, s3⟩ := harmonic_seq
  obtain ⟨F, hF, h1, E, e1, e2, e3, e4, c, hc, k, hk, hle⟩ := shells_lower_bound hn hK hL hK' s1 s2
  refine ⟨F, hF, fun t ht μ hμ => ?_, E, e1, e2, e3, not_summable_points e4 s1 hc hk hle s3⟩
  obtain ⟨c, hc, k, hk, hle⟩ := h1 t ht μ hμ
  have := tsum_shell_top (p := 1) s1 hc one_pos hk hle (by simpa only [Real.rpow_one] using s3)
  simp only [ENNReal.rpow_one] at this
  exact top_le_iff.1 (this ▸ tsum_shell_le hK'.isOpen ht.mono)

/-- The constant function `1` is admissible. -/
theorem admissible_one : Admissible fun _ => 1 where
  pos := fun _ _ => one_pos
  mono := fun _ _ _ _ _ => le_rfl
  tendsto := by simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
  doubling := ⟨1, fun _ _ => by simp⟩

/-- A cone around the diagonal. -/
lemma wellInside_diagonal (n : ℕ) :
    WellInside {x : Fin n → ℝ | ∀ i j, x i < 2 * x j} (orthant n) where
  isOpen := by
    have : {x : Fin n → ℝ | ∀ i j, x i < 2 * x j} = ⋂ i, ⋂ j, {x | x i < 2 * x j} := by ext; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (by fun_prop) (by fun_prop)
  nonempty := ⟨fun _ => 1, fun _ _ => by norm_num⟩
  smul_mem := fun s hs x hx i j => by
    have := hx i j
    simp only [Pi.smul_apply, smul_eq_mul]; nlinarith
  closure_subset := by
    rintro x ⟨hx, hx0⟩
    have hc : IsClosed {x : Fin n → ℝ | ∀ i j, x i ≤ 2 * x j} := by
      have : {x : Fin n → ℝ | ∀ i j, x i ≤ 2 * x j} = ⋂ i, ⋂ j, {x | x i ≤ 2 * x j} := by ext; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le (by fun_prop) (by fun_prop)
    have h1 : ∀ i j, x i ≤ 2 * x j :=
      closure_minimal (s := {x : Fin n → ℝ | ∀ i j, x i < 2 * x j})
        (fun y hy i j => (hy i j).le) hc hx
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h; exact hx0 (funext h)
    have h2 : 0 < x i := lt_of_le_of_ne (by linarith [h1 i i]) hi.symm
    exact fun j => by linarith [h1 i j]

/-- **The example on a product of half-planes.** The conjecture fails in `{Re z_i > 0, 1 ≤ i ≤ n}`
for every `n ≥ 2`. The function vanishes on a set `E` of real points in a smaller cone, with
distances at least `1` and `∑ |a|⁻ⁿ = ∞`, and all coordinates but one are integers. -/
theorem berndtsson_false_half_planes (hn : 2 ≤ n) :
    ∃ K' F, WellInside K' (orthant n) ∧ Example (orthant n) F ∧
      (∀ t, Admissible t → ∀ μ, IsRieszMeasure (logAbs F) (Tube (orthant n)) μ →
        convIntegral μ K' t = ⊤) ∧
      ∃ E ⊆ K', (∀ a ∈ E, F (cpx a 0) = 0) ∧
        (∀ a ∈ E, ∀ b ∈ E, a ≠ b → 1 ≤ euc (a - b)) ∧
        (∃ i₁, ∀ a ∈ E, ∀ i, i ≠ i₁ → ∃ m : ℤ, a i = m) ∧
        ¬ Summable fun a : E => (euc (a : Fin n → ℝ) ^ n)⁻¹ := by
  have hK := isOpenConvexCone_orthant n
  have hK' := wellInside_diagonal n
  obtain ⟨r, C, h⟩ := exists_geo_of (LinearEquiv.refl ℝ _) hK hK' (fun x hx i => hx i)
    (e := fun _ => 1) (fun _ _ => by norm_num) (fun _ => one_pos) (fun _ => rfl)
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  obtain ⟨s1, s2, s3⟩ := harmonic_seq
  obtain ⟨q, hq, h1, E, e1, -, e3, e4, -, e6, e7, c, hc, k, hk, hle⟩ :=
    counterexample h hK hK' (by omega) h01 s1 s2
  refine ⟨_, _, hK', h.example' h01 hq, fun t ht μ hμ => ?_, E, e1, e3, e6, ⟨_, e4⟩,
    not_summable_points e7 s1 hc hk hle s3⟩
  obtain ⟨c, hc, k, hk, hle⟩ := h1 t ht μ hμ
  have := tsum_shell_top (p := 1) s1 hc one_pos hk hle (by simpa only [Real.rpow_one] using s3)
  simp only [ENNReal.rpow_one] at this
  exact top_le_iff.1 (this ▸ tsum_shell_le hK'.isOpen ht.mono)

/-- **Theorem 2.** For `u ∈ P(K)`, and `t` positive and nondecreasing with `sup t(2r)/t(r) < ∞` and
`∫₁^∞ t(r)² r⁻³ dr < ∞`, the dyadic parts `s_k` of (1) satisfy `∑ s_k² < ∞`. -/
theorem shells_sq_summable (hK : IsOpenConvexCone K) (hK' : WellInside K' K)
    {u : (Fin n → ℂ) → EReal} (hu : ClassP K u) {μ : Measure (Fin n → ℂ)}
    (hμ : IsRieszMeasure u (Tube K) μ) {t : ℝ → ℝ} (hpos : ∀ r, 1 ≤ r → 0 < t r)
    (hmono : MonotoneOn t (Ici 1)) (hdbl : ∃ D : ℝ, ∀ r, 1 ≤ r → t (2 * r) ≤ D * t r)
    (hint : IntegrableOn (fun r => t r ^ 2 / r ^ 3) (Ici 1)) :
    ∑' k, shell μ K' t k ^ 2 < ⊤ :=
  shell_sq_summable hK hK' hu hμ hpos hmono hdbl hint

/-- The Riesz measure in Theorem 2 exists. -/
theorem riesz_measure_exists (hK : IsOpenConvexCone K) {u : (Fin n → ℂ) → EReal} (hu : ClassP K u) :
    ∃ μ, IsRieszMeasure u (Tube K) μ :=
  exists_riesz (isOpen_tube hK.isOpen) (convex_tube hK.convex).isPreconnected hu.psh hu.ne_bot

/-- **The exponent `2` is best possible in Theorem 2.** One bounded analytic function has
`∑ s_kᵖ = ∞` for all `p < 2` and all admissible `t`. -/
theorem exponent_two_sharp (hn : 2 ≤ n) (hK : IsOpenConvexCone K)
    (hL : ContainsNoLine (closure K)) (hK' : WellInside K' K) :
    ∃ F, Example K F ∧ ∀ t, Admissible t → ∀ μ, IsRieszMeasure (logAbs F) (Tube K) μ →
      ∀ p : ℝ, 0 < p → p < 2 → ∑' k, shell μ K' t k ^ p = ⊤ := by
  obtain ⟨κ, s1, s2, s3⟩ := exists_seq
  obtain ⟨F, hF, h1, -⟩ := shells_lower_bound hn hK hL hK' s1 s2
  refine ⟨F, hF, fun t ht μ hμ p hp hp2 => ?_⟩
  obtain ⟨c, hc, k, hk, hle⟩ := h1 t ht μ hμ
  exact tsum_shell_top s1 hc hp hk hle (s3 p hp hp2)

/-- **Corollary 1.** Let `E ⊆ K'` be `h`-separated, and let `e_k` be the number of its points with
`2ᵏ ≤ |a| < 2ᵏ⁺¹`. If `∑ (2⁻ᵏⁿ e_k)² = ∞`, then every bounded analytic function in `T(K)` that
vanishes on `E` is identically zero. -/
theorem zero_of_vanishing_on_separated (hK : IsOpenConvexCone K) (hK' : WellInside K' K)
    {E : Set (Fin n → ℝ)} (hE : E ⊆ K') {h : ℝ} (hh : 0 < h)
    (hsep : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → h ≤ euc (a - b))
    (hdiv : ¬ Summable fun k => ((shellCount E k : ℝ) / 2 ^ (k * n)) ^ 2)
    {F : (Fin n → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (Tube K))
    (hb : ∃ M, ∀ z ∈ Tube K, ‖F z‖ ≤ M) (h0 : ∀ a ∈ E, F (cpx a 0) = 0) :
    ∀ z ∈ Tube K, F z = 0 :=
  eq_zero_of_vanishing hK hK' hE hh hsep hdiv hF hb h0

/-- **Corollary 1, sharpness.** If the closure of `K` contains no line, the exponent `2` cannot be
replaced by a smaller one. -/
theorem uniqueness_exponent_sharp (hn : 2 ≤ n) (hK : IsOpenConvexCone K)
    (hL : ContainsNoLine (closure K)) (hK' : WellInside K' K) :
    ∃ E ⊆ K', (∃ h > 0, ∀ a ∈ E, ∀ b ∈ E, a ≠ b → h ≤ euc (a - b)) ∧
      (∀ p : ℝ, 0 < p → p < 2 → ¬ Summable fun k => ((shellCount E k : ℝ) / 2 ^ (k * n)) ^ p) ∧
      ∃ F, Example K F ∧ ∀ a ∈ E, F (cpx a 0) = 0 := by
  obtain ⟨κ, s1, s2, s3⟩ := exists_seq
  obtain ⟨F, hF, -, E, e1, e2, e3, -, c, hc, k, hk, hle⟩ := shells_lower_bound hn hK hL hK' s1 s2
  exact ⟨E, e1, e3, fun p hp hp2 => not_summable_shells s1 hc hp hk hle (s3 p hp hp2), F, hF, e2⟩

/-- **Corollary 2.** Let `Ω` be a set of points with positive integer coordinates in an angle, and
let `e_k` be the number of its points with `2ᵏ ≤ |(p, q)| < 2ᵏ⁺¹`. If `∑ (4⁻ᵏ e_k)² = ∞`, then the
monomials `xᵖ y^q`, `(p, q) ∈ Ω`, span a dense subspace of `C₀` and of `L²([0,1]²)`. -/
theorem muntz_lattice {Ω : Set (ℕ × ℕ)} (hpos : ∀ w ∈ Ω, 1 ≤ w.1 ∧ 1 ≤ w.2)
    (hang : ∃ ε > (0 : ℝ), ∀ w ∈ Ω, ε * w.1 ≤ w.2 ∧ ε * w.2 ≤ w.1)
    (hdiv : ¬ Summable fun k => ((latticeCount Ω k : ℝ) / 4 ^ k) ^ 2) :
    (Submodule.span ℂ ((fun w => mono w.1 w.2) '' Ω)).topologicalClosure = C₀ ∧
      (Submodule.span ℂ ((fun w => toL2 (mono w.1 w.2)) '' Ω)).topologicalClosure = ⊤ := by
  obtain ⟨ε, hε, hang⟩ := hang
  exact ⟨span_mono_C₀ hpos hε hang hdiv, span_mono_L2 hpos hε hang hdiv⟩

/-- The function `xᵖ y^q` with real exponents. -/
lemma mn_real {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (x : I × I) :
    mn p q x = (((x.1 : ℝ) ^ p * (x.2 : ℝ) ^ q : ℝ) : ℂ) := by
  rw [mn_apply (by simpa) (by simpa), Complex.ofReal_mul, Complex.ofReal_cpow x.1.2.1,
    Complex.ofReal_cpow x.2.2.1]

lemma mono_mul_mn {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    mono 1 1 * mn z w = mn (z + 1) (w + 1) := by
  have e : ∀ u : ℂ, 0 < u.re → ∀ a : ℂ, a * a ^ u = a ^ (u + 1) := fun u hu a => by
    have h0 : u ≠ 0 := fun h => by simp [h] at hu
    have h1 : u + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    by_cases ha : a = 0
    · rw [ha, Complex.zero_cpow h0, Complex.zero_cpow h1, mul_zero]
    · rw [Complex.cpow_add _ _ ha, Complex.cpow_one, mul_comm]
  ext x
  rw [ContinuousMap.mul_apply, mn_apply hz hw, mn_apply (by simp; linarith) (by simp; linarith),
    ← e z hz, ← e w hw]
  simp [mono]; ring

lemma zero_on_closure {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (L : V →L[ℂ] ℂ)
    {s : Set V} (h : ∀ y ∈ s, L y = 0) : ∀ f ∈ (Submodule.span ℂ s).topologicalClosure, L f = 0 :=
  Submodule.topologicalClosure_minimal _ (t := LinearMap.ker L.toLinearMap) (Submodule.span_le.2 h)
    (isClosed_eq L.continuous continuous_const)

/-- **Corollary 3.** There is a set `E` of points `(p, q)` in an angle, with integers `p ≥ 1`, real
`q > 0`, distances at least `1` and `∑ 1/(pq) = ∞`, for which the functions `xᵖ y^q` span neither a
dense subspace of `C₀` nor of `L²([0,1]²)`. -/
theorem muntz_counterexample : ∃ E : Set (ℕ × ℝ), (∀ w ∈ E, 1 ≤ w.1 ∧ 0 < w.2) ∧
    (∃ ε > (0 : ℝ), ∀ w ∈ E, ε * w.1 ≤ w.2 ∧ ε * w.2 ≤ w.1) ∧
    (∀ w ∈ E, ∀ w' ∈ E, w ≠ w' → 1 ≤ √(((w.1 : ℝ) - w'.1) ^ 2 + (w.2 - w'.2) ^ 2)) ∧
    (¬ Summable fun w : E => 1 / (((w : ℕ × ℝ).1 : ℝ) * (w : ℕ × ℝ).2)) ∧
    (Submodule.span ℂ ((fun w : ℕ × ℝ => mn w.1 w.2) '' E)).topologicalClosure ≠ C₀ ∧
    (Submodule.span ℂ ((fun w : ℕ × ℝ => toL2 (mn w.1 w.2)) '' E)).topologicalClosure ≠ ⊤ := by
  have hK := isOpenConvexCone_orthant 2
  have hK' := wellInside_angle (ε := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨r, C, h⟩ := exists_geo_of (LinearEquiv.refl ℝ _) hK hK' (fun x hx i => hx i)
    (e := fun _ => 1) (by simp only [angle, mem_ofPred_eq]; norm_num) (fun _ => one_pos)
    (fun _ => rfl)
  obtain ⟨s1, s2, s3⟩ := harmonic_seq
  obtain ⟨q, hq, -, E, e1, -, e3, e4, e5, e6, e7, c, hc, k, hk, hle⟩ :=
    counterexample h hK hK' two_pos (i₀ := 0) (i₁ := 1) (by simp) s1 s2
  have hdiv := not_summable_points e7 s1 hc hk hle s3
  let P : ℕ × ℝ → Fin 2 → ℝ := fun w => ![w.1 + 1, w.2 + 1]
  have P0 : ∀ w, P w 0 = w.1 + 1 := fun _ => rfl
  have P1 : ∀ w, P w 1 = w.2 + 1 := fun _ => rfl
  have inj : ∀ w w', P w = P w' → w = w' := fun w w' hw => by
    have a0 := congrFun hw 0; have a1 := congrFun hw 1
    rw [P0, P0] at a0; rw [P1, P1] at a1
    exact Prod.ext (by exact_mod_cast add_right_cancel a0) (add_right_cancel a1)
  have bd : ∀ w, P w ∈ E → 3 ≤ (w.1 : ℝ) ∧ 3 ≤ w.2 := fun w hw => by
    have a0 := e5 _ hw 0; have a1 := e5 _ hw 1
    change 4 ≤ P w 0 at a0; change 4 ≤ P w 1 at a1
    rw [P0] at a0; rw [P1] at a1
    constructor <;> linarith
  have hzero : ∀ w, P w ∈ E → q.G ((w.1 : ℂ) + 1) (((w.2 : ℝ) : ℂ) + 1) = 0 := fun w hw => by
    have := e3 _ hw
    rw [FF_eq_zero, row_cpx, row_cpx] at this
    change q.G ((P w 0 : ℝ) : ℂ) ((P w 1 : ℝ) : ℂ) = 0 at this
    rw [P0, P1] at this; push_cast at this; exact this
  obtain ⟨v, hv, hne⟩ := q.exists_ne
  have hR : 96 ≤ (q.R 0 : ℝ) := (q.ξ_ge 0).trans (mul_le_of_le_one_left (q.R_pos 0).le
    ((q.κ_le 0).trans (by linarith [q.η_le])))
  have hRv : 2 ≤ q.R 0 * v := by have := (abs_le.1 hv).1; have := q.η_le; nlinarith
  set z₀ : ℂ := ((q.R 0 - 1 : ℝ) : ℂ) with hz₀
  set w₀ : ℂ := ((q.R 0 * v - 1 : ℝ) : ℂ) with hw₀
  have hz0 : 0 < z₀.re := by rw [hz₀, Complex.ofReal_re]; linarith
  have hw0 : 0 < w₀.re := by rw [hw₀, Complex.ofReal_re]; linarith
  have hne' : q.G (z₀ + 1) (w₀ + 1) ≠ 0 := by
    have a1 : z₀ + 1 = ((q.R 0 : ℝ) : ℂ) := by rw [hz₀]; push_cast; ring
    have a2 : w₀ + 1 = ((q.R 0 * v : ℝ) : ℂ) := by rw [hw₀]; push_cast; ring
    rw [a1, a2]; exact hne
  have reN : ∀ w, P w ∈ E → 0 < ((w.1 : ℂ)).re ∧ 0 < (((w.2 : ℝ) : ℂ)).re := fun w hw => by
    obtain ⟨a, b⟩ := bd w hw
    rw [Complex.natCast_re, Complex.ofReal_re]; constructor <;> linarith
  refine ⟨{w | P w ∈ E}, fun w hw => ?_, ⟨1 / 4, by norm_num, fun w hw => ?_⟩,
    fun w hw w' hw' hww => ?_, fun hs => hdiv ?_, fun hcl => ?_, fun hcl => ?_⟩
  · obtain ⟨a, b⟩ := bd w hw
    exact ⟨by exact_mod_cast (by linarith : (1:ℝ) ≤ w.1), by linarith⟩
  · obtain ⟨a, b⟩ := bd w hw
    obtain ⟨c0, c1⟩ := e1 hw
    rw [P0, P1] at c0; rw [P0, P1] at c1
    constructor <;> linarith
  · have a := e6 _ hw _ hw' fun h' => hww (inj _ _ h')
    change 1 ≤ euc (P w - P w') at a
    rw [euc_two, Pi.sub_apply, Pi.sub_apply, P0, P0, P1, P1] at a
    simpa only [add_sub_add_right_eq_sub] using a
  · have ex : ∀ a : E, ∃ w : ℕ × ℝ, P w = a := fun a => by
      obtain ⟨m, hm⟩ := e4 a a.2 0 (by simp)
      change (a : Fin 2 → ℝ) 0 = m at hm
      have h4 := e5 a a.2 0
      change 4 ≤ (a : Fin 2 → ℝ) 0 at h4
      have hm4 : (4 : ℤ) ≤ m := by rw [hm] at h4; exact_mod_cast h4
      refine ⟨((m - 1).toNat, (a : Fin 2 → ℝ) 1 - 1), ?_⟩
      ext i
      fin_cases i
      · change (((m - 1).toNat : ℕ) : ℝ) + 1 = (a : Fin 2 → ℝ) 0
        have : (((m - 1).toNat : ℕ) : ℤ) = m - 1 := Int.toNat_of_nonneg (by omega)
        have h5 : (((m - 1).toNat : ℕ) : ℝ) = (m : ℝ) - 1 := by exact_mod_cast this
        rw [h5, hm]; ring
      · change (a : Fin 2 → ℝ) 1 - 1 + 1 = (a : Fin 2 → ℝ) 1
        ring
    choose ψ hψ using ex
    have hψE : ∀ a : E, P (ψ a) ∈ E := fun a => by rw [hψ]; exact a.2
    have hinj : Function.Injective fun a : E => (⟨ψ a, hψE a⟩ : {w | P w ∈ E}) := fun a b hab =>
      Subtype.ext (by rw [← hψ a, ← hψ b, Subtype.mk.inj hab])
    refine (hs.comp_injective hinj).of_nonneg_of_le
      (fun a => inv_nonneg.2 (pow_nonneg (euc_nonneg _) _)) fun a => ?_
    obtain ⟨b1, b2⟩ := bd _ (hψE a)
    change (euc (a : Fin 2 → ℝ) ^ 2)⁻¹ ≤ 1 / (((ψ a).1 : ℝ) * (ψ a).2)
    rw [← hψ a, euc_two, P0, P1, Real.sq_sqrt (by positivity), one_div]
    exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg (((ψ a).1 : ℝ) - (ψ a).2)])
  · have h1 := zero_on_closure (q.L ∘L mulL (mono 1 1))
      (s := (fun w : ℕ × ℝ => mn w.1 w.2) '' {w | P w ∈ E}) (by
        rintro _ ⟨w, hw, rfl⟩
        change q.L (mono 1 1 * mn w.1 w.2) = 0
        rw [mono_mul_mn (reN w hw).1 (reN w hw).2]; exact hzero w hw)
    rw [hcl] at h1
    have h2 : q.L (mono 1 1 * mn z₀ w₀) = 0 := h1 _ (mn_mem_C₀ hz0 hw0)
    rw [mono_mul_mn hz0 hw0] at h2; exact hne' h2
  · have h1 := zero_on_closure (q.L ∘L rectL)
      (s := (fun w : ℕ × ℝ => toL2 (mn w.1 w.2)) '' {w | P w ∈ E}) (by
        rintro _ ⟨w, hw, rfl⟩
        change q.L (rectL (toL2 (mn w.1 w.2))) = 0
        rw [rectL_mn (reN w hw).1 (reN w hw).2, map_smul]
        have : q.L (mn ((w.1 : ℂ) + 1) (((w.2 : ℝ) : ℂ) + 1)) = 0 := hzero w hw
        rw [this, smul_zero])
    rw [hcl] at h1
    have h2 : q.L (rectL (toL2 (mn z₀ w₀))) = 0 := h1 _ trivial
    rw [rectL_mn hz0 hw0, map_smul, smul_eq_mul, mul_eq_zero] at h2
    refine h2.elim (fun h3 => ?_) hne'
    have n1 : z₀ + 1 ≠ 0 := fun h' => by
      have := congrArg Complex.re h'; simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
      linarith
    have n2 : w₀ + 1 ≠ 0 := fun h' => by
      have := congrArg Complex.re h'; simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
      linarith
    exact inv_ne_zero (mul_ne_zero n1 n2) h3

end BerndtssonZeros

namespace BerndtssonZeros

/-- `log |F|` belongs to `P(K)` and has a Riesz measure for every analytic `F ≢ 0` with `|F| ≤ 1`
in `T(K)`. The function need not be real on `K`. -/
theorem classP_of_bounded {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsOpenConvexCone K)
    {F : (Fin n → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (Tube K)) (h1 : ∀ z ∈ Tube K, ‖F z‖ ≤ 1)
    (h0 : ∃ z ∈ Tube K, F z ≠ 0) :
    ClassP K (logAbs F) ∧ ∃ μ, IsRieszMeasure (logAbs F) (Tube K) μ :=
  have hP := classP_logAbs hK.isOpen hF h1 h0
  ⟨hP, riesz_measure_exists hK hP⟩

/-- **Theorem 2 for zeros at distance less than `1` from the reals**: the case `u = log |F|`,
`t ≡ 1`. -/
theorem shells_sq_summable_one {n : ℕ} {K K' : Set (Fin n → ℝ)} (hK : IsOpenConvexCone K)
    (hK' : WellInside K' K) {F : (Fin n → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (Tube K))
    (h1 : ∀ z ∈ Tube K, ‖F z‖ ≤ 1) (h0 : ∃ z ∈ Tube K, F z ≠ 0) {μ : Measure (Fin n → ℂ)}
    (hμ : IsRieszMeasure (logAbs F) (Tube K) μ) :
    ∑' k, shell μ K' (fun _ => 1) k ^ 2 < ⊤ := by
  refine shells_sq_summable hK hK' (classP_logAbs hK.isOpen hF h1 h0) hμ (fun _ _ => one_pos)
    (fun _ _ _ _ _ => le_rfl) ⟨1, by simp⟩ ?_
  have := integrableOn_Ioi_rpow_of_lt (show (-3 : ℝ) < -1 by norm_num) one_pos
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine this.congr_fun (fun r hr => ?_) measurableSet_Ioi
  have hr0 : 0 < r := one_pos.trans hr
  dsimp only
  rw [Real.rpow_neg hr0.le, one_pow, one_div]; norm_num

end BerndtssonZeros
