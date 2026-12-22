import Conjectures.LimitShapeLowerBound
import Conjectures.LimitShapeUpper
import Mathlib.Data.NNRat.Encodable

/-!
# Certificates for polygons

A certificate consists of a rational polygon with the constants, scales and paths of the two
tests. The gauge used in the lower test is computed from finitely many support values of the
polygon.
-/

namespace LimitShapes

open MeasureTheory ProbabilityTheory Filter Topology AhlbergHoffman AhlbergHoffman.Shape
open scoped NNReal ENNReal

/-! ### Directions and support values -/

/-- The nonzero integer directions of sup norm at most `r`. -/
def dirs (r : ℕ) : List (ℤ × ℤ) :=
  ((List.range (2 * r + 1)).flatMap fun a : ℕ => (List.range (2 * r + 1)).map fun b : ℕ =>
    ((a : ℤ) - r, (b : ℤ) - r)).filter fun u => decide (u ≠ 0)

theorem mem_dirs {r : ℕ} {u : ℤ × ℤ} : u ∈ dirs r ↔ u ≠ 0 ∧ supNorm u ≤ r := by
  simp only [dirs, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
    decide_eq_true_eq, supNorm_le_iff]
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, h⟩
    exact ⟨h, by simp only; omega⟩
  · rintro ⟨h, h1, h2⟩
    exact ⟨⟨(u.1 + r).toNat, by omega, (u.2 + r).toNat, by omega, by ext <;> simp <;> omega⟩, h⟩

/-- The value of an integer direction at a rational point. -/
def dot (u : ℤ × ℤ) (v : ℚ × ℚ) : ℚ := u.1 * v.1 + u.2 * v.2

/-- The largest value of a direction at finitely many rational points. -/
def support : List (ℚ × ℚ) → ℤ × ℤ → ℚ
  | [], _ => 0
  | v :: l, u => l.foldr (fun w m => max (dot u w) m) (dot u v)

theorem dot_le_support {P : List (ℚ × ℚ)} {v : ℚ × ℚ} (hv : v ∈ P) (u : ℤ × ℤ) :
    dot u v ≤ support P u := by
  cases P with
  | nil => simp at hv
  | cons v₀ l =>
    simp only [support]
    induction l with
    | nil => rw [List.mem_singleton.1 hv]; exact le_rfl
    | cons w l ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.1 hv with rfl | hv
      · exact (ih List.mem_cons_self).trans (le_max_right _ _)
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact le_max_left _ _
        · exact (ih (List.mem_cons_of_mem _ hv)).trans (le_max_right _ _)

theorem exists_dot_eq_support {P : List (ℚ × ℚ)} (hP : P ≠ []) (u : ℤ × ℤ) :
    ∃ v ∈ P, support P u = dot u v := by
  cases P with
  | nil => exact absurd rfl hP
  | cons v₀ l =>
    simp only [support]
    induction l with
    | nil => exact ⟨v₀, List.mem_cons_self, rfl⟩
    | cons w l ih =>
      rw [List.foldr_cons]
      rcases max_choice (dot u w) (l.foldr (fun w m => max (dot u w) m) (dot u v₀)) with h | h
      · exact ⟨w, by simp, h⟩
      · obtain ⟨v, hv, he⟩ := ih (by simp)
        refine ⟨v, ?_, h.trans he⟩
        rcases List.mem_cons.1 hv with rfl | hv <;> simp [*]

/-- The largest value of a function on a list. -/
def supl {α : Type*} (f : α → ℚ≥0) (l : List α) : ℚ≥0 := l.foldr (fun x m => max (f x) m) 0

theorem supl_le {α : Type*} {f : α → ℚ≥0} {l : List α} {c : ℚ≥0} (h : ∀ x ∈ l, f x ≤ c) :
    supl f l ≤ c := by
  induction l with
  | nil => exact zero_le
  | cons x l ih =>
    exact max_le (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem le_supl {α : Type*} {f : α → ℚ≥0} {l : List α} {x : α} (h : x ∈ l) : f x ≤ supl f l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem supl_mul {α : Type*} (f : α → ℚ≥0) (l : List α) (c : ℚ≥0) :
    supl (fun x => c * f x) l = c * supl f l := by
  induction l with
  | nil => simp [supl]
  | cons x l ih =>
    simp only [supl, List.foldr_cons] at ih ⊢
    rw [ih, mul_max]

/-! ### The gauge of a polygon in finitely many directions -/

/-- The value of an integer direction at a lattice point. -/
def idot (u w : ℤ × ℤ) : ℤ := u.1 * w.1 + u.2 * w.2

/-- The gauge of the polygon cut out by the support values in the directions of level `r`. -/
def gauge (r : ℕ) (P : List (ℚ × ℚ)) (w : ℤ × ℤ) : ℚ≥0 :=
  supl (fun u => ((idot u w : ℚ) / support P u).toNNRat) (dirs r)

/-- The four axis directions. -/
def axes : List (ℤ × ℤ) := [(1, 0), (-1, 0), (0, 1), (0, -1)]

theorem idot_le {r : ℕ} {P : List (ℚ × ℚ)} {u : ℤ × ℤ} (hu : u ∈ dirs r) (hs : 0 < support P u)
    (w : ℤ × ℤ) : (idot u w : ℚ) ≤ support P u * gauge r P w := by
  have h1 := le_supl (f := fun u => ((idot u w : ℚ) / support P u).toNNRat) hu
  have h2 : (idot u w : ℚ) / support P u ≤ gauge r P w :=
    (Rat.le_coe_toNNRat _).trans (NNRat.coe_le_coe.2 h1)
  rwa [div_le_iff₀' hs] at h2

theorem isGauge_gauge {r : ℕ} (hr : 1 ≤ r) {P : List (ℚ × ℚ)} {a b : ℚ≥0}
    (hs : ∀ u ∈ dirs r, 0 < support P u ∧ 2 * supNorm u ≤ b * support P u)
    (ha : ∀ u ∈ axes, a * support P u ≤ 1) : IsGauge (gauge r P) a b where
  add_le x y := by
    refine supl_le fun u hu => ?_
    have h : (idot u (x + y) : ℚ) / support P u =
        (idot u x : ℚ) / support P u + (idot u y : ℚ) / support P u := by
      rw [← add_div]; congr 1; simp only [idot, Prod.fst_add, Prod.snd_add]; push_cast; ring
    rw [h]
    exact Rat.toNNRat_add_le.trans (add_le_add
      (le_supl (f := fun u => ((idot u x : ℚ) / support P u).toNNRat) hu)
      (le_supl (f := fun u => ((idot u y : ℚ) / support P u).toNNRat) hu))
  nsmul n x := by
    rw [gauge, gauge, ← supl_mul]
    congr 1
    funext u
    have h : (idot u (n • x) : ℚ) / support P u = n * ((idot u x : ℚ) / support P u) := by
      rw [← mul_div_assoc]; congr 1
      simp only [idot, Prod.smul_fst, Prod.smul_snd]; simp only [nsmul_eq_mul]; push_cast; ring
    rw [h, Rat.toNNRat_mul (Nat.cast_nonneg n)]
    congr 1
    exact NNRat.coe_injective (by simp)
  lower x := by
    obtain ⟨u, hu, hux⟩ : ∃ u ∈ axes, idot u x = supNorm x := by
      simp only [axes, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, idot, supNorm]
      omega
    have hud : u ∈ dirs r := by
      rw [mem_dirs]
      simp only [axes, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> refine ⟨by simp, ?_⟩ <;> simp [supNorm, hr]
    have h1 := (hs u hud).1
    have h2 := le_supl (f := fun u => ((idot u x : ℚ) / support P u).toNNRat) hud
    refine le_trans ?_ h2
    rw [← NNRat.coe_le_coe]
    refine le_trans ?_ (Rat.le_coe_toNNRat _)
    rw [hux, le_div_iff₀ h1]
    push_cast
    have h3 := mul_le_mul_of_nonneg_left (ha u hu) (Nat.cast_nonneg (α := ℚ) (supNorm x))
    linarith
  upper x := by
    refine supl_le fun u hu => ?_
    have h1 := (hs u hu).1
    rw [Rat.toNNRat_le_iff_le_coe]
    rw [div_le_iff₀ h1]
    have h2 : (idot u x : ℚ) ≤ 2 * supNorm u * supNorm x := by
      have h3 := supNorm_le_iff.1 (le_refl (supNorm u))
      have h4 := supNorm_le_iff.1 (le_refl (supNorm x))
      have h5 : idot u x ≤ 2 * supNorm u * supNorm x := by
        have e1 : u.1 * x.1 ≤ supNorm u * supNorm x := by
          have := abs_mul u.1 x.1
          have a1 : |u.1| ≤ supNorm u := abs_le.2 h3.1
          have a2 : |x.1| ≤ supNorm x := abs_le.2 h4.1
          calc u.1 * x.1 ≤ |u.1 * x.1| := le_abs_self _
            _ = |u.1| * |x.1| := this
            _ ≤ supNorm u * supNorm x := by gcongr
        have e2 : u.2 * x.2 ≤ supNorm u * supNorm x := by
          have := abs_mul u.2 x.2
          have a1 : |u.2| ≤ supNorm u := abs_le.2 h3.2
          have a2 : |x.2| ≤ supNorm x := abs_le.2 h4.2
          calc u.2 * x.2 ≤ |u.2 * x.2| := le_abs_self _
            _ = |u.2| * |x.2| := this
            _ ≤ supNorm u * supNorm x := by gcongr
        simp only [idot]; linarith
      exact_mod_cast h5
    have h6 := mul_le_mul_of_nonneg_right (hs u hu).2 (Nat.cast_nonneg (α := ℚ) (supNorm x))
    push_cast
    linarith

/-! ### Certificates -/

/-- The data of a certificate: the vertices of a polygon, the constants `(a, b, M, m, L, R)` of
the lower test, and entries `(n, l₀, ls, A)` for the upper test. The gauge of the polygon is
computed from the directions of sup norm at most `R`. -/
abbrev Certificate := List (ℚ × ℚ) × (ℚ≥0 × ℚ≥0 × ℕ × ℕ × ℕ × ℕ) ×
  List (ℕ × List Step × List (List Step) × ℕ)

/-- The precision at level `r`. -/
def prec (r : ℕ) : ℚ≥0 := (1 / 2) ^ r

theorem prec_le_one (r : ℕ) : prec r ≤ 1 := pow_le_one₀ zero_le (by norm_num)

theorem prec_pos (r : ℕ) : 0 < prec r := by unfold prec; positivity

/-- The factor in the thresholds of the lower test. -/
def shrink (r : ℕ) : ℚ≥0 := 1 - prec r / 2

theorem cast_shrink (r : ℕ) : ((shrink r : ℚ≥0) : ℝ) = 1 - (prec r : ℝ) / 2 := by
  have h : shrink r + prec r / 2 = 1 :=
    tsub_add_cancel_of_le ((div_le_self zero_le (by norm_num)).trans (prec_le_one r))
  have h' : ((shrink r : ℚ≥0) : ℝ) + (prec r : ℝ) / 2 = 1 := by exact_mod_cast h
  linarith

/-- The rational conditions on the constants of the lower test. The lower test uses the precision
of level `r + 1`. -/
def ValidLow (r : ℕ) (c : Certificate) : Prop :=
  let (P, (a, b, M, m, L, R), _) := c
  P ≠ [] ∧ 0 < a ∧ 0 < M ∧ 0 < L ∧ 1 ≤ R ∧ 3 * b ≤ prec (r + 1) * a * R ∧
    (∀ u ∈ dirs R, 0 < support P u ∧ 2 * supNorm u ≤ b * support P u) ∧
    (∀ u ∈ axes, a * support P u ≤ 1) ∧
    b * (2 * M + 1) ^ 2 ≤ m * (prec (r + 1) / 4) * a

/-- The conditions on an entry for a vertex of the polygon. -/
def ValidUp (v : ℚ × ℚ) (w : ℕ × List Step × List (List Step) × ℕ) : Prop :=
  0 < w.1 ∧ 0 < w.2.2.2 ∧ ((pathEnd 0 w.2.1).1 : ℚ) = w.1 * v.1 ∧
    ((pathEnd 0 w.2.1).2 : ℚ) = w.1 * v.2 ∧ ∀ l ∈ w.2.2.1, pathEnd 0 l = pathEnd 0 w.2.1

instance (r : ℕ) (c : Certificate) : Decidable (ValidLow r c) := by
  unfold ValidLow; infer_instance

instance (v : ℚ × ℚ) (w : ℕ × List Step × List (List Step) × ℕ) : Decidable (ValidUp v w) := by
  unfold ValidUp; infer_instance

/-- The bound on a capped mean asked for by an entry. -/
def upEntry (j r : ℕ) (w : ℕ × List Step × List (List Step) × ℕ) : Cost × ℕ × ℚ≥0 × ℚ≥0 :=
  (upCost w.2.1 w.2.2.1, w.2.2.2, (w.2.1.length : ℚ≥0) ^ 2 * (9 ^ 6 * j) / w.2.2.2,
    w.1 * (1 + prec r))

/-- The finite test given by a certificate. -/
def toTest (j r : ℕ) (c : Certificate) : Test where
  low := lowList (gauge c.2.1.2.2.2.2.2 c.1) (shrink (r + 1)) c.2.1.2.2.2.2.1 c.2.1.2.2.1
  level := ((4 * (2 * (c.2.1.2.2.1 : ℚ≥0) + 1) ^ 2)⁻¹) ^ c.2.1.2.2.2.1
  up := c.1.map fun v => (c.2.2.filter fun w => decide (ValidUp v w)).map (upEntry j r)

theorem toE_ne_top (q : ℚ≥0) : toE q ≠ ∞ := ENNReal.coe_ne_top

theorem toE_toReal (q : ℚ≥0) : (toE q).toReal = (q : ℝ) := by
  rw [toE, ENNReal.coe_toReal]
  exact map_nnratCast NNReal.toRealHom q

theorem toE_level (M m : ℕ) : toE (((4 * (2 * (M : ℚ≥0) + 1) ^ 2)⁻¹) ^ m) =
    ((4 * (2 * M + 1) ^ 2 : ℝ≥0∞)⁻¹) ^ m := by
  have h : ((4 * (2 * M + 1) ^ 2 : ℝ≥0)) ≠ 0 := by positivity
  rw [toE]
  push_cast
  rw [ENNReal.coe_inv h]
  push_cast
  rfl

/-- **Soundness of a certificate.** The gauge of the polygon is almost below the time constant,
and every vertex almost lies in the unit ball. -/
theorem certificate_sound {j r : ℕ} {ν : ProbabilityMeasure ℝ≥0} (hν : moment ν ≤ j)
    {P : List (ℚ × ℚ)} {a b : ℚ≥0} {M m L R : ℕ}
    {ws : List (ℕ × List Step × List (List Step) × ℕ)}
    (hc : ValidLow r (P, (a, b, M, m, L, R), ws))
    (hT : Holds ν (toTest j r (P, (a, b, M, m, L, R), ws))) {τ : ℤ × ℤ → ℝ}
    (hτ : ∀ z, ∀ᵐ ω ∂law ν,
      Tendsto (fun n : ℕ => (passageTime ω 0 (n • z) : ℝ) / n) atTop (𝓝 (τ z)))
    (hτm : ∀ z, τ z ≤ (∫⁻ ω, (passageTime ω 0 z : ℝ≥0∞) ∂law ν).toReal) :
    (∀ z, z ≠ 0 → (1 - (prec (r + 1) : ℝ)) * (gauge R P z : ℚ≥0) ≤ τ z) ∧
      ∀ v ∈ P, ∃ n : ℕ, 0 < n ∧ ∃ z : ℤ × ℤ, (z.1 : ℚ) = n * v.1 ∧ (z.2 : ℚ) = n * v.2 ∧
        τ z ≤ n * (1 + (prec r : ℝ)) := by
  obtain ⟨-, ha, hM, hL, hR, -, hs, hax, hη⟩ := hc
  have hlow : lowProb ν (lowList (gauge R P) (shrink (r + 1)) L M) <
      toE (((4 * (2 * (M : ℚ≥0) + 1) ^ 2)⁻¹) ^ m) := hT.1
  rw [toE_level] at hlow
  constructor
  · intro z hz
    have hp0 : (0 : ℝ) < prec (r + 1) := by exact_mod_cast prec_pos (r + 1)
    have hp1 : (prec (r + 1) : ℝ) ≤ 1 := by exact_mod_cast prec_le_one (r + 1)
    have h1 := gauge_le_of_low ν (isGauge_gauge hR hs hax) ha hL hM hη
      ((div_le_self zero_le (by norm_num)).trans (prec_le_one (r + 1)))
      hlow.le hz (hτ z)
    refine le_trans ?_ h1
    rw [cast_shrink]
    gcongr
    push_cast
    nlinarith
  · intro v hv
    obtain ⟨e, he, hlt⟩ := hT.2 _ (List.mem_map_of_mem hv)
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 he
    obtain ⟨-, hw⟩ := List.mem_filter.1 hw
    obtain ⟨hn, hA, h1, h2, h3⟩ := of_decide_eq_true hw
    refine ⟨w.1, hn, pathEnd 0 w.2.1, h1, h2, (hτm _).trans ?_⟩
    have h4 := mean_le_of_up (ν : Measure ℝ≥0) h3 hA
    have h5 : ∫⁻ ω, (passageTime ω 0 (pathEnd 0 w.2.1) : ℝ≥0∞) ∂law ν < toE (w.1 * (1 + prec r)) := by
      refine lt_of_le_of_lt (h4.trans (add_le_add_right ?_ _)) hlt
      have hA0 : ((w.2.2.2 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hA.ne'
      simp only [upEntry, toE]
      push_cast
      rw [ENNReal.coe_div hA0]
      push_cast
      gcongr
    have h6 := ENNReal.toReal_mono (toE_ne_top _) h5.le
    refine h6.trans (le_of_eq ?_)
    rw [toE_toReal]
    push_cast
    rfl

end LimitShapes
