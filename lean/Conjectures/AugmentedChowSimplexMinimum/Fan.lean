import Conjectures.AugmentedChowSimplexMinimum.Support
import Conjectures.AugmentedChowSimplexMinimum.Compare
import Mathlib.Geometry.Convex.Cone.Pointed

/-!
# Fans, subdivisions and Karu's relative hard Lefschetz theorem

The definitions of a fan and of a relatively strictly convex subdivision, the statement of the
combinatorial consequence of Karu's relative hard Lefschetz theorem that is used, and its application
to the subdivision of the cone at a vertex of a polytope by the cones over the faces that do not
contain the vertex.
-/

namespace AugmentedChowSimplexMinimum

open Polynomial Finset Module

set_option linter.unusedSectionVars false

/-! ### Fans -/

/-- `τ` is a face of the cone `σ`. -/
def IsConeFace {N : ℕ} (σ τ : Set (Eu N)) : Prop :=
  ∃ φ : Eu N →ₗ[ℝ] ℝ, (∀ x ∈ σ, φ x ≤ 0) ∧ τ = {x ∈ σ | φ x = 0}

/-- A (pointed, polyhedral, not necessarily rational) fan in `ℝ ^ N`. -/
structure Fan (N : ℕ) where
  /-- The set of cones. -/
  cones : Set (Set (Eu N))
  finite : cones.Finite
  zero_mem : {0} ∈ cones
  polyhedral : ∀ σ ∈ cones, ∃ s : Finset (Eu N), σ = PointedCone.hull ℝ (s : Set (Eu N))
  pointed : ∀ σ ∈ cones, ∀ x ∈ σ, -x ∈ σ → x = 0
  face_mem : ∀ σ ∈ cones, ∀ τ, IsConeFace σ τ → τ ∈ cones
  inter : ∀ σ ∈ cones, ∀ τ ∈ cones, IsConeFace σ (σ ∩ τ)

/-- The poset of cones of a fan. -/
abbrev Fan.Cone {N : ℕ} (S : Fan N) := {σ : Set (Eu N) // σ ∈ S.cones}

noncomputable instance {N : ℕ} (S : Fan N) : Fintype S.Cone := S.finite.fintype

noncomputable instance {N : ℕ} (S : Fan N) : LocallyFiniteOrder S.Cone := by
  classical exact Fintype.toLocallyFiniteOrder

/-- The zero cone. -/
def Fan.zero {N : ℕ} (S : Fan N) : S.Cone := ⟨{0}, S.zero_mem⟩

/-- The dimension of a cone. -/
noncomputable def coneDim {N : ℕ} (S : Fan N) (σ : S.Cone) : ℕ := finrank ℝ (Submodule.span ℝ σ.1)

/-- The fan `T` is a subdivision of the fan `S`. -/
def IsSubdivision {N : ℕ} (T S : Fan N) : Prop :=
  (∀ τ ∈ T.cones, ∃ σ ∈ S.cones, τ ⊆ σ) ∧ ⋃₀ T.cones = ⋃₀ S.cones

/-- The function `f`, which is linear on the cones of `T`, is strictly convex on the part of `T` in every
cone `σ` of `S`: every cone `τ` of `T` in `σ` is the set of points of `σ` where a linear function, which
is smaller than `f` at the other points of `σ`, agrees with `f`. -/
def RelStrictlyConvex {N : ℕ} (T S : Fan N) (f : Eu N → ℝ) : Prop :=
  ∀ σ ∈ S.cones, ∀ τ ∈ T.cones, τ ⊆ σ → ∃ a : Eu N →ₗ[ℝ] ℝ,
    (∀ x ∈ τ, a x = f x) ∧ ∀ x ∈ σ, x ∉ τ → a x < f x

open scoped Classical in
/-- **Karu's relative hard Lefschetz theorem** for subdivisions of fans (K. Karu, *Relative hard
Lefschetz theorem for fans*, Theorem 1.1), for the dimensions of the graded spaces `W_σ` in the
decomposition of the direct image of the intersection cohomology sheaf. If the subdivision `T` of `S`
has a relatively strictly convex piecewise linear function, then there are polynomials `λ_σ`,
whose coefficients are nonnegative, symmetric about `dim σ / 2` and increasing up to the middle, with
`∑_{τ ⊆ σ} g(τ) (t - 1) ^ (dim σ - dim τ) = ∑_{τ ≤ σ} λ_τ t ^ (dim σ - dim τ) g([τ, σ])(1 / t)` for all
cones `σ` of `S`, where the first sum is over the cones of `T` in `σ`. These are the local
`h`-polynomials of Stanley. It is used as a hypothesis and is not proved here. -/
def KaruRHL : Prop :=
  ∀ (N : ℕ) (T S : Fan N), IsSubdivision T S → (∃ f, RelStrictlyConvex T S f) →
    ∃ lam : S.Cone → ℝ[X],
      (∀ σ, (∀ i, 0 ≤ (lam σ).coeff i) ∧ (lam σ).natDegree ≤ coneDim S σ ∧
        reflect (coneDim S σ) (lam σ) = lam σ ∧
        ∀ i, 2 * (i + 1) ≤ coneDim S σ → (lam σ).coeff i ≤ (lam σ).coeff (i + 1)) ∧
      ∀ σ : S.Cone, ∑ τ : T.Cone with τ.1 ⊆ σ.1,
          toricG (coneDim T) T.zero τ * (X - 1) ^ (coneDim S σ - coneDim T τ) =
        ∑ τ : S.Cone with τ ≤ σ, lam τ * reflect (coneDim S σ - coneDim S τ) (toricG (coneDim S) τ σ)

/-! ### The cones at a vertex -/

section cones

variable {N : ℕ} {P : Polytope N} {V : Face P} {v : Eu N}

/-- The cone with apex `0` spanned by the vectors from `v` to the points of a face. -/
def coneOf (v : Eu N) (F : Face P) : Set (Eu N) :=
  PointedCone.hull ℝ ((fun x => x - v) '' F.1)

lemma mem_coneOf {F : Face P} {z : Eu N} :
    z ∈ coneOf v F ↔ z = 0 ∨ ∃ t > (0 : ℝ), ∃ x ∈ F.1, z = t • (x - v) := by
  constructor
  · intro h
    refine Submodule.span_induction (p := fun z _ => z = 0 ∨ ∃ t > (0 : ℝ), ∃ x ∈ F.1, z = t • (x - v)) ?_ (Or.inl rfl) ?_ ?_ h
    · rintro _ ⟨x, hx, rfl⟩
      exact Or.inr ⟨1, one_pos, x, hx, by simp⟩
    · rintro _ _ _ _ (rfl | ⟨t, ht, x, hx, rfl⟩) (rfl | ⟨s, hs, y, hy, rfl⟩)
      · exact Or.inl (add_zero _)
      · exact Or.inr ⟨s, hs, y, hy, zero_add _⟩
      · exact Or.inr ⟨t, ht, x, hx, add_zero _⟩
      · have h1 : 0 < t + s := add_pos ht hs
        refine Or.inr ⟨t + s, h1, (t / (t + s)) • x + (s / (t + s)) • y,
          face_convex P F hx hy (by positivity) (by positivity) (by field_simp), ?_⟩
        simp only [smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ h1.ne']
        module
    · rintro ⟨a, ha⟩ _ _ (rfl | ⟨t, ht, x, hx, rfl⟩)
      · exact Or.inl (smul_zero _)
      · have e : ∀ y : Eu N, (⟨a, ha⟩ : {c : ℝ // 0 ≤ c}) • y = a • y := fun _ => rfl
        rcases ha.eq_or_lt with h0 | h0
        · exact Or.inl (by rw [e, ← h0, zero_smul])
        · exact Or.inr ⟨a * t, mul_pos h0 ht, x, hx, by rw [e, smul_smul]⟩
  · rintro (rfl | ⟨t, ht, x, hx, rfl⟩)
    · exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ (⟨t, ht.le⟩ : {c : ℝ // 0 ≤ c}) (Submodule.subset_span ⟨x, hx, rfl⟩)

lemma zero_mem_coneOf (F : Face P) : (0 : Eu N) ∈ coneOf v F := mem_coneOf.2 (Or.inl rfl)

lemma sub_mem_coneOf {F : Face P} {x : Eu N} (hx : x ∈ F.1) : x - v ∈ coneOf v F :=
  Submodule.subset_span ⟨x, hx, rfl⟩

lemma coneOf_mono {F G : Face P} (h : F ≤ G) : coneOf v F ⊆ coneOf v G :=
  Submodule.span_mono (Set.image_mono h)

lemma span_coneOf (F : Face P) :
    Submodule.span ℝ (coneOf v F) = Submodule.span ℝ ((fun x => x - v) '' F.1) := by
  refine le_antisymm (Submodule.span_le.2 fun z hz => ?_) (Submodule.span_mono Submodule.subset_span)
  rcases mem_coneOf.1 hz with rfl | ⟨t, _, x, hx, rfl⟩
  · exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)

lemma coneOf_polyhedral (F : Face P) : ∃ s : Finset (Eu N), coneOf v F = PointedCone.hull ℝ (s : Set (Eu N)) := by
  classical
  obtain ⟨s, hs⟩ := P.exists_family
  obtain ⟨I, _, h3⟩ := isF_of_isExposed (fun i : s => i.1) (F := F.1) (by rw [← hs]; exact F.2)
  refine ⟨I.image fun i => i.1 - v, ?_⟩
  have h4 : ∀ c : PointedCone ℝ (Eu N), (∀ i ∈ I, i.1 - v ∈ c) → ∀ x ∈ F.1, x - v ∈ c := by
    intro c hc x hx
    have h5 : Convex ℝ {x | x - v ∈ c} := by
      intro x hx y hy a b ha hb hab
      have : a • x + b • y - v = a • (x - v) + b • (y - v) := by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
      change a • x + b • y - v ∈ c
      rw [this]
      exact c.add_mem (PointedCone.smul_mem c ha hx) (PointedCone.smul_mem c hb hy)
    rw [h3] at hx
    refine convexHull_min ?_ h5 hx
    rintro _ ⟨i, hi, rfl⟩
    exact hc i hi
  refine congrArg (fun c : PointedCone ℝ (Eu N) => (c : Set (Eu N)))
    (le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_))
  · rintro _ ⟨x, hx, rfl⟩
    exact h4 _ (fun i hi => Submodule.subset_span (mem_coe.2 (mem_image.2 ⟨i, hi, rfl⟩))) x hx
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 hz)
    refine Submodule.subset_span ⟨i.1, ?_, rfl⟩
    rw [h3]; exact subset_convexHull ℝ _ ⟨i, hi, rfl⟩

variable (hv : v ∈ P.carrier) (hV : V.1 = {v})
include hv hV

lemma V_le_iff (F : Face P) : V ≤ F ↔ v ∈ F.1 := by
  change V.1 ⊆ F.1 ↔ _
  rw [hV, Set.singleton_subset_iff]

lemma coneOf_pointed (F : Face P) {z : Eu N} (h1 : z ∈ coneOf v F) (h2 : -z ∈ coneOf v F) : z = 0 := by
  obtain ⟨ψ, h3, h4⟩ := face_fun P V
  have h5 : ψ (v, 1) = 0 := ((h4 v).1 (by rw [hV]; rfl)).2
  rcases mem_coneOf.1 h1 with rfl | ⟨t, ht, x, hx, rfl⟩
  · rfl
  rcases mem_coneOf.1 h2 with h6 | ⟨s, hs, y, hy, h6⟩
  · exact neg_eq_zero.1 h6
  have h7 : ∀ (t : ℝ) (x : Eu N), ψ (t • (x - v), 0) = t * ψ (x, 1) := fun t x => by
    rw [show ((t • (x - v), 0) : Eu N × ℝ) = t • (x - v, 0) by simp, map_smul, map_lift_sub, h5, sub_zero, smul_eq_mul]
  have h8 := congrArg (fun z => ψ (z, 0)) h6
  simp only [h7] at h8
  rw [show ((-(t • (x - v)), 0) : Eu N × ℝ) = -(t • (x - v), 0) by simp, map_neg, h7] at h8
  have h9 := mul_nonpos_of_nonneg_of_nonpos hs.le (h3 y (F.2.subset hy))
  have h10 := mul_nonpos_of_nonneg_of_nonpos ht.le (h3 x (F.2.subset hx))
  have h11 : t * ψ (x, 1) = 0 := by linarith
  have h12 := (h4 x).2 ⟨F.2.subset hx, (mul_eq_zero.1 h11).resolve_left ht.ne'⟩
  rw [hV, Set.mem_singleton_iff] at h12
  rw [h12, sub_self, smul_zero]

omit hV in
/-- The faces of the cone over `F` are cones over faces of `F`. -/
lemma face_coneOf (F : Face P) {τ : Set (Eu N)} (h : IsConeFace (coneOf v F) τ) :
    ∃ G : Face P, G ≤ F ∧ τ = coneOf v G ∧ (v ∈ F.1 → v ∈ G.1) := by
  obtain ⟨φ, h1, rfl⟩ := h
  let ψ : Eu N × ℝ →ₗ[ℝ] ℝ := φ.comp (LinearMap.fst ℝ _ _) - φ v • LinearMap.snd ℝ _ _
  have hψ : ∀ x, ψ (x, 1) = φ (x - v) := fun x => by simp [ψ]
  obtain ⟨G, hG⟩ := face_trans P F ψ fun x hx => by rw [hψ]; exact h1 _ (sub_mem_coneOf hx)
  refine ⟨G, fun x hx => ((hG x).1 hx).1, ?_, fun h => (hG v).2 ⟨h, by rw [hψ]; simp⟩⟩
  ext z
  rw [Set.mem_ofPred_eq, mem_coneOf, mem_coneOf]
  constructor
  · rintro ⟨rfl | ⟨t, ht, x, hx, rfl⟩, h3⟩
    · exact Or.inl rfl
    · rw [map_smul, smul_eq_mul] at h3
      exact Or.inr ⟨t, ht, x, (hG x).2 ⟨hx, by rw [hψ]; exact (mul_eq_zero.1 h3).resolve_left ht.ne'⟩, rfl⟩
  · rintro (rfl | ⟨t, ht, x, hx, rfl⟩)
    · exact ⟨Or.inl rfl, map_zero _⟩
    · obtain ⟨h3, h4⟩ := (hG x).1 hx
      exact ⟨Or.inr ⟨t, ht, x, h3, rfl⟩, by rw [map_smul, ← hψ, h4, smul_zero]⟩

omit hV in
/-- The cones over two faces that both contain `v` or both do not contain `v` meet in a common face. -/
lemma inter_coneOf {F G H : Face P} (hH : ∀ x, x ∈ H.1 ↔ x ∈ F.1 ∧ x ∈ G.1) (h : v ∈ F.1 ↔ v ∈ G.1) :
    coneOf v F ∩ coneOf v G = coneOf v H ∧ IsConeFace (coneOf v F) (coneOf v F ∩ coneOf v G) := by
  obtain ⟨ψF, hF1, hF2⟩ := face_fun P F
  obtain ⟨ψG, hG1, hG2⟩ := face_fun P G
  obtain ⟨c, hc, hcv⟩ : ∃ c : ℝ, 0 ≤ c ∧ ψG (v, 1) = c * ψF (v, 1) := by
    by_cases hvF : v ∈ F.1
    · exact ⟨0, le_rfl, by rw [((hG2 v).1 (h.1 hvF)).2, zero_mul]⟩
    · have h1 : ψF (v, 1) ≠ 0 := fun h1 => hvF ((hF2 v).2 ⟨hv, h1⟩)
      exact ⟨ψG (v, 1) / ψF (v, 1), div_nonneg_of_nonpos (hG1 v hv) (hF1 v hv), by field_simp⟩
  let φ : Eu N →ₗ[ℝ] ℝ := (ψG - c • ψF).comp (LinearMap.inl ℝ _ _)
  have hφ : ∀ x, φ (x - v) = ψG (x, 1) - c * ψF (x, 1) := fun x => by
    have : φ (x - v) = (ψG - c • ψF) (x - v, 0) := rfl
    rw [this, map_lift_sub]; simp [hcv]
  have hφF : ∀ x ∈ F.1, φ (x - v) = ψG (x, 1) := fun x hx => by
    rw [hφ, ((hF2 x).1 hx).2, mul_zero, sub_zero]
  have hle : ∀ z ∈ coneOf v F, φ z ≤ 0 := by
    intro z hz
    rcases mem_coneOf.1 hz with rfl | ⟨t, ht, x, hx, rfl⟩
    · rw [map_zero]
    · rw [map_smul, smul_eq_mul, hφF x hx]
      exact mul_nonpos_of_nonneg_of_nonpos ht.le (hG1 x (F.2.subset hx))
  have h1 : ∀ z ∈ coneOf v F, z ∈ coneOf v G → φ z = 0 := by
    intro z hz hz'
    refine le_antisymm (hle z hz) ?_
    rcases mem_coneOf.1 hz' with rfl | ⟨t, ht, x, hx, rfl⟩
    · rw [map_zero]
    · rw [map_smul, smul_eq_mul, hφ, ((hG2 x).1 hx).2]
      have := mul_nonpos_of_nonneg_of_nonpos hc (hF1 x (G.2.subset hx))
      exact mul_nonneg ht.le (by linarith)
  have h2 : ∀ z ∈ coneOf v F, φ z = 0 → z ∈ coneOf v H := by
    intro z hz hz'
    rcases mem_coneOf.1 hz with rfl | ⟨t, ht, x, hx, rfl⟩
    · exact zero_mem_coneOf _
    · rw [map_smul, smul_eq_mul, hφF x hx] at hz'
      exact mem_coneOf.2 (Or.inr ⟨t, ht, x, (hH x).2 ⟨hx, (hG2 x).2 ⟨F.2.subset hx, (mul_eq_zero.1 hz').resolve_left ht.ne'⟩⟩, rfl⟩)
  have h3 : coneOf v H ⊆ coneOf v F ∩ coneOf v G := fun z hz =>
    ⟨coneOf_mono (show H ≤ F from fun x hx => ((hH x).1 hx).1) hz, coneOf_mono (show H ≤ G from fun x hx => ((hH x).1 hx).2) hz⟩
  refine ⟨Set.Subset.antisymm (fun z hz => h2 z hz.1 (h1 z hz.1 hz.2)) h3, φ, hle, ?_⟩
  ext z
  exact ⟨fun hz => ⟨hz.1, h1 z hz.1 hz.2⟩, fun hz => h3 (h2 z hz.1 hz.2)⟩

/-- The fan of the faces of the cone of `P` at `v`. -/
def vertexFan : Fan N where
  cones := {σ | ∃ F : Face P, v ∈ F.1 ∧ σ = coneOf v F}
  finite := (Set.finite_range (coneOf (P := P) v)).subset (by rintro _ ⟨F, _, rfl⟩; exact ⟨F, rfl⟩)
  zero_mem := ⟨V, by rw [hV]; rfl, by
    ext z
    rw [mem_coneOf, hV]
    constructor
    · intro h; exact Or.inl h
    · rintro (rfl | ⟨t, ht, x, rfl, rfl⟩)
      · rfl
      · simp⟩
  polyhedral := by rintro _ ⟨F, _, rfl⟩; exact coneOf_polyhedral F
  pointed := by rintro _ ⟨F, _, rfl⟩ z h1 h2; exact coneOf_pointed hv hV F h1 h2
  face_mem := by
    rintro _ ⟨F, hF, rfl⟩ τ h
    obtain ⟨G, _, h1, h2⟩ := face_coneOf hv F h
    exact ⟨G, h2 hF, h1⟩
  inter := by
    rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩
    obtain ⟨H, hH⟩ := face_inf P F G
    exact (inter_coneOf hv hH (iff_of_true hF hG)).2

/-- The fan of the cones over the faces that do not contain `v`. -/
def awayFan : Fan N where
  cones := {σ | ∃ F : Face P, v ∉ F.1 ∧ σ = coneOf v F}
  finite := (Set.finite_range (coneOf (P := P) v)).subset (by rintro _ ⟨F, _, rfl⟩; exact ⟨F, rfl⟩)
  zero_mem := ⟨⊥, id, by
    ext z
    rw [mem_coneOf]
    constructor
    · intro h; exact Or.inl h
    · rintro (rfl | ⟨t, ht, x, hx, rfl⟩)
      · rfl
      · exact hx.elim⟩
  polyhedral := by rintro _ ⟨F, _, rfl⟩; exact coneOf_polyhedral F
  pointed := by rintro _ ⟨F, _, rfl⟩ z h1 h2; exact coneOf_pointed hv hV F h1 h2
  face_mem := by
    rintro _ ⟨F, hF, rfl⟩ τ h
    obtain ⟨G, h0, h1, h2⟩ := face_coneOf hv F h
    exact ⟨G, fun h => hF (h0 h), h1⟩
  inter := by
    rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩
    obtain ⟨H, hH⟩ := face_inf P F G
    exact (inter_coneOf hv hH (iff_of_false hF hG)).2

omit hV in
/-- Every point of the cone over a face containing `v` is in the cone over a face that is contained in
this face and does not contain `v`. -/
lemma exists_away {F : Face P} (hF : v ∈ F.1) {z : Eu N} (hz : z ∈ coneOf v F) :
    ∃ G : Face P, v ∉ G.1 ∧ G ≤ F ∧ z ∈ coneOf v G := by
  rcases mem_coneOf.1 hz with rfl | ⟨t, ht, x, hx, rfl⟩
  · exact ⟨⊥, id, bot_le, zero_mem_coneOf _⟩
  by_cases hxv : x = v
  · exact ⟨⊥, id, bot_le, by rw [hxv, sub_self, smul_zero]; exact zero_mem_coneOf _⟩
  obtain ⟨G, y, s, h1, h2, h3, h4, h5⟩ := exists_exit P (F.2.subset hx) hxv
  have h6 : 0 < s := by linarith
  refine ⟨G, h1, h5 F hF hx, mem_coneOf.2 (Or.inr ⟨t / s, div_pos ht h6, y, h2, ?_⟩)⟩
  rw [h4, smul_smul, div_mul_cancel₀ _ h6.ne']

lemma isSubdivision_away : IsSubdivision (awayFan hv hV) (vertexFan hv hV) := by
  have h1 : ∀ F : Face P, coneOf v F ⊆ coneOf v (⊤ : Face P) := fun F => coneOf_mono le_top
  constructor
  · rintro _ ⟨F, _, rfl⟩
    exact ⟨_, ⟨⊤, hv, rfl⟩, h1 F⟩
  · refine Set.Subset.antisymm ?_ ?_
    · rintro z ⟨_, ⟨F, _, rfl⟩, hz⟩
      exact ⟨_, ⟨⊤, hv, rfl⟩, h1 F hz⟩
    · rintro z ⟨_, ⟨F, hF, rfl⟩, hz⟩
      obtain ⟨G, h2, _, h3⟩ := exists_away hv hF hz
      exact ⟨_, ⟨G, h2, rfl⟩, h3⟩

omit hV hv in
/-- The gauge of `P - v`. -/
noncomputable def vgauge (P : Polytope N) (v z : Eu N) : ℝ :=
  sInf {t | 0 ≤ t ∧ ∃ x ∈ P.carrier, z = t • (x - v)}

omit hV in
/-- A face that does not contain `v` has a linear function that is `1` on it and smaller on the rest of
the polytope, relative to `v`. -/
lemma exists_normal {F : Face P} (hF : v ∉ F.1) : ∃ a : Eu N →ₗ[ℝ] ℝ,
    ∀ x ∈ P.carrier, a (x - v) ≤ 1 ∧ (a (x - v) = 1 ↔ x ∈ F.1) := by
  obtain ⟨ψ, h1, h2⟩ := face_fun P F
  have h3 : ψ (v, 1) < 0 := lt_of_le_of_ne (h1 v hv) fun h => hF ((h2 v).2 ⟨hv, h⟩)
  refine ⟨(-ψ (v, 1))⁻¹ • ψ.comp (LinearMap.inl ℝ _ _), fun x hx => ?_⟩
  have e : ((-ψ (v, 1))⁻¹ • ψ.comp (LinearMap.inl ℝ _ _)) (x - v) = (ψ (x, 1) - ψ (v, 1)) / (-ψ (v, 1)) := by
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.inl_apply, map_lift_sub, smul_eq_mul, inv_mul_eq_div]
  have h4 : 0 < -ψ (v, 1) := neg_pos.2 h3
  rw [e]
  constructor
  · rw [div_le_one h4]; linarith [h1 x hx]
  · rw [div_eq_one_iff_eq h4.ne', h2]
    exact ⟨fun h => ⟨hx, by linarith⟩, fun h => by linarith [h.2]⟩

omit hV in
lemma vgauge_eq {F : Face P} (hF : v ∉ F.1) {x : Eu N} (hx : x ∈ F.1) {t : ℝ} (ht : 0 ≤ t) :
    vgauge P v (t • (x - v)) = t := by
  obtain ⟨a, ha⟩ := exists_normal hv hF
  have hxP := F.2.subset hx
  refine IsLeast.csInf_eq ⟨⟨ht, x, hxP, rfl⟩, ?_⟩
  rintro s ⟨hs, y, hy, h⟩
  have h1 := congrArg a h
  rw [map_smul, map_smul, (ha x hxP).2.2 hx, smul_eq_mul, smul_eq_mul, mul_one] at h1
  rw [h1]; exact mul_le_of_le_one_right hs (ha y hy).1

lemma relStrictlyConvex_vgauge : RelStrictlyConvex (awayFan hv hV) (vertexFan hv hV) (vgauge P v) := by
  rintro _ ⟨G, hG, rfl⟩ _ ⟨F, hF, rfl⟩ _
  obtain ⟨a, ha⟩ := exists_normal hv hF
  have h0 : vgauge P v 0 = 0 := by
    refine IsLeast.csInf_eq ⟨⟨le_rfl, v, hv, by simp⟩, fun s hs => hs.1⟩
  refine ⟨a, fun z hz => ?_, fun z hz hz' => ?_⟩
  · rcases mem_coneOf.1 hz with rfl | ⟨t, ht, x, hx, rfl⟩
    · rw [map_zero, h0]
    · rw [vgauge_eq hv hF hx ht.le, map_smul, (ha x (F.2.subset hx)).2.2 hx, smul_eq_mul, mul_one]
  · obtain ⟨H, h1, _, h3⟩ := exists_away hv hG hz
    rcases mem_coneOf.1 h3 with rfl | ⟨t, ht, x, hx, rfl⟩
    · exact absurd (zero_mem_coneOf F) hz'
    · rw [vgauge_eq hv h1 hx ht.le, map_smul, smul_eq_mul]
      have h4 := ha x (H.2.subset hx)
      refine mul_lt_of_lt_one_right ht (lt_of_le_of_ne h4.1 fun h => hz' ?_)
      exact mem_coneOf.2 (Or.inr ⟨t, ht, x, h4.2.1 h, rfl⟩)

end cones

end AugmentedChowSimplexMinimum
