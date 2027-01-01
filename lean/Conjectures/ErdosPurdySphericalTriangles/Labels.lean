import Conjectures.ErdosPurdySphericalTriangles.Completion

/-!
# Labels, normalization and the quadratic bound

Each similar triangle on a sphere gets a labelling in which the angles at `x` and `z` are not
right. The sphere is moved to the unit sphere. Two sites then admit at most two completions, which
gives the elementary bound `2 n²`.
-/

namespace ErdosPurdySphericalTriangles

open Finset

/-- The admissible ratios for sides `p = |x-y|`, `q = |y-z|`, `r = |x-z|` without a right angle at
`x` or `z`. -/
theorem shape_of_sides {p q r : ℝ} (h : IsTriangle p q r) (hx : q ^ 2 ≠ p ^ 2 + r ^ 2)
    (hz : p ^ 2 ≠ q ^ 2 + r ^ 2) : Shape (r ^ 2 / p ^ 2) (q ^ 2 / p ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hp : 0 < p := by linarith
  have hq : 0 < q := by linarith
  have hr : 0 < r := by linarith
  refine ⟨by positivity, by positivity, ?_, ?_, ?_⟩
  · intro hc; apply hz; field_simp at hc; linarith
  · intro hc; apply hx; field_simp at hc; linarith
  · have e : 4 * (r ^ 2 / p ^ 2) * (q ^ 2 / p ^ 2) - (1 - r ^ 2 / p ^ 2 - q ^ 2 / p ^ 2) ^ 2
        = (p + q + r) * (q + r - p) * (p + q - r) * (p + r - q) / p ^ 4 := by
      field_simp; ring
    have : 0 < (p + q + r) * (q + r - p) * (p + q - r) * (p + r - q) / p ^ 4 := by
      have a1 : 0 < q + r - p := by linarith
      have a2 : 0 < p + q - r := by linarith
      have a3 : 0 < p + r - q := by linarith
      positivity
    linarith

theorem tri_of_dist {x y z : Site} (hx : OnSphere x) (hy : OnSphere y) (hz : OnSphere z)
    {p q r t : ℝ} (hp : 0 < p) (h1 : dist x y = t * p) (h2 : dist y z = t * q)
    (h3 : dist x z = t * r) : Tri (r ^ 2 / p ^ 2) (q ^ 2 / p ^ 2) x y z := by
  have e1 := dist_sq_sphere hx hy
  have e2 := dist_sq_sphere hy hz
  have e3 := dist_sq_sphere hx hz
  rw [h1] at e1; rw [h2] at e2; rw [h3] at e3
  have f : 1 - dot x y = t ^ 2 * p ^ 2 / 2 := by linarith
  refine ⟨hx, hy, hz, ?_, ?_⟩ <;> rw [f] <;> field_simp <;> linarith

/-- Every nondegenerate shape has admissible ratios such that each similar triple of sites of the
unit sphere can be labelled by (1). -/
theorem exists_labels {a b c : ℝ} (h : IsTriangle a b c) :
    ∃ k l : ℝ, Shape k l ∧ ∀ U : Finset Site, (∀ p ∈ U, OnSphere p) → SimilarTo a b c U →
      ∃ x y z : Site, U = {x, y, z} ∧ x ≠ y ∧ Tri k l x y z := by
  have h' := h
  obtain ⟨h1, h2, h3⟩ := h'
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have hc : 0 < c := by linarith
  by_cases hx : b ^ 2 = a ^ 2 + c ^ 2
  · refine ⟨b ^ 2 / a ^ 2, c ^ 2 / a ^ 2, shape_of_sides ⟨by linarith, by linarith, by linarith⟩
      (by nlinarith) (by nlinarith), ?_⟩
    rintro U hU ⟨x, y, z, rfl, t, ht, e1, e2, e3⟩
    refine ⟨y, x, z, by ext; simp; tauto, ?_, tri_of_dist (hU y (by simp)) (hU x (by simp))
      (hU z (by simp)) ha (by rw [dist_comm, e1]) (by rw [dist_comm, e3]) e2⟩
    intro hh; rw [hh, dist_self] at e1; exact (mul_pos ht ha).ne e1
  by_cases hz : a ^ 2 = b ^ 2 + c ^ 2
  · refine ⟨a ^ 2 / c ^ 2, b ^ 2 / c ^ 2, shape_of_sides ⟨by linarith, by linarith, by linarith⟩
      (by nlinarith) (by nlinarith), ?_⟩
    rintro U hU ⟨x, y, z, rfl, t, ht, e1, e2, e3⟩
    refine ⟨x, z, y, by ext; simp; tauto, ?_, tri_of_dist (hU x (by simp)) (hU z (by simp))
      (hU y (by simp)) hc (by rw [dist_comm, e3]) (by rw [dist_comm, e2]) e1⟩
    intro hh; rw [hh, dist_self] at e3; exact (mul_pos ht hc).ne e3
  · refine ⟨c ^ 2 / a ^ 2, b ^ 2 / a ^ 2, shape_of_sides h hx hz, ?_⟩
    rintro U hU ⟨x, y, z, rfl, t, ht, e1, e2, e3⟩
    refine ⟨x, y, z, rfl, ?_, tri_of_dist (hU x (by simp)) (hU y (by simp))
      (hU z (by simp)) ha e1 e2 (by rw [dist_comm, e3])⟩
    intro hh; rw [hh, dist_self] at e1; exact (mul_pos ht ha).ne e1

theorem onSphere_iff {x : Site} : OnSphere x ↔ dist x 0 = 1 := by
  have h : dist x 0 ^ 2 = dot x x := by
    rw [dist_sq]; simp [dot]
  unfold OnSphere
  rw [← h]
  constructor
  · intro h; nlinarith [dist_nonneg (x := x) (y := (0 : Site))]
  · intro h; rw [h]; norm_num

/-- Counting on an arbitrary sphere reduces to the unit sphere. -/
theorem normalize {o : Site} {r : ℝ} (hr : 0 < r) (P : Finset Site) (hP : ∀ p ∈ P, dist p o = r) :
    ∃ Q : Finset Site, Q.card = P.card ∧ (∀ p ∈ Q, OnSphere p) ∧
      ∀ a b c : ℝ, triangleCount P a b c = triangleCount Q a b c := by
  classical
  let f : Site → Site := fun p => r⁻¹ • (p - o)
  have hf : Function.Injective f := by
    intro p q h
    have := smul_right_injective Site (inv_ne_zero hr.ne') h
    exact sub_left_injective this
  have hd : ∀ p q, dist (f p) (f q) = r⁻¹ * dist p q := by
    intro p q
    simp only [f]
    rw [dist_smul₀, dist_sub_right, Real.norm_of_nonneg (by positivity)]
  refine ⟨P.image f, card_image_of_injective _ hf, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    rw [onSphere_iff]
    have h0 : f o = 0 := by simp [f]
    rw [← h0, hd, hP p hp]; field_simp
  · intro a b c
    unfold triangleCount
    rw [← card_image_of_injective _ (image_injective hf)]
    congr 1
    ext U
    simp only [mem_image, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨V, ⟨⟨h1, h2⟩, x, y, z, rfl, t, ht, e1, e2, e3⟩, rfl⟩
      refine ⟨⟨image_subset_image h1, by rw [card_image_of_injective _ hf, h2]⟩,
        f x, f y, f z, by simp [image_insert], r⁻¹ * t, by positivity, ?_, ?_, ?_⟩ <;>
      rw [hd] <;> simp only [e1, e2, e3] <;> ring
    · rintro ⟨⟨h1, h2⟩, x, y, z, rfl, t, ht, e1, e2, e3⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.mp (h1 (by simp : x ∈ _))
      obtain ⟨y, hy, rfl⟩ := mem_image.mp (h1 (by simp : y ∈ _))
      obtain ⟨z, hz, rfl⟩ := mem_image.mp (h1 (by simp : z ∈ _))
      have hi : ({x, y, z} : Finset Site).image f = {f x, f y, f z} := by simp [image_insert]
      have inv : ∀ p q s : ℝ, r⁻¹ * p = t * q → p = r * t * q := by
        intro p q _ h; rw [mul_assoc, ← h]; field_simp
      rw [hd] at e1 e2 e3
      refine ⟨{x, y, z}, ⟨⟨?_, ?_⟩, x, y, z, rfl, r * t, by positivity, inv _ _ 0 e1, inv _ _ 0 e2,
        inv _ _ 0 e3⟩, hi⟩
      · intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      · rw [← hi, card_image_of_injective _ hf] at h2; exact h2

open Classical in
/-- The labelled triangles on `P`. -/
noncomputable def labelled (k l : ℝ) (P : Finset Site) : Finset (Site × Site × Site) :=
  (P ×ˢ P ×ˢ P).filter fun t => t.1 ≠ t.2.1 ∧ Tri k l t.1 t.2.1 t.2.2

theorem mem_labelled {k l : ℝ} {P : Finset Site} {x y z : Site} :
    (x, y, z) ∈ labelled k l P ↔ x ∈ P ∧ y ∈ P ∧ z ∈ P ∧ x ≠ y ∧ Tri k l x y z := by
  classical
  simp [labelled, and_assoc]

/-- The unordered count is at most the number of labelled triangles. -/
theorem triangleCount_le_labelled {a b c : ℝ} (h : IsTriangle a b c) :
    ∃ k l : ℝ, Shape k l ∧ ∀ P : Finset Site, (∀ p ∈ P, OnSphere p) →
      triangleCount P a b c ≤ (labelled k l P).card := by
  classical
  obtain ⟨k, l, hs, H⟩ := exists_labels h
  refine ⟨k, l, hs, fun P hP => ?_⟩
  refine card_le_card_of_surjOn (fun t => {t.1, t.2.1, t.2.2}) ?_
  intro U hU
  obtain ⟨hU, hsim⟩ := mem_filter.mp hU
  obtain ⟨hU, -⟩ := mem_powersetCard.mp hU
  obtain ⟨x, y, z, rfl, hxy, ht⟩ := H U (fun p hp => hP p (hU hp)) hsim
  exact ⟨(x, y, z), mem_labelled.mpr ⟨hU (by simp), hU (by simp), hU (by simp), hxy, ht⟩, rfl⟩

/-- Two distinct sites in the roles `x` and `y` admit at most two completions. -/
theorem card_completions {k l : ℝ} (hs : Shape k l) {x y : Site} (hxy : x ≠ y) (Z : Finset Site)
    (hZ : ∀ z ∈ Z, Tri k l x y z) : Z.card ≤ 2 := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · simp
  have h := hZ w hw
  have h1 := dot_lt_one h.hx h.hy hxy
  have h2 := h.h0_le hs hxy
  exact card_two_planes (gram_ne h.hx h.hy h1.ne (by linarith [(h0_mem hs).1])) _ _ Z
    fun z hz => ⟨(hZ z hz).hz, (hZ z hz).xz, (hZ z hz).yz⟩

/-- The elementary quadratic bound on a sphere. -/
theorem quadratic_bound {o : Site} {r : ℝ} (hr : 0 < r) (P : Finset Site)
    (hP : ∀ p ∈ P, dist p o = r) {a b c : ℝ} (h : IsTriangle a b c) :
    triangleCount P a b c ≤ 2 * P.card ^ 2 := by
  classical
  obtain ⟨Q, hQ, hS, hc⟩ := normalize hr P hP
  obtain ⟨k, l, hs, H⟩ := triangleCount_le_labelled h
  rw [hc, ← hQ]
  refine (H Q hS).trans ?_
  have := card_le_mul_card_image_of_maps_to (s := labelled k l Q) (t := Q ×ˢ Q)
    (f := fun t => (t.1, t.2.1)) (fun t ht => by
      obtain ⟨x, y, z⟩ := t
      have := mem_labelled.mp ht
      exact mem_product.mpr ⟨this.1, this.2.1⟩) 2 (by
      rintro ⟨x, y⟩ -
      by_cases hxy : x = y
      · rw [card_eq_zero.mpr]; · norm_num
        apply filter_eq_empty_iff.mpr
        rintro ⟨x', y', z'⟩ ht he
        have h1 := (mem_labelled.mp ht).2.2.2.1
        simp only [Prod.mk.injEq] at he
        exact h1 (by rw [he.1, he.2, hxy])
      · rw [← card_image_of_injOn (f := fun t : Site × Site × Site => t.2.2)]
        · apply card_completions hs hxy
          intro z hz
          obtain ⟨⟨x', y', z'⟩, ht, hzz⟩ := mem_image.mp hz
          obtain ⟨ht1, he⟩ := mem_filter.mp ht
          simp only [Prod.mk.injEq] at he hzz
          rw [← he.1, ← he.2, ← hzz]
          exact (mem_labelled.mp ht1).2.2.2.2
        · rintro ⟨x1, y1, z1⟩ h1 ⟨x2, y2, z2⟩ h2 he
          have e1 := (mem_filter.mp h1).2
          have e2 := (mem_filter.mp h2).2
          simp only [Prod.mk.injEq] at e1 e2 he ⊢
          exact ⟨e1.1.trans e2.1.symm, e1.2.trans e2.2.symm, he⟩)
  rw [card_product] at this
  nlinarith

end ErdosPurdySphericalTriangles
