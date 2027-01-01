import Conjectures.ErdosPurdySphericalTriangles.Labels

/-!
# Lower-bound examples

The grid construction of Section 9 gives `m⁴` right isosceles triangles on `5m³` sites of the unit
sphere, and hence order `n^(4/3)` for every `n ≥ 5`. A planar triangular lattice patch has
quadratically many equilateral triangles.
-/

namespace ErdosPurdySphericalTriangles

open Finset

theorem triangleCount_mono {P Q : Finset Site} (h : P ⊆ Q) (a b c : ℝ) :
    triangleCount P a b c ≤ triangleCount Q a b c := by
  classical
  exact card_le_card (filter_subset_filter _ (powersetCard_mono h))

/-- The unit vector in the direction of `(p, q, r)`. -/
noncomputable def unit (p q r : ℝ) : Site := (√(p ^ 2 + q ^ 2 + r ^ 2))⁻¹ • !₂[p, q, r]

theorem unit_apply (p q r : ℝ) : unit p q r 0 = (√(p ^ 2 + q ^ 2 + r ^ 2))⁻¹ * p ∧
    unit p q r 1 = (√(p ^ 2 + q ^ 2 + r ^ 2))⁻¹ * q ∧
    unit p q r 2 = (√(p ^ 2 + q ^ 2 + r ^ 2))⁻¹ * r := by
  simp [unit]

theorem unit_sphere {p q r : ℝ} (h : 0 < p ^ 2 + q ^ 2 + r ^ 2) : OnSphere (unit p q r) := by
  obtain ⟨h0, h1, h2⟩ := unit_apply p q r
  unfold OnSphere dot
  rw [h0, h1, h2]
  have := Real.sq_sqrt h.le
  have h3 := Real.sqrt_pos.mpr h
  field_simp
  linarith

/-- Positive multiples give the same unit vector only when the directions agree. -/
theorem unit_eq {p q r p' q' r' : ℝ} (h : 0 < p ^ 2 + q ^ 2 + r ^ 2)
    (h' : 0 < p' ^ 2 + q' ^ 2 + r' ^ 2) (e : unit p q r = unit p' q' r') :
    ∃ t : ℝ, 0 < t ∧ p = t * p' ∧ q = t * q' ∧ r = t * r' := by
  obtain ⟨h0, h1, h2⟩ := unit_apply p q r
  obtain ⟨g0, g1, g2⟩ := unit_apply p' q' r'
  rw [e] at h0 h1 h2
  have a := Real.sqrt_pos.mpr h
  have b := Real.sqrt_pos.mpr h'
  refine ⟨√(p ^ 2 + q ^ 2 + r ^ 2) / √(p' ^ 2 + q' ^ 2 + r' ^ 2), by positivity, ?_, ?_, ?_⟩
  · have := h0.symm.trans g0; field_simp at this ⊢; linarith
  · have := h1.symm.trans g1; field_simp at this ⊢; linarith
  · have := h2.symm.trans g2; field_simp at this ⊢; linarith

theorem neg_sphere {x : Site} (h : OnSphere x) : OnSphere (-x) := by
  unfold OnSphere dot at *; simpa using h

theorem dot_neg_left (x y : Site) : dot (-x) y = -dot x y := by unfold dot; simp; ring

/-- The first vector family, the normalization of `(i, j, 1)`. -/
noncomputable def uvec (p : ℕ × ℕ) : Site := unit p.1 p.2 1

/-- The second vector family, the normalization of `(a, -1, b)`. -/
noncomputable def wvecs (p : ℕ × ℕ) : Site := unit p.1 (-1) p.2

theorem uvec_sphere (p : ℕ × ℕ) : OnSphere (uvec p) := unit_sphere (by positivity)
theorem wvecs_sphere (p : ℕ × ℕ) : OnSphere (wvecs p) := unit_sphere (by positivity)

theorem uvec_inj : Function.Injective uvec := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  obtain ⟨t, -, h1, h2, h3⟩ := unit_eq (by positivity) (by positivity) h
  have : t = 1 := by linarith
  subst this
  simp only [one_mul, Nat.cast_inj] at h1 h2
  rw [h1, h2]

theorem wvecs_inj : Function.Injective wvecs := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  obtain ⟨t, -, h1, h2, h3⟩ := unit_eq (by positivity) (by positivity) h
  have : t = 1 := by linarith
  subst this
  simp only [one_mul, Nat.cast_inj] at h1 h3
  rw [h1, h3]

theorem uvec_two (p : ℕ × ℕ) : 0 < uvec p 2 := by
  unfold uvec; rw [(unit_apply _ _ _).2.2]; positivity

theorem uvec_one (p : ℕ × ℕ) : 0 ≤ uvec p 1 := by
  unfold uvec; rw [(unit_apply _ _ _).2.1]; positivity

theorem wvecs_one (p : ℕ × ℕ) : wvecs p 1 < 0 := by
  unfold wvecs; rw [(unit_apply _ _ _).2.1]
  have : 0 < (√((p.1 : ℝ) ^ 2 + (-1) ^ 2 + (p.2 : ℝ) ^ 2))⁻¹ := by positivity
  linarith

theorem wvecs_two (p : ℕ × ℕ) : 0 ≤ wvecs p 2 := by
  unfold wvecs; rw [(unit_apply _ _ _).2.2]; positivity

/-- The sites of the grid construction. -/
noncomputable def grid (m : ℕ) : Finset Site :=
  ((Icc 1 m ×ˢ Icc 1 (2 * m ^ 2)).map ⟨uvec, uvec_inj⟩).disjUnion
    (((Icc 1 m ×ˢ Icc 1 (2 * m ^ 2)).map ⟨fun p => -uvec p, neg_injective.comp uvec_inj⟩).disjUnion
      ((Icc 1 m ×ˢ Icc 1 (m ^ 2)).map ⟨wvecs, wvecs_inj⟩) (by
        rw [disjoint_left]
        intro x h1 h2
        obtain ⟨p, -, rfl⟩ := mem_map.mp h1
        obtain ⟨q, -, h⟩ := mem_map.mp h2
        have e : wvecs q 2 = -uvec p 2 := by
          change wvecs q = -uvec p at h; rw [h]; rfl
        have := uvec_two p; have := wvecs_two q; linarith)) (by
    rw [disjoint_left]
    intro x h1 h2
    obtain ⟨p, -, rfl⟩ := mem_map.mp h1
    rcases mem_disjUnion.mp h2 with h2 | h2
    · obtain ⟨q, -, h⟩ := mem_map.mp h2
      have e : uvec p 2 = -uvec q 2 := by
        change -uvec q = uvec p at h; rw [← h]; rfl
      have := uvec_two p; have := uvec_two q; linarith
    · obtain ⟨q, -, h⟩ := mem_map.mp h2
      have e : wvecs q 1 = uvec p 1 := by
        change wvecs q = uvec p at h; rw [h]
      have := uvec_one p; have := wvecs_one q; linarith)

/-- The grid has `5m³` distinct sites. -/
theorem grid_card (m : ℕ) : (grid m).card = 5 * m ^ 3 := by
  simp only [grid, card_disjUnion, card_map, card_product, Nat.card_Icc, Nat.add_sub_cancel]
  ring

theorem grid_sphere (m : ℕ) : ∀ p ∈ grid m, OnSphere p := by
  intro p hp
  rcases mem_disjUnion.mp hp with h | h
  · obtain ⟨q, -, rfl⟩ := mem_map.mp h; exact uvec_sphere q
  rcases mem_disjUnion.mp h with h | h
  · obtain ⟨q, -, rfl⟩ := mem_map.mp h; exact neg_sphere (uvec_sphere q)
  · obtain ⟨q, -, rfl⟩ := mem_map.mp h; exact wvecs_sphere q

theorem perp (i a b : ℕ) : dot (uvec (i, a * i + b)) (wvecs (a, b)) = 0 := by
  unfold dot uvec wvecs
  rw [(unit_apply _ _ _).1, (unit_apply _ _ _).1, (unit_apply _ _ _).2.1, (unit_apply _ _ _).2.1,
    (unit_apply _ _ _).2.2, (unit_apply _ _ _).2.2]
  push_cast; ring

theorem dist_of_dot {x y : Site} (hx : OnSphere x) (hy : OnSphere y) {c : ℝ} (hc : 0 ≤ c)
    (h : 2 * (1 - dot x y) = c ^ 2) : dist x y = c := by
  have := dist_sq_sphere hx hy
  rw [h] at this
  exact (sq_eq_sq₀ dist_nonneg hc).mp this

/-- An antipodal pair and a perpendicular vector form a right isosceles triangle. -/
theorem antipodal_similar {u w : Site} (hu : OnSphere u) (hw : OnSphere w) (h : dot u w = 0) :
    SimilarTo 2 √2 √2 {u, -u, w} := by
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hn := neg_sphere hu
  refine ⟨u, -u, w, rfl, 1, one_pos, ?_, ?_, ?_⟩
  · refine dist_of_dot hu hn (by norm_num) ?_
    rw [dot_comm, dot_neg_left, hu]; norm_num
  · refine dist_of_dot hn hw (by positivity) ?_
    rw [dot_neg_left, h, one_mul, h2]; norm_num
  · refine dist_of_dot hw hu (by positivity) ?_
    rw [dot_comm, h, one_mul, h2]; norm_num

/-- The grid carries at least `m⁴` right isosceles triangles with sides `2, √2, √2`. -/
theorem grid_count (m : ℕ) : m ^ 4 ≤ triangleCount (grid m) 2 √2 √2 := by
  classical
  have hc : (Icc 1 m ×ˢ Icc 1 m ×ˢ Icc 1 (m ^ 2)).card = m ^ 4 := by
    simp only [card_product, Nat.card_Icc, Nat.add_sub_cancel]; ring
  rw [← hc]
  refine card_le_card_of_injOn (fun t => {uvec (t.1, t.2.1 * t.1 + t.2.2),
    -uvec (t.1, t.2.1 * t.1 + t.2.2), wvecs t.2}) ?_ ?_
  · rintro ⟨i, a, b⟩ ht
    simp only [coe_product, Set.mem_prod, mem_coe, mem_Icc] at ht
    obtain ⟨⟨i1, i2⟩, ⟨a1, a2⟩, b1, b2⟩ := ht
    set u := uvec (i, a * i + b) with hu
    have hus : OnSphere u := uvec_sphere _
    have hws : OnSphere (wvecs (a, b)) := wvecs_sphere _
    have hp : dot u (wvecs (a, b)) = 0 := perp i a b
    have hmem : (i, a * i + b) ∈ Icc 1 m ×ˢ Icc 1 (2 * m ^ 2) := by
      simp only [mem_product, mem_Icc]
      refine ⟨⟨i1, i2⟩, by omega, ?_⟩
      nlinarith [Nat.mul_le_mul a2 i2]
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, antipodal_similar hus hws hp⟩
    · intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact mem_disjUnion.mpr (Or.inl (mem_map.mpr ⟨_, hmem, rfl⟩))
      · exact mem_disjUnion.mpr (Or.inr (mem_disjUnion.mpr (Or.inl (mem_map.mpr ⟨_, hmem, rfl⟩))))
      · exact mem_disjUnion.mpr (Or.inr (mem_disjUnion.mpr (Or.inr (mem_map.mpr
          ⟨(a, b), by simp [a1, a2, b1, b2], rfl⟩))))
    · rw [card_eq_three]
      refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
      · intro h
        have : u 2 = -u 2 := congrFun (congrArg (fun v : Site => (v : Fin 3 → ℝ)) h) 2
        have := uvec_two (i, a * i + b); rw [← hu] at this; linarith
      · intro h; rw [← h] at hp; rw [hus] at hp; norm_num at hp
      · intro h; rw [← h, dot_comm, dot_neg_left, hus] at hp; norm_num at hp
  · rintro ⟨i, a, b⟩ - ⟨i', a', b'⟩ - h
    change ({_, _, _} : Finset Site) = {_, _, _} at h
    dsimp only at h
    have h1 : uvec (i, a * i + b) = uvec (i', a' * i' + b') := by
      have : uvec (i, a * i + b) ∈ ({uvec (i', a' * i' + b'), -uvec (i', a' * i' + b'),
        wvecs (a', b')} : Finset Site) := by rw [← h]; simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h | h
      · exact h
      · have e : uvec (i, a * i + b) 2 = -uvec (i', a' * i' + b') 2 := by rw [h]; rfl
        have := uvec_two (i, a * i + b); have := uvec_two (i', a' * i' + b'); linarith
      · have e : uvec (i, a * i + b) 1 = wvecs (a', b') 1 := by rw [h]
        have := uvec_one (i, a * i + b); have := wvecs_one (a', b'); linarith
    have h2 : wvecs (a, b) = wvecs (a', b') := by
      have : wvecs (a, b) ∈ ({uvec (i', a' * i' + b'), -uvec (i', a' * i' + b'),
        wvecs (a', b')} : Finset Site) := by rw [← h]; simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h | h
      · have e : wvecs (a, b) 1 = uvec (i', a' * i' + b') 1 := by rw [h]
        have := uvec_one (i', a' * i' + b'); have := wvecs_one (a, b); linarith
      · have e : wvecs (a, b) 2 = -uvec (i', a' * i' + b') 2 := by rw [h]; rfl
        have := uvec_two (i', a' * i' + b'); have := wvecs_two (a, b); linarith
      · exact h
    have e1 := uvec_inj h1
    have e2 := wvecs_inj h2
    simp only [Prod.mk.injEq] at e1 e2
    rw [e1.1, e2.1, e2.2]

/-- The unit sphere is infinite. -/
theorem sphere_infinite : {x : Site | OnSphere x}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ => uvec (n, 0))
    (fun _ _ h => (Prod.mk.inj (uvec_inj h)).1) fun _ => uvec_sphere _

/-- For every `n ≥ 5` some `n` sites of the unit sphere carry at least `n^(4/3)/160` right
isosceles triangles with sides `2, √2, √2`. -/
theorem lower_bound (n : ℕ) (hn : 5 ≤ n) : ∃ P : Finset Site, P.card = n ∧
    (∀ p ∈ P, OnSphere p) ∧ (n : ℝ) ^ ((4 : ℝ) / 3) / 160 ≤ triangleCount P 2 √2 √2 := by
  classical
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  set t : ℝ := ((n : ℝ) / 5) ^ ((1 : ℝ) / 3) with ht
  have ht0 : 0 ≤ (n : ℝ) / 5 := by positivity
  have ht3 : t ^ 3 = n / 5 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul ht0]; norm_num
  have ht1 : 1 ≤ t := Real.one_le_rpow (by linarith) (by norm_num)
  set m := ⌊t⌋₊ with hm
  have hm1 : (m : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hm2 : t < m + 1 := Nat.lt_floor_add_one t
  have hm3 : 1 ≤ m := Nat.le_floor (by simpa using ht1)
  have hm3' : (1 : ℝ) ≤ m := by exact_mod_cast hm3
  have hcard : (grid m).card ≤ n := by
    rw [grid_card]
    have : (5 : ℝ) * m ^ 3 ≤ n := by
      have : (m : ℝ) ^ 3 ≤ t ^ 3 := by gcongr
      linarith
    exact_mod_cast this
  obtain ⟨E, hE, hEc⟩ := (sphere_infinite.sdiff (grid m).finite_toSet).exists_subset_card_eq
    (n - (grid m).card)
  have hd : Disjoint (grid m) E := by
    rw [disjoint_left]; intro x h1 h2; exact (hE h2).2 h1
  refine ⟨grid m ∪ E, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint hd, hEc]; omega
  · intro p hp
    rcases mem_union.mp hp with h | h
    · exact grid_sphere m p h
    · exact (hE h).1
  · have h1 : m ^ 4 ≤ triangleCount (grid m ∪ E) 2 √2 √2 :=
      (grid_count m).trans (triangleCount_mono subset_union_left _ _ _)
    have h2 : (m : ℝ) ^ 4 ≤ triangleCount (grid m ∪ E) 2 √2 √2 := by exact_mod_cast h1
    refine le_trans ?_ h2
    have h3 : t ≤ 2 * m := by linarith
    have h4 : t ^ 4 ≤ (2 * m) ^ 4 := by gcongr
    have h5 : (n : ℝ) ^ ((4 : ℝ) / 3) = (5 : ℝ) ^ ((4 : ℝ) / 3) * t ^ 4 := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul ht0, Real.div_rpow (by positivity) (by norm_num)]
      norm_num
      field_simp
    have h6 : (5 : ℝ) ^ ((4 : ℝ) / 3) ≤ 10 := by
      have : ((5 : ℝ) ^ ((4 : ℝ) / 3)) ^ 3 = 625 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      by_contra hc
      push Not at hc
      have : (10 : ℝ) ^ 3 < ((5 : ℝ) ^ ((4 : ℝ) / 3)) ^ 3 := by gcongr
      linarith
    rw [h5]
    have h7 : (5 : ℝ) ^ ((4 : ℝ) / 3) * t ^ 4 ≤ 10 * (2 * m) ^ 4 := by gcongr
    nlinarith

/-- The lattice site `i + j ω` in the plane `x₂ = 0`, where `ω` is a primitive sixth root. -/
noncomputable def lat (p : ℕ × ℕ) : Site := !₂[(p.1 : ℝ) + p.2 / 2, √3 / 2 * p.2, 0]

theorem lat_inj : Function.Injective lat := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have h0 : lat (i, j) 0 = lat (i', j') 0 := by rw [h]
  have h1 : lat (i, j) 1 = lat (i', j') 1 := by rw [h]
  simp only [lat, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have h3 : √3 / 2 ≠ 0 := by positivity
  have hj : (j : ℝ) = j' := mul_left_cancel₀ h3 h1
  have hi : (i : ℝ) = i' := by rw [hj] at h0; linarith
  rw [Nat.cast_inj.mp hi, Nat.cast_inj.mp hj]

theorem lat_dist_sq (p q : ℕ × ℕ) : dist (lat p) (lat q) ^ 2 =
    ((p.1 : ℝ) - q.1) ^ 2 + (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) ^ 2 := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [dist_sq]
  simp only [dot, lat, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination ((p.2 : ℝ) - q.2) ^ 2 / 4 * h3

/-- Without the sphere hypothesis the growth can be quadratic. A planar lattice patch with `9m²`
sites has at least `m⁴` equilateral triangles. -/
theorem planar_quadratic (m : ℕ) : ∃ P : Finset Site, P.card = 9 * m ^ 2 ∧
    (∀ p ∈ P, p 2 = 0) ∧ m ^ 4 ≤ triangleCount P 1 1 1 := by
  classical
  refine ⟨(range (3 * m) ×ˢ range (3 * m)).map ⟨lat, lat_inj⟩, ?_, ?_, ?_⟩
  · simp only [card_map, card_product, card_range]; ring
  · intro p hp; obtain ⟨q, -, rfl⟩ := mem_map.mp hp; rfl
  have hc : ((range m ×ˢ range m) ×ˢ (Icc 1 m ×ˢ Icc 1 m)).card = m ^ 4 := by
    simp only [card_product, card_range, Nat.card_Icc, Nat.add_sub_cancel]; ring
  rw [← hc]
  let A : (ℕ × ℕ) × ℕ × ℕ → ℕ × ℕ := fun t => (m + t.1.1, t.1.2)
  let B : (ℕ × ℕ) × ℕ × ℕ → ℕ × ℕ := fun t => (m + t.1.1 + t.2.1, t.1.2 + t.2.2)
  let D : (ℕ × ℕ) × ℕ × ℕ → ℕ × ℕ := fun t => (m + t.1.1 - t.2.2, t.1.2 + t.2.1 + t.2.2)
  refine card_le_card_of_injOn (fun t => ({A t, B t, D t} : Finset (ℕ × ℕ)).map
    ⟨lat, lat_inj⟩) ?_ ?_
  · rintro ⟨⟨i, j⟩, s, t⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_Icc, mem_range] at h
    obtain ⟨⟨i1, j1⟩, ⟨s1, s2⟩, t1, t2⟩ := h
    have ht : t ≤ m + i := by omega
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [map_subset_map]
      intro p hp
      simp only [A, B, D, mem_insert, mem_singleton] at hp
      simp only [mem_product, mem_range]
      rcases hp with rfl | rfl | rfl <;> dsimp only <;> omega
    · rw [card_map, card_eq_three]
      refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> intro h <;>
        simp only [A, B, D, Prod.mk.injEq] at h <;> omega
    · have hpos : (0 : ℝ) < (s : ℝ) ^ 2 + s * t + t ^ 2 := by
        have : (0 : ℝ) < s := by exact_mod_cast s1
        positivity
      refine ⟨lat (A ((i, j), s, t)), lat (B ((i, j), s, t)), lat (D ((i, j), s, t)),
        by simp [map_insert], √((s : ℝ) ^ 2 + s * t + t ^ 2), Real.sqrt_pos.mpr hpos, ?_, ?_, ?_⟩
      all_goals
        rw [mul_one, ← Real.sqrt_sq (dist_nonneg (x := lat _)), lat_dist_sq]
        congr 1
        simp only [A, B, D, Nat.cast_sub ht]
        push_cast
        ring
  · rintro ⟨⟨i, j⟩, s, t⟩ h ⟨⟨i', j'⟩, s', t'⟩ h' e
    simp only [coe_product, Set.mem_prod, mem_coe, mem_Icc, mem_range] at h h'
    have e := (map_inj (f := ⟨lat, lat_inj⟩)).mp e
    have a1 : A ((i, j), s, t) ∈ ({A ((i', j'), s', t'), B ((i', j'), s', t'),
      D ((i', j'), s', t')} : Finset (ℕ × ℕ)) := by rw [← e]; simp
    have a2 : B ((i, j), s, t) ∈ ({A ((i', j'), s', t'), B ((i', j'), s', t'),
      D ((i', j'), s', t')} : Finset (ℕ × ℕ)) := by rw [← e]; simp
    have a3 : D ((i, j), s, t) ∈ ({A ((i', j'), s', t'), B ((i', j'), s', t'),
      D ((i', j'), s', t')} : Finset (ℕ × ℕ)) := by rw [← e]; simp
    simp only [A, B, D, mem_insert, mem_singleton, Prod.mk.injEq] at a1 a2 a3
    simp only [Prod.mk.injEq]
    omega

end ErdosPurdySphericalTriangles
