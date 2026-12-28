import Conjectures.PureOTypeFive.Bound
import Conjectures.PureOTypeFive.Triangle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin

/-!
# Five triangles

Let `g 0, …, g 4` be monomials of degree `e = i + m` in three variables, ordered by decreasing
exponent of the last variable, and let `Γ` consist of their divisors. The divisors of degree `i` of
`g j` correspond to points `(x, y)` with `x + y ≤ m`, where the monomial is `g j` divided by
`x₁ ^ x * x₂ ^ y * x₃ ^ (m - x - y)`. The set `bad` contains the points where an exponent would be
negative and the points that already occur for an earlier generator.
-/

namespace PureOTypeFive

variable (g : Fin 5 → Tri) (m : ℕ)

/-- The point `(x, y)` of triangle `j` has a negative exponent or occurs in an earlier triangle. -/
def IsBad (j : Fin 5) (x y : ℕ) : Prop :=
  (g j).1 < x ∨ (g j).2.1 < y ∨ (g j).2.2 + x + y < m ∨
    ∃ k < j, (g j).1 - x ≤ (g k).1 ∧ (g j).2.1 - y ≤ (g k).2.1

open Classical in
/-- The set `E_j` of the written proof. -/
noncomputable def bad (j : Fin 5) : Finset (ℕ × ℕ) :=
  (tri (m + 1)).filter fun p => IsBad g m j p.1 p.2

open Classical in
/-- The number of points of `bad` in the top row. -/
noncomputable def top (j : Fin 5) : ℕ :=
  ((Finset.range (m + 1)).filter fun x => IsBad g m j x (m - x)).card

/-- The number of points with last exponent `-1` and the other exponents nonnegative. -/
def neg (j : Fin 5) : ℕ :=
  ((Finset.range (m + 1)).filter fun x =>
    x ≤ (g j).1 ∧ (g j).2.2 + 1 + x ≤ m ∧ m - (g j).2.2 - 1 - x ≤ (g j).2.1).card

variable {g m}

theorem mem_bad {j : Fin 5} {x y : ℕ} : (x, y) ∈ bad g m j ↔ x + y ≤ m ∧ IsBad g m j x y := by
  classical
  rw [bad, Finset.mem_filter, mem_tri, Nat.lt_succ_iff]

theorem neg_le (j : Fin 5) : neg g m j ≤ m + 1 - ((g j).2.2 + 1) := by
  rw [← Finset.card_range (m + 1 - ((g j).2.2 + 1))]
  refine Finset.card_le_card fun x hx => ?_
  have := (Finset.mem_filter.1 hx).2
  rw [Finset.mem_range]
  omega

/-- The corners of triangle `j`: two for the negative exponents, one for each earlier generator. -/
def corners (j : Fin 5) : Finset (Option (Option (Fin 5))) :=
  insert none (insert (some none) ((Finset.Iio j).image fun k => some (some k)))

theorem card_corners (j : Fin 5) : (corners j).card = j + 2 := by
  rw [corners, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun a b h => Option.some.inj (Option.some.inj h)),
    Fin.card_Iio]

/-- The first coordinate of a corner. -/
def cx (g : Fin 5 → Tri) (j : Fin 5) : Option (Option (Fin 5)) → ℕ
  | none => (g j).1 + 1
  | some none => 0
  | some (some k) => (g j).1 - (g k).1

/-- The second coordinate of a corner. -/
def cy (g : Fin 5 → Tri) (j : Fin 5) : Option (Option (Fin 5)) → ℕ
  | none => 0
  | some none => (g j).2.1 + 1
  | some (some k) => (g j).2.1 - (g k).2.1

theorem isBad_iff {j : Fin 5} {x y : ℕ} : IsBad g m j x y ↔
    (∃ ν ∈ corners j, cx g j ν ≤ x ∧ cy g j ν ≤ y) ∨ (g j).2.2 + x + y < m := by
  simp only [corners, Finset.mem_insert, Finset.mem_image, Finset.mem_Iio, exists_eq_or_imp]
  constructor
  · rintro (h | h | h | ⟨k, h1, h2, h3⟩)
    · exact Or.inl (Or.inl ⟨h, Nat.zero_le _⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨Nat.zero_le _, h⟩))
    · exact Or.inr h
    · refine Or.inl (Or.inr (Or.inr ⟨_, ⟨k, h1, rfl⟩, ?_, ?_⟩)) <;> simp only [cx, cy] <;> omega
  · rintro ((⟨h, -⟩ | ⟨-, h⟩ | ⟨_, ⟨k, h1, rfl⟩, h2, h3⟩) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · simp only [cx, cy] at h2 h3
      exact Or.inr (Or.inr (Or.inr ⟨k, h1, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inl h))

theorem top_eq (j : Fin 5) : top g m j = (row (corners j) (cx g j) (cy g j) m 0).card := by
  classical
  refine congrArg Finset.card (Finset.ext fun x => ?_)
  rw [Finset.mem_filter, Finset.mem_range, isBad_iff, mem_row]
  constructor
  · rintro ⟨h1, ⟨ν, h2, h3, h4⟩ | h⟩
    · exact ⟨by omega, ν, h2, h3, by omega⟩
    · omega
  · rintro ⟨h1, ν, h2, h3, h4⟩
    exact ⟨by omega, Or.inl ⟨ν, h2, h3, by omega⟩⟩

theorem corner_mem_bad {j : Fin 5} : ∀ ν ∈ corners j, ∀ x y, cx g j ν ≤ x → cy g j ν ≤ y →
    x + y ≤ m → (x, y) ∈ bad g m j :=
  fun ν hν _ _ h1 h2 h3 => mem_bad.2 ⟨h3, isBad_iff.2 (Or.inl ⟨ν, hν, h1, h2⟩)⟩

/-- Two disjoint triangles in a set of points. -/
theorem two_triangles {E : Finset (ℕ × ℕ)} {a p q : ℕ} (hp : p ≤ a + 1)
    (h1 : ∀ x y, x + y < p → (x, y) ∈ E) (h2 : ∀ x y, x + y < q → (a + 1 + x, y) ∈ E) :
    p * p + q * q ≤ 2 * E.card := by
  classical
  have h3 : tri p ∪ (tri q).image (fun z => (a + 1 + z.1, z.2)) ⊆ E := by
    refine Finset.union_subset (fun z hz => h1 _ _ (mem_tri.1 hz)) fun z hz => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    exact h2 _ _ (mem_tri.1 hw)
  have h4 := Finset.card_le_card h3
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective] at h4
  · have h5 := two_mul_card_tri p
    have h6 := two_mul_card_tri q
    rw [mul_add] at h5 h6
    omega
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h5 h6
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 h6
    have := mem_tri.1 h5
    have := (Prod.mk.inj hw).1
    omega

theorem two_triangles' {E : Finset (ℕ × ℕ)} {a p q : ℕ} (hp : p ≤ a + 1)
    (h1 : ∀ x y, x + y < p → (x, y) ∈ E) (h2 : ∀ x y, x + y < q → (x, a + 1 + y) ∈ E) :
    p * p + q * q ≤ 2 * E.card := by
  classical
  rw [← Finset.card_image_of_injective E Prod.swap_injective]
  exact two_triangles hp
    (fun x y h => Finset.mem_image.2 ⟨(y, x), h1 _ _ (by omega), rfl⟩)
    (fun x y h => Finset.mem_image.2 ⟨(y, a + 1 + x), h2 _ _ (by omega), rfl⟩)

theorem sq_add_le (p q : ℕ) : (p + q) * (p + q) ≤ 2 * (q * q + p * p) := by
  zify
  nlinarith [sq_nonneg ((p : ℤ) - q)]

/-- **Lemma 4.** -/
theorem bad_bound (hbig : 3 * m ≤ deg (g 0)) (j : Fin 5) :
    (top g m j + neg g m j) * (top g m j + neg g m j) ≤ (j + 3) * (2 * (bad g m j).card) := by
  classical
  have hneg : ∀ x y, (g j).2.2 + 1 + x + y ≤ m → (x, y) ∈ bad g m j :=
    fun x y h => mem_bad.2 ⟨by omega, Or.inr (Or.inr (Or.inl (by omega)))⟩
  by_cases hj : j = 0
  · subst hj
    by_cases hw : neg g m 0 = 0
    · rw [hw, add_zero]
      exact triangle_bound_two (card_corners 0) (top_eq 0) corner_mem_bad
    · have hlt : (g 0).2.2 < m := by
        have := neg_le (g := g) (m := m) 0
        omega
      simp only [deg] at hbig
      have key : top g m 0 * top g m 0 + neg g m 0 * neg g m 0 ≤ 2 * (bad g m 0).card := by
        have hbad : ∀ x, IsBad g m 0 x (m - x) → x ≤ m →
            (g 0).1 < x ∨ (g 0).2.1 < m - x := by
          rintro x (h | h | h | ⟨k, hk, -⟩) hx
          · exact Or.inl h
          · exact Or.inr h
          · omega
          · exact absurd hk (Fin.not_lt_zero k)
        rcases le_or_gt m (g 0).2.1 with hb | hb
        · have h1 : top g m 0 ≤ m - (g 0).1 := by
            rw [← Finset.card_range (m - (g 0).1)]
            refine Finset.card_le_card_of_injOn (fun x => x - ((g 0).1 + 1)) (fun x hx => ?_)
              fun x hx y hy hxy => ?_
            · obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hx
              have h4 := Finset.mem_range.1 h2
              have := hbad x h3 (by omega)
              simp only [Finset.coe_range, Set.mem_Iio]
              omega
            · obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hx
              have h4 := Finset.mem_range.1 h2
              have := hbad x h3 (by omega)
              obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hy
              have h4 := Finset.mem_range.1 h2
              have := hbad y h3 (by omega)
              simp only at hxy
              omega
          have h2 : neg g m 0 ≤ (g 0).1 + 1 := by
            rw [← Finset.card_range ((g 0).1 + 1)]
            refine Finset.card_le_card fun x hx => ?_
            have := (Finset.mem_filter.1 hx).2
            rw [Finset.mem_range]
            omega
          have h3 := neg_le (g := g) (m := m) 0
          have h4 := two_triangles (E := bad g m 0) h2 (q := m - (g 0).1)
            (fun x y h => hneg x y (by omega))
            fun x y h => mem_bad.2 ⟨by omega, Or.inl (by omega)⟩
          have := Nat.mul_le_mul h1 h1
          omega
        · have h1 : top g m 0 ≤ m - (g 0).2.1 := by
            rw [← Finset.card_range (m - (g 0).2.1)]
            refine Finset.card_le_card fun x hx => ?_
            obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hx
            have h4 := Finset.mem_range.1 h2
            have := hbad x h3 (by omega)
            rw [Finset.mem_range]
            omega
          have h2 : neg g m 0 ≤ (g 0).2.1 + 1 := by
            rw [← Finset.card_range ((g 0).2.1 + 1)]
            refine Finset.card_le_card_of_injOn (fun x => m - (g 0).2.2 - 1 - x) (fun x hx => ?_)
              fun x hx y hy hxy => ?_
            · have := (Finset.mem_filter.1 hx).2
              simp only [Finset.coe_range, Set.mem_Iio]
              omega
            · have := (Finset.mem_filter.1 hx).2
              have := (Finset.mem_filter.1 hy).2
              simp only at hxy
              omega
          have h3 := neg_le (g := g) (m := m) 0
          have h4 := two_triangles' (E := bad g m 0) h2 (q := m - (g 0).2.1)
            (fun x y h => hneg x y (by omega))
            fun x y h => mem_bad.2 ⟨by omega, Or.inr (Or.inl (by omega))⟩
          have := Nat.mul_le_mul h1 h1
          omega
      have h5 := sq_add_le (top g m 0) (neg g m 0)
      have h6 : ((0 : Fin 5) : ℕ) = 0 := rfl
      rw [h6]
      omega
  · have h1 : 3 ≤ (corners j).card := by
      rw [card_corners]
      have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      omega
    have := triangle_bound h1 (top_eq j) (neg_le j) corner_mem_bad
      (fun x y h => hneg x y h)
    rwa [card_corners] at this

/-! ### The two counts -/

variable {Γ : Finset Tri} {i : ℕ}

/-- `Γ` consists of the divisors of the monomials `g j` of degree `i + m`, which are ordered by
decreasing last exponent. -/
structure Gen (Γ : Finset Tri) (g : Fin 5 → Tri) (i m : ℕ) : Prop where
  mem : ∀ v : Tri, v ∈ Γ ↔ ∃ j, v.1 ≤ (g j).1 ∧ v.2.1 ≤ (g j).2.1 ∧ v.2.2 ≤ (g j).2.2
  deg_eq : ∀ j, deg (g j) = i + m
  anti : ∀ k j, k < j → (g j).2.2 ≤ (g k).2.2

namespace Gen

variable (h : Gen Γ g i m)
include h

theorem lower : Lower Γ := ⟨fun v hv u h1 h2 h3 => by
  obtain ⟨j, g1, g2, g3⟩ := (h.mem v).1 hv
  exact (h.mem u).2 ⟨j, h1.trans g1, h2.trans g2, h3.trans g3⟩⟩

theorem pure : ∀ v ∈ Γ, ∃ u ∈ Γ, deg u = i + m ∧ v.1 ≤ u.1 ∧ v.2.1 ≤ u.2.1 ∧ v.2.2 ≤ u.2.2 := by
  intro v hv
  obtain ⟨j, hj⟩ := (h.mem v).1 hv
  exact ⟨g j, (h.mem _).2 ⟨j, le_rfl, le_rfl, le_rfl⟩, h.deg_eq j, hj⟩

/-- Every monomial of degree `i` occurs in some triangle outside `bad`. -/
theorem card_add_bad : (lev Γ i).card + ∑ j, (bad g m j).card ≤ 5 * (tri (m + 1)).card := by
  classical
  have h1 : lev Γ i ⊆ Finset.univ.biUnion fun j => (tri (m + 1) \ bad g m j).image fun p =>
      ((g j).1 - p.1, (g j).2.1 - p.2, (g j).2.2 - (m - p.1 - p.2)) := by
    rintro ⟨a, b, c⟩ hv
    obtain ⟨hv, hd⟩ := mem_lev.1 hv
    have hne : (Finset.univ.filter fun j : Fin 5 =>
        a ≤ (g j).1 ∧ b ≤ (g j).2.1 ∧ c ≤ (g j).2.2).Nonempty := by
      obtain ⟨j, hj⟩ := (h.mem _).1 hv
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ (fun j => j) hne
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hj
    have hdj := h.deg_eq j
    simp only [deg] at hd hdj
    refine Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_image.2
      ⟨((g j).1 - a, (g j).2.1 - b), Finset.mem_sdiff.2 ⟨mem_tri.2 (by omega), fun hb => ?_⟩, ?_⟩⟩
    · rcases (mem_bad.1 hb).2 with h4 | h4 | h4 | ⟨k, h4, h5, h6⟩
      · omega
      · omega
      · omega
      · have h7 := h.anti k j h4
        have := hmin k (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, by omega, by omega⟩)
        exact absurd h4 (not_lt.2 this)
    · simp only [Prod.mk.injEq]
      omega
  have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
  have h3 : ∀ j ∈ (Finset.univ : Finset (Fin 5)), ((tri (m + 1) \ bad g m j).image fun p =>
      (((g j).1 - p.1, (g j).2.1 - p.2, (g j).2.2 - (m - p.1 - p.2)) : Tri)).card +
        (bad g m j).card ≤ (tri (m + 1)).card := fun j _ => by
    have h4 := Finset.card_sdiff_add_card_eq_card (s := bad g m j) (t := tri (m + 1))
      (Finset.filter_subset _ _)
    have h5 := Finset.card_image_le (s := tri (m + 1) \ bad g m j) (f := fun p =>
      (((g j).1 - p.1, (g j).2.1 - p.2, (g j).2.2 - (m - p.1 - p.2)) : Tri))
    omega
  have h4 := Finset.sum_le_sum h3
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h4
  omega

/-- **Lemma 3.** -/
theorem rise_le (hrise : (lev Γ i).card < (lev Γ (i + 1)).card) :
    5 * (m + 1) + 1 ≤ ∑ j, (top g m j + neg g m j) := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := lev Γ (i + 1)) (fun v => v.2.2 = 0)
  have h2 := Finset.card_filter_add_card_filter_not (s := lev Γ i) (fun v => up3 v ∈ Γ)
  have h3 : ((lev Γ (i + 1)).filter fun v => ¬ v.2.2 = 0).card ≤
      ((lev Γ i).filter fun v => up3 v ∈ Γ).card := by
    refine (Finset.card_le_card (t := ((lev Γ i).filter fun v => up3 v ∈ Γ).image up3) ?_).trans
      Finset.card_image_le
    rintro ⟨p, q, r⟩ hw
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
    obtain ⟨h3, h4⟩ := mem_lev.1 h1
    simp only [deg] at h2 h4
    have h7 : up3 (p, q, r - 1) = (p, q, r) := by
      simp only [up3, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h2)]
    refine Finset.mem_image.2 ⟨(p, q, r - 1), Finset.mem_filter.2
      ⟨mem_lev.2 ⟨h.lower.of_up3 (h7 ▸ h3), ?_⟩, h7 ▸ h3⟩, h7⟩
    simp only [deg]
    omega
  have h4 : ((lev Γ (i + 1)).filter fun v => v.2.2 = 0).card ≤ ∑ j, neg g m j := by
    have h5 : ((lev Γ (i + 1)).filter fun v => v.2.2 = 0) ⊆ Finset.univ.biUnion fun j =>
        ((Finset.range (m + 1)).filter fun x => x ≤ (g j).1 ∧ (g j).2.2 + 1 + x ≤ m ∧
          m - (g j).2.2 - 1 - x ≤ (g j).2.1).image fun x =>
            (((g j).1 - x, (g j).2.1 - (m - (g j).2.2 - 1 - x), 0) : Tri) := by
      rintro ⟨p, q, r⟩ hw
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
      obtain ⟨h3, h4⟩ := mem_lev.1 h1
      obtain ⟨j, h5, h6, h7⟩ := (h.mem _).1 h3
      have h8 := h.deg_eq j
      simp only [deg] at h2 h4 h5 h6 h7 h8
      refine Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_image.2 ⟨(g j).1 - p,
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega, by omega, by omega⟩, ?_⟩⟩
      simp only [Prod.mk.injEq]
      omega
    exact (Finset.card_le_card h5).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun j _ => Finset.card_image_le))
  have h5 : ∑ j : Fin 5, (m + 1 - top g m j) ≤ ((lev Γ i).filter fun v => ¬ up3 v ∈ Γ).card := by
    let G : Fin 5 → Finset ℕ := fun j =>
      (Finset.range (m + 1)).filter fun x => ¬ IsBad g m j x (m - x)
    have hG : ∀ j, (G j).card = m + 1 - top g m j := fun j => by
      have := Finset.card_filter_add_card_filter_not (s := Finset.range (m + 1))
        (fun x => IsBad g m j x (m - x))
      rw [Finset.card_range] at this
      change _ + (G j).card = _ at this
      change top g m j + _ = _ at this
      omega
    rw [← Finset.sum_congr rfl fun j _ => hG j, ← Finset.card_sigma]
    have hmem : ∀ z ∈ Finset.univ.sigma G, z.2 ≤ m ∧ z.2 ≤ (g z.1).1 ∧ m - z.2 ≤ (g z.1).2.1 ∧
        ∀ k < z.1, ¬ ((g z.1).1 - z.2 ≤ (g k).1 ∧ (g z.1).2.1 - (m - z.2) ≤ (g k).2.1) := by
      rintro ⟨j, x⟩ hz
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_sigma.1 hz).2
      simp only [IsBad, not_or, not_lt, not_exists] at h2
      have := Finset.mem_range.1 h1
      exact ⟨Nat.lt_succ_iff.1 this, h2.1, h2.2.1, fun k hk hh => h2.2.2.2 k ⟨hk, hh⟩⟩
    refine Finset.card_le_card_of_injOn
      (fun z => ((g z.1).1 - z.2, (g z.1).2.1 - (m - z.2), (g z.1).2.2)) (fun z hz => ?_)
      fun z hz z' hz' hzz => ?_
    · obtain ⟨h6, h7, h8, h9⟩ := hmem z hz
      have hd := h.deg_eq z.1
      simp only [deg] at hd
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_lev.2 ⟨(h.mem _).2 ⟨z.1, ?_⟩, ?_⟩, ?_⟩)
      · simp only
        omega
      · simp only [deg]
        omega
      · intro h10
        obtain ⟨k, h11, h12, h13⟩ := (h.mem _).1 h10
        simp only [up3] at h11 h12 h13
        rcases lt_or_ge k z.1 with hk | hk
        · exact h9 k hk ⟨h11, h12⟩
        · rcases eq_or_lt_of_le hk with hk | hk
          · rw [hk] at h13
            omega
          · have := h.anti _ _ hk
            omega
    · obtain ⟨h6, h7, h8, h9⟩ := hmem z hz
      obtain ⟨h6', h7', h8', h9'⟩ := hmem z' hz'
      obtain ⟨j, x⟩ := z
      obtain ⟨j', x'⟩ := z'
      obtain ⟨k1, k2⟩ := Prod.mk.inj hzz
      obtain ⟨k2, k3⟩ := Prod.mk.inj k2
      simp only at h6 h7 h8 h9 h6' h7' h8' h9' k1 k2 k3
      rcases lt_trichotomy j j' with hj | rfl | hj
      · exact (h9' j hj (by omega)).elim
      · obtain rfl : x = x' := by omega
        rfl
      · exact (h9 j' hj (by omega)).elim
  have h6 : 5 * (m + 1) = ∑ _j : Fin 5, (m + 1) := by simp
  have h7 : ∑ _j : Fin 5, (m + 1) ≤ ∑ j : Fin 5, ((m + 1 - top g m j) + top g m j) :=
    Finset.sum_le_sum fun j _ => by omega
  rw [← h6, Finset.sum_add_distrib] at h7
  rw [Finset.sum_add_distrib]
  omega

/-- **Theorem 1 for five generators.** There is no fall before the rise from `i` to `i + 1`. -/
theorem no_fall (hm : 1 ≤ m) (hrise : (lev Γ i).card < (lev Γ (i + 1)).card) {a : ℕ} (hai : a < i) :
    (lev Γ a).card ≤ (lev Γ (a + 1)).card := by
  by_contra hfall
  obtain ⟨d, h1, h2, h3⟩ := fall_rise_bound h.lower rfl hm h.pure hai (not_le.1 hfall) hrise
  have h4 := h.card_add_bad
  have h5 := h.rise_le hrise
  have h6 := fun j => bad_bound (g := g) (m := m) (by rw [h.deg_eq]; omega) j
  have h7 := two_mul_card_tri (m + 1)
  have h8 := two_mul_phi (d := d) (n := i) (by omega)
  have h9 := two_mul_phi (d := m + 1) (n := m) (by omega)
  -- the linear form of the Cauchy–Schwarz inequality
  have h10 : ∀ j : Fin 5, 10 * (m + 1) * (top g m j + neg g m j) ≤
      50 * (bad g m j).card + (m + 1) * (m + 1) * (j + 3) := by
    intro j
    have h11 := h6 j
    have h12 : 0 < (j : ℕ) + 3 := by omega
    refine Nat.le_of_mul_le_mul_left ?_ h12
    zify at h11 ⊢
    nlinarith [sq_nonneg (5 * ((top g m j : ℤ) + neg g m j) - (m + 1) * (j + 3))]
  have h13 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 5))) => h10 j
  have h14 : ∑ j : Fin 5, ((j : ℕ) + 3) = 25 := by decide
  have hR : ∑ j : Fin 5, (50 * (bad g m j).card + (m + 1) * (m + 1) * ((j : ℕ) + 3)) =
      50 * ∑ j, (bad g m j).card + (m + 1) * (m + 1) * 25 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h14]
  rw [← Finset.mul_sum, hR] at h13
  set B := ∑ j, (bad g m j).card
  set W := ∑ j, (top g m j + neg g m j)
  have h15 : 10 * (m + 1) * (5 * (m + 1) + 1) ≤ 10 * (m + 1) * W := Nat.mul_le_mul_left _ h5
  have h16 : phi (m + 2) i ≤ phi d i := phi_mono h1 i
  have h17 := two_mul_phi (d := m + 2) (n := i) (by omega)
  obtain ⟨t, rfl⟩ : ∃ t, i = 2 * m + 2 + t := ⟨i - (2 * m + 2), by omega⟩
  have h18 : (m + 2) * (2 * (2 * m + 2) + 3) ≤ (m + 2) * (2 * (2 * m + 2 + t) + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith

end Gen

end PureOTypeFive
