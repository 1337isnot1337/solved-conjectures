import Conjectures.UnitriangularCliques.Counting

/-!
# Nondegenerate lines and collinear points of a partial ovoid

A nondegenerate line is the span of two vectors `x, y` with `symp x y ≠ 0`; we treat it as the
finite set of its vectors. There are at most `q²(q² + 1)` such lines, at least `q²` through each
nonzero vector, and polarity maps a line meeting a partial ovoid `I` to a line missing it. Hence
`∑ (k_L - 1)(k_L - 2) ≤ b(b - 1)` for `b = q² + 1 - |I|`, where `k_L = |I ∩ L|`. This bounds the
total number of points of `I` that lie on a trisecant inside a polar plane.
-/

namespace UnitriangularCliques

open Finset

universe u

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]

/-- The line spanned by two vectors, as a finite set of vectors. -/
def line (x y : Fin 4 → F) : Finset (Fin 4 → F) :=
  (univ : Finset (F × F)).image fun c => c.1 • x + c.2 • y

section Line

variable {x y u w v : Fin 4 → F}

theorem mem_line : v ∈ line x y ↔ ∃ a b : F, a • x + b • y = v := by
  simp [line]

theorem left_mem_line : x ∈ line x y := mem_line.2 ⟨1, 0, by simp⟩

theorem right_mem_line : y ∈ line x y := mem_line.2 ⟨0, 1, by simp⟩

omit [Fintype F] [DecidableEq F] in
theorem symp_comb (a b a' b' : F) (x y : Fin 4 → F) :
    symp (a • x + b • y) (a' • x + b' • y) = (a * b' - b * a') * symp x y := by
  simp only [symp_add_left, symp_add_right, symp_smul_left, symp_smul_right, symp_self]
  rw [symp_neg_swap y x]; ring

theorem card_line (h : symp x y ≠ 0) : (line x y).card = Fintype.card F ^ 2 := by
  rw [line, card_image_of_injective, card_univ, Fintype.card_prod, sq]
  intro c d e
  have e1 := congrArg (symp · y) e
  have e2 := congrArg (symp x ·) e
  simp only [symp_add_left, symp_add_right, symp_smul_left, symp_smul_right, symp_self] at e1 e2
  have h1 : c.1 = d.1 := mul_right_cancel₀ h (by linear_combination e1)
  have h2 : c.2 = d.2 := mul_right_cancel₀ h (by linear_combination e2)
  exact Prod.ext h1 h2

theorem line_subset (hu : u ∈ line x y) (hw : w ∈ line x y) : line u w ⊆ line x y := by
  intro v hv
  obtain ⟨a, b, rfl⟩ := mem_line.1 hu
  obtain ⟨a', b', rfl⟩ := mem_line.1 hw
  obtain ⟨c, d, rfl⟩ := mem_line.1 hv
  exact mem_line.2 ⟨c * a + d * a', c * b + d * b', by module⟩

theorem line_eq (h : symp x y ≠ 0) (hu : u ∈ line x y) (hw : w ∈ line x y)
    (huw : symp u w ≠ 0) : line u w = line x y :=
  eq_of_subset_of_card_le (line_subset hu hw) (by rw [card_line h, card_line huw])

/-- A nonzero vector of a nondegenerate line is not orthogonal to the whole line. -/
theorem exists_symp_line (h : symp x y ≠ 0) (hv : v ∈ line x y) (hv0 : v ≠ 0) :
    ∃ u ∈ line x y, symp v u ≠ 0 := by
  obtain ⟨a, b, rfl⟩ := mem_line.1 hv
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by rintro rfl; exact hv0 (by rw [ha]; simp)
    refine ⟨x, left_mem_line, ?_⟩
    have := symp_comb a b 1 0 x y
    simp only [one_smul, zero_smul, add_zero, mul_zero, mul_one, zero_sub] at this
    rw [this]; exact mul_ne_zero (neg_ne_zero.2 hb) h
  · refine ⟨y, right_mem_line, ?_⟩
    have := symp_comb a b 0 1 x y
    simp only [one_smul, zero_smul, zero_add, mul_zero, mul_one, sub_zero] at this
    rw [this]; exact mul_ne_zero ha h

/-- The vectors of a line orthogonal to a nonzero vector of it are its multiples. -/
theorem card_line_perp_le (h : symp x y ≠ 0) (hu : u ∈ line x y) (hu0 : u ≠ 0) :
    ((line x y).filter fun w => symp u w = 0).card ≤ Fintype.card F := by
  obtain ⟨a, b, rfl⟩ := mem_line.1 hu
  have hsub : ((line x y).filter fun w => symp (a • x + b • y) w = 0) ⊆
      (univ : Finset F).image fun c => c • (a • x + b • y) := by
    intro w hw
    obtain ⟨hw, hw'⟩ := mem_filter.1 hw
    obtain ⟨a', b', rfl⟩ := mem_line.1 hw
    rw [symp_comb] at hw'
    have hd : a * b' - b * a' = 0 := (mul_eq_zero.1 hw').resolve_right h
    refine mem_image.2 ?_
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by rintro rfl; exact hu0 (by rw [ha]; simp)
      refine ⟨b' / b, mem_univ _, ?_⟩
      have ha' : a' = 0 := by
        rw [ha, zero_mul, zero_sub, neg_eq_zero] at hd
        exact (mul_eq_zero.1 hd).resolve_left hb
      rw [ha, ha', smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hb]; simp
    · refine ⟨a' / a, mem_univ _, ?_⟩
      have hb' : b' = b * a' / a := by field_simp; linear_combination hd
      rw [hb', smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ ha]
      congr 1; congr 1; field_simp
  exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_univ]))

/-- The polar of a set of vectors. -/
def perp (L : Finset (Fin 4 → F)) : Finset (Fin 4 → F) :=
  univ.filter fun z => ∀ u ∈ L, symp z u = 0

theorem perp_line (x y : Fin 4 → F) :
    perp (line x y) = univ.filter fun z => symp z x = 0 ∧ symp z y = 0 := by
  ext z
  simp only [perp, mem_filter, mem_univ, true_and]
  constructor
  · intro h; exact ⟨h x left_mem_line, h y right_mem_line⟩
  · rintro ⟨h1, h2⟩ v hv
    obtain ⟨a, b, rfl⟩ := mem_line.1 hv
    rw [symp_add_right, symp_smul_right, symp_smul_right, h1, h2]; ring

theorem card_perp_line (h : symp x y ≠ 0) : (perp (line x y)).card = Fintype.card F ^ 2 := by
  rw [perp_line, card_perp_two h]

/-- The polar of a nondegenerate line is a nondegenerate line. -/
theorem exists_perp_line (h : symp x y ≠ 0) :
    ∃ u w, symp u w ≠ 0 ∧ perp (line x y) = line u w := by
  have hq : 1 < (perp (line x y)).card := by
    rw [card_perp_line h]
    exact Nat.one_lt_pow two_ne_zero Fintype.one_lt_card
  obtain ⟨u, hu, hu0⟩ := exists_mem_ne hq 0
  obtain ⟨w', hw'⟩ := exists_symp_ne_zero hu0
  rw [perp_line, mem_filter] at hu
  obtain ⟨-, hux, huy⟩ := hu
  let w := w' + (-(symp w' y / symp x y)) • x + (symp w' x / symp x y) • y
  have hyx : symp y x = -symp x y := symp_neg_swap y x
  have hwx : symp w x = 0 := by
    simp only [w, symp_add_left, symp_smul_left, symp_self, hyx]; field_simp; ring
  have hwy : symp w y = 0 := by
    simp only [w, symp_add_left, symp_smul_left, symp_self]; field_simp; ring
  have huw : symp u w = symp u w' := by
    simp only [w, symp_add_right, symp_smul_right, hux, huy]; ring
  refine ⟨u, w, by rw [huw]; exact hw', ?_⟩
  symm
  refine eq_of_subset_of_card_le ?_ (by rw [card_perp_line h, card_line (by rw [huw]; exact hw')])
  intro v hv
  obtain ⟨a, b, rfl⟩ := mem_line.1 hv
  rw [perp_line, mem_filter]
  refine ⟨mem_univ _, ?_, ?_⟩ <;>
    simp only [symp_add_left, symp_smul_left, hux, huy, hwx, hwy] <;> ring

theorem perp_perp (h : symp x y ≠ 0) : perp (perp (line x y)) = line x y := by
  obtain ⟨u, w, huw, e⟩ := exists_perp_line h
  symm
  refine eq_of_subset_of_card_le ?_ (by rw [e, card_perp_line huw, card_line h])
  intro v hv
  refine mem_filter.2 ⟨mem_univ _, fun z hz => ?_⟩
  rw [symp_neg_swap, (mem_filter.1 hz).2 v hv, neg_zero]

end Line

/-! ### The set of nondegenerate lines -/

/-- The nondegenerate lines. -/
def lines (F : Type u) [Field F] [Fintype F] [DecidableEq F] : Finset (Finset (Fin 4 → F)) :=
  (univ.filter fun p : (Fin 4 → F) × (Fin 4 → F) => symp p.1 p.2 ≠ 0).image
    fun p => line p.1 p.2

theorem mem_lines {L : Finset (Fin 4 → F)} :
    L ∈ lines F ↔ ∃ x y, symp x y ≠ 0 ∧ line x y = L := by
  simp [lines]

theorem line_mem_lines {x y : Fin 4 → F} (h : symp x y ≠ 0) : line x y ∈ lines F :=
  mem_lines.2 ⟨x, y, h, rfl⟩

theorem perp_mem_lines {L : Finset (Fin 4 → F)} (hL : L ∈ lines F) : perp L ∈ lines F := by
  obtain ⟨x, y, h, rfl⟩ := mem_lines.1 hL
  obtain ⟨u, w, huw, e⟩ := exists_perp_line h
  rw [e]; exact line_mem_lines huw

omit [Field F] [DecidableEq F] in
theorem card_vec : Fintype.card (Fin 4 → F) = Fintype.card F ^ 4 := by
  rw [Fintype.card_fun, Fintype.card_fin]

omit [Field F] [Fintype F] [DecidableEq F] in
theorem card_filter_product (L : Finset (Fin 4 → F))
    (p : (Fin 4 → F) → (Fin 4 → F) → Prop) [∀ u w, Decidable (p u w)] :
    ((L ×ˢ L).filter fun x => p x.1 x.2).card = ∑ u ∈ L, (L.filter fun w => p u w).card := by
  simp only [card_filter, sum_product]

/-- The vectors not orthogonal to a nonzero vector. -/
theorem card_nonperp {u : Fin 4 → F} (hu : u ≠ 0) :
    (univ.filter fun w => symp u w ≠ 0).card = Fintype.card F ^ 4 - Fintype.card F ^ 3 := by
  have h2 := card_filter_add_card_filter_not (s := univ) (fun w => symp w u = 0)
  rw [card_perp hu, card_univ, card_vec] at h2
  have e3 : (univ.filter fun w => ¬ symp w u = 0) = univ.filter fun w => symp u w ≠ 0 := by
    ext w; simp only [mem_filter, mem_univ, true_and]
    rw [symp_neg_swap, neg_eq_zero]
  rw [e3] at h2
  omega

/-- **At most `q²(q² + 1)` lines.** -/
theorem card_lines_le : (lines F).card ≤ Fintype.card F ^ 2 * (Fintype.card F ^ 2 + 1) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  let P := univ.filter fun p : (Fin 4 → F) × (Fin 4 → F) => symp p.1 p.2 ≠ 0
  -- each line carries at least `(q² - 1)(q² - Fintype.card F)` pairs
  have hlow : ∀ L ∈ lines F,
      (Fintype.card F ^ 2 - 1) * (Fintype.card F ^ 2 - Fintype.card F) ≤ (P.filter fun p => line p.1 p.2 = L).card := by
    intro L hL
    obtain ⟨x, y, h, rfl⟩ := mem_lines.1 hL
    have e : (P.filter fun p => line p.1 p.2 = line x y) =
        ((line x y) ×ˢ (line x y)).filter fun p => symp p.1 p.2 ≠ 0 := by
      ext ⟨u, w⟩
      simp only [P, mem_filter, mem_univ, true_and, mem_product]
      constructor
      · rintro ⟨huw, e⟩
        rw [← e]; exact ⟨⟨left_mem_line, right_mem_line⟩, huw⟩
      · rintro ⟨⟨hu, hw⟩, huw⟩
        exact ⟨huw, line_eq h hu hw huw⟩
    rw [e, card_filter_product (F := F) _ (fun u w => symp u w ≠ 0)]
    have h1 : ∀ u ∈ (line x y).erase 0,
        Fintype.card F ^ 2 - Fintype.card F ≤ ((line x y).filter fun w => symp u w ≠ 0).card := by
      intro u hu
      obtain ⟨hu0, hu⟩ := mem_erase.1 hu
      have h2 := card_filter_add_card_filter_not (s := line x y) (fun w => symp u w = 0)
      rw [card_line h] at h2
      have h3 := card_line_perp_le h hu hu0
      simp only [ne_eq] at h2 ⊢
      omega
    have h5 := sum_le_sum h1
    rw [sum_const, smul_eq_mul, card_erase_of_mem (show (0 : Fin 4 → F) ∈ line x y from
      mem_line.2 ⟨0, 0, by simp⟩), card_line h] at h5
    exact h5.trans (sum_le_sum_of_subset (erase_subset _ _))
  -- all pairs
  have hall : P.card ≤ (Fintype.card F ^ 4 - 1) * (Fintype.card F ^ 4 - Fintype.card F ^ 3) := by
    have e : P.card = ∑ u : Fin 4 → F, (univ.filter fun w => symp u w ≠ 0).card := by
      rw [← card_filter_product (F := F) univ (fun u w => symp u w ≠ 0)]
      rfl
    rw [e, ← add_sum_erase _ _ (mem_univ 0)]
    have h0 : (univ.filter fun w : Fin 4 → F => symp 0 w ≠ 0).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; intro w _; simp [symp]
    have h1 : ∀ u ∈ (univ : Finset (Fin 4 → F)).erase 0,
        (univ.filter fun w => symp u w ≠ 0).card = Fintype.card F ^ 4 - Fintype.card F ^ 3 :=
      fun u hu => card_nonperp (ne_of_mem_erase hu)
    rw [h0, zero_add, sum_congr rfl h1, sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _),
      card_univ, (card_vec (F := F))]
  have hfib := card_eq_sum_card_fiberwise (f := fun p : (Fin 4 → F) × (Fin 4 → F) => line p.1 p.2)
    (s := P) (t := lines F) fun p hp => line_mem_lines (mem_filter.1 hp).2
  have h1 := sum_le_sum hlow
  rw [sum_const, smul_eq_mul, ← hfib] at h1
  have h2 := h1.trans hall
  have hq2 : Fintype.card F < Fintype.card F ^ 2 := lt_self_pow₀ hq (by norm_num)
  have hA : 0 < (Fintype.card F ^ 2 - 1) * (Fintype.card F ^ 2 - Fintype.card F) := Nat.mul_pos (by omega) (by omega)
  have e : (Fintype.card F ^ 4 - 1) * (Fintype.card F ^ 4 - Fintype.card F ^ 3) = Fintype.card F ^ 2 * (Fintype.card F ^ 2 + 1) * ((Fintype.card F ^ 2 - 1) * (Fintype.card F ^ 2 - Fintype.card F)) := by
    have h3 : 1 ≤ Fintype.card F ^ 4 := Nat.one_le_pow _ _ (by omega)
    have h4 : Fintype.card F ^ 3 ≤ Fintype.card F ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    zify [hq2.le, h3, h4, (show 1 ≤ Fintype.card F ^ 2 by omega)]
    ring
  rw [e] at h2
  exact Nat.le_of_mul_le_mul_right h2 hA

end UnitriangularCliques
