import Conjectures.MetschPlaneBlockers.Lemmas

/-!
# Points, lines and planes of a finite projective space: counting

Points are the elements of `Projectivization K V`.  For a subspace `U`,
`ptSet U` is the set of points in `U`, and `supersets P U k` is the set of
subspaces `W` of dimension `k + 1` with `P ≤ W ≤ U`.
-/

namespace MetschPlaneBlockers

open Module

section Arith

/-- Cancelling `q^a - q^b` in a counting identity. -/
theorem cancel_arith {q c r a b n : ℕ} (hq : 2 ≤ q) (hab : b < a) (hbn : b ≤ n)
    (h : c * (q ^ a - q ^ b) = q ^ n - q ^ b)
    (hr : (r : ℤ) * ((q : ℤ) ^ a - (q : ℤ) ^ b) = (q : ℤ) ^ n - (q : ℤ) ^ b) : c = r := by
  have h1 : q ^ b < q ^ a := Nat.pow_lt_pow_right (by omega) hab
  have h2 : q ^ b ≤ q ^ n := Nat.pow_le_pow_right (by omega) hbn
  have h' : (c : ℤ) * ((q : ℤ) ^ a - (q : ℤ) ^ b) = (q : ℤ) ^ n - (q : ℤ) ^ b := by
    have := congrArg (fun t : ℕ => (t : ℤ)) h
    simp only [Nat.cast_mul, Nat.cast_sub h1.le, Nat.cast_sub h2, Nat.cast_pow] at this
    exact this
  have hpos : (0 : ℤ) < (q : ℤ) ^ a - (q : ℤ) ^ b := by
    have : ((q ^ b : ℕ) : ℤ) < ((q ^ a : ℕ) : ℤ) := by exact_mod_cast h1
    simp only [Nat.cast_pow] at this; linarith
  have : (c : ℤ) = r := by
    have := h'.trans hr.symm
    exact mul_right_cancel₀ hpos.ne' this
  exact_mod_cast this

end Arith

section Points

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]

noncomputable scoped instance instFintypeProjectivization : Fintype (Projectivization K V) :=
  Fintype.ofFinite _

open Classical in
/-- The points of `ℙ(V)` lying in a subspace `U`. -/
noncomputable def ptSet (U : Submodule K V) : Finset (Projectivization K V) :=
  Finset.univ.filter fun x => x.submodule ≤ U

omit [Fintype K] in
theorem mem_ptSet {U : Submodule K V} {x : Projectivization K V} :
    x ∈ ptSet U ↔ x.submodule ≤ U := by
  classical
  simp [ptSet]

omit [Fintype K] [Fintype V] in
theorem submodule_eq_span_of_mem {x : Projectivization K V} {v : V} (hv : v ≠ 0)
    (hx : v ∈ x.submodule) : x.submodule = K ∙ v := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  rw [finrank_span_singleton hv, x.finrank_submodule]

omit [Fintype K] [Fintype V] in
theorem eq_of_mem_submodule {x y : Projectivization K V} {v : V} (hv : v ≠ 0)
    (hx : v ∈ x.submodule) (hy : v ∈ y.submodule) : x = y :=
  Projectivization.submodule_injective
    ((submodule_eq_span_of_mem hv hx).trans (submodule_eq_span_of_mem hv hy).symm)

omit [Fintype K] [Fintype V] in
theorem mem_submodule_mk (v : V) (hv : v ≠ 0) : v ∈ (Projectivization.mk K v hv).submodule := by
  rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self v

omit [Fintype K] [Fintype V] in
theorem rep_mem_submodule (x : Projectivization K V) : x.rep ∈ x.submodule := by
  rw [x.submodule_eq]; exact Submodule.mem_span_singleton_self _

variable [FiniteDimensional K V]

theorem card_nonzero (U : Submodule K V) [DecidablePred fun v : V => v ∈ U ∧ v ≠ 0] :
    (Finset.univ.filter fun v : V => v ∈ U ∧ v ≠ 0).card =
      Fintype.card K ^ finrank K U - 1 := by
  classical
  have : (Finset.univ.filter fun v : V => v ∈ U ∧ v ≠ 0) =
      Finset.univ.filter (· ∈ U) \ {0} := by
    ext v; simp
  rw [this, Finset.card_sdiff_of_subset (by simp [U.zero_mem]), card_filter_mem,
    Finset.card_singleton]

/-- `|points of U| · (q - 1) = q^(dim U) - 1`. -/
theorem card_ptSet_mul (U : Submodule K V) :
    (ptSet U).card * (Fintype.card K - 1) = Fintype.card K ^ finrank K U - 1 := by
  classical
  rw [← card_nonzero U]
  have hcover : (ptSet U).biUnion (fun x => Finset.univ.filter fun v : V =>
      v ∈ x.submodule ∧ v ≠ 0) = Finset.univ.filter fun v : V => v ∈ U ∧ v ≠ 0 := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_ptSet]
    constructor
    · rintro ⟨x, hxU, hv, hv0⟩; exact ⟨hxU hv, hv0⟩
    · rintro ⟨hv, hv0⟩
      refine ⟨Projectivization.mk K v hv0, ?_, mem_submodule_mk v hv0, hv0⟩
      rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]; exact hv
  rw [← hcover, Finset.card_biUnion]
  · rw [Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [card_nonzero, x.finrank_submodule, pow_one]
  · intro x _ y _ hxy
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
    exact hxy (eq_of_mem_submodule hv.2 hv.1 hv'.1)

theorem card_ptSet_line {U : Submodule K V} (hU : finrank K U = 2) :
    (ptSet U).card = Fintype.card K + 1 := by
  have h := card_ptSet_mul U
  rw [hU] at h
  exact cancel_arith (a := 1) (b := 0) (n := 2) Fintype.one_lt_card (by norm_num) (by norm_num)
    (by simpa using h) (by push_cast; ring)

theorem card_univ_points (hV : finrank K V = 6) :
    (Finset.univ : Finset (Projectivization K V)).card =
      Fintype.card K ^ 5 + Fintype.card K ^ 4 + Fintype.card K ^ 3 + Fintype.card K ^ 2 +
        Fintype.card K + 1 := by
  have h := card_ptSet_mul (⊤ : Submodule K V)
  rw [finrank_top, hV] at h
  have he : ptSet (⊤ : Submodule K V) = Finset.univ := by
    ext x; simp [mem_ptSet]
  rw [he] at h
  exact cancel_arith (a := 1) (b := 0) (n := 6) Fintype.one_lt_card (by norm_num) (by norm_num)
    (by simpa using h) (by push_cast; ring)

open Classical in
/-- The subspaces `W` of dimension `k + 1` with `P ≤ W ≤ U`. -/
noncomputable def supersets (P U : Submodule K V) (k : ℕ) : Finset (Submodule K V) :=
  Finset.univ.filter fun W => finrank K W = k + 1 ∧ P ≤ W ∧ W ≤ U

omit [Fintype K] [FiniteDimensional K V] in
theorem mem_supersets {P U W : Submodule K V} {k : ℕ} :
    W ∈ supersets P U k ↔ finrank K W = k + 1 ∧ P ≤ W ∧ W ≤ U := by
  classical
  simp [supersets]

theorem card_supersets_mul {P U : Submodule K V} {k : ℕ} (hP : finrank K P = k) (hPU : P ≤ U) :
    (supersets P U k).card * (Fintype.card K ^ (k + 1) - Fintype.card K ^ k) =
      Fintype.card K ^ finrank K U - Fintype.card K ^ k := by
  classical
  set X : Finset V := Finset.univ.filter fun v => v ∈ U ∧ v ∉ P with hX
  have himg : X.image (fun x => P ⊔ K ∙ x) = supersets P U k := by
    ext W
    simp only [Finset.mem_image, mem_supersets, hX, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨x, ⟨hxU, hxP⟩, rfl⟩
      exact ⟨by rw [finrank_sup_span_singleton hxP, hP], le_sup_left,
        sup_le hPU ((Submodule.span_singleton_le_iff_mem _ _).mpr hxU)⟩
    · rintro ⟨hW, hPW, hWU⟩
      have hlt : P < W := lt_of_le_of_ne hPW (by rintro rfl; omega)
      obtain ⟨x, hxW, hxP⟩ := IsConcreteLE.exists_of_lt hlt
      refine ⟨x, ⟨hWU hxW, hxP⟩, ?_⟩
      apply Submodule.eq_of_le_of_finrank_eq
        (sup_le hPW ((Submodule.span_singleton_le_iff_mem _ _).mpr hxW))
      rw [finrank_sup_span_singleton hxP, hP, hW]
  have hcard : X.card = Fintype.card K ^ finrank K U - Fintype.card K ^ k := by
    have : X = Finset.univ.filter (· ∈ U) \ Finset.univ.filter (· ∈ P) := by
      ext v; simp [hX]
    rw [this, Finset.card_sdiff_of_subset, card_filter_mem, card_filter_mem, hP]
    intro v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun h => hPU h
  rw [← himg, ← hcard]
  apply card_lines_through_mul P hP X
  · intro x hx; exact (Finset.mem_filter.mp hx).2.2
  · intro x hx y hy hyP
    obtain ⟨-, hxU, -⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hyP⟩
    exact sup_le hPU ((Submodule.span_singleton_le_iff_mem _ _).mpr hxU) hy

/-- The lines through a point of `ℙ(V)`, `dim V = 6`: there are `θ₄` of them. -/
theorem card_lines_through_point (hV : finrank K V = 6) (x : Projectivization K V) :
    (supersets x.submodule ⊤ 1).card =
      Fintype.card K ^ 4 + Fintype.card K ^ 3 + Fintype.card K ^ 2 + Fintype.card K + 1 := by
  have h := card_supersets_mul x.finrank_submodule (le_top (a := x.submodule))
  rw [finrank_top, hV] at h
  exact cancel_arith (a := 2) (b := 1) (n := 6) Fintype.one_lt_card (by norm_num) (by norm_num)
    h (by push_cast; ring)

/-- The lines through a point inside a plane: there are `q + 1` of them. -/
theorem card_lines_through_point_plane {A : Submodule K V} (hA : finrank K A = 3)
    {x : Projectivization K V} (hx : x.submodule ≤ A) :
    (supersets x.submodule A 1).card = Fintype.card K + 1 := by
  have h := card_supersets_mul x.finrank_submodule hx
  rw [hA] at h
  exact cancel_arith (a := 2) (b := 1) (n := 3) Fintype.one_lt_card (by norm_num) (by norm_num)
    h (by push_cast; ring)

/-- The planes through a line of `ℙ(V)`, `dim V = 6`: there are `θ₃` of them. -/
theorem card_planes_through_line (hV : finrank K V = 6) {l : Submodule K V}
    (hl : finrank K l = 2) :
    (supersets l ⊤ 2).card =
      Fintype.card K ^ 3 + Fintype.card K ^ 2 + Fintype.card K + 1 := by
  have h := card_supersets_mul hl (le_top (a := l))
  rw [finrank_top, hV] at h
  exact cancel_arith (a := 3) (b := 2) (n := 6) Fintype.one_lt_card (by norm_num) (by norm_num)
    h (by push_cast; ring)

end Points

end MetschPlaneBlockers
