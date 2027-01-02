import Conjectures.ErdosPurdyTriangleShapes.Levels
import Conjectures.ErdosPurdyTriangleShapes.Sizes
import Conjectures.ErdosPurdyTriangleShapes.UnevenCount

/-!
# Large isosceles configurations consist of levels

If an isosceles configuration on two equal circles and a third one has at least as many triangles
as the equilateral construction with the same circle sizes, its angle sets on the two equal circles
are made of cosets of a finite group, and the third circle carries one path.
-/

namespace ErdosPurdyTriangleShapes

open Finset
open scoped Classical Real

set_option linter.unusedSectionVars false

/-! ### One circle -/

section Group

variable {G : Type*} [AddCommGroup G] {q a D : G}

/-- Arithmetic form of a set made of levels, with `p`, `s` the numbers of missing translates. -/
lemma circle_levels (hq4 : 4 • q = 0) (hq2 : 2 • q ≠ 0) (ha : 4 ≤ addOrderOf a)
    (haq : ∀ j : ℕ, a ≠ j • q) [Finite (lev q a)] (hD : ∀ k : ℤ, k • D ∈ lev q a → k = 0)
    {F : Finset G} (h : defect q F + defect a F ≤ 3) :
    ((defect q F = 0 ∧ defect a F = 0 ∧ Nat.card (lev q a) ∣ #F) ∨
      (0 < defect q F ∧ 0 < defect a F ∧ (defect q F = 1 → defect a F = 1 →
        (Nat.card (lev q a) : ℤ) ∣ #F - 1 ∨ (Nat.card (lev q a) : ℤ) ∣ #F + 1))) ∧
      (ctr D F + 2 * Nat.card (lev q a) ≤ #F ∨ ctr D F = 0) := by
  rcases full_or_partial hq4 hq2 ha h with hf | ⟨h1, h2, x, hx, hnx, huni⟩
  · refine ⟨Or.inl ⟨?_, ?_, card_dvd_of_full hq4 hq2 ha hf⟩,
      column_bound hD fun x hx y _ h => absurd (hf x hx) h⟩
    · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun x hx h => h (hf x hx _ (q_mem q a)))
    · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun x hx h => h (hf x hx _ (a_mem q a)))
  · refine ⟨Or.inr ⟨h1, h2, fun e1 e2 => ?_⟩, column_bound hD fun u hu v hv hnu hnv => ?_⟩
    · set X := piece (lev q a) F x with hXdef
      have c1 := defect_piece_le (q_mem q a) F x
      have c2 := defect_piece_le (a_mem q a) F x
      have c3 := partial_cost hq4 hq2 ha hx hnx
      rw [← hXdef] at c1 c2 c3
      have d1 : defect q X = 1 := by omega
      have d2 : defect a X = 1 := by omega
      have c4 := partial_card hq4 hq2 ha (by omega) haq (X := X) (x := x)
        (fun y hy => (mem_piece.1 hy).2) d1 d2
      have hfull : Nat.card (lev q a) ∣ #(F \ X) := by
        refine card_dvd_of_stable _ fun t ht y hy => ?_
        obtain ⟨hy1, hy2⟩ := mem_sdiff.1 hy
        have hyf : FullAt (lev q a) F y := by
          by_contra hny
          exact hy2 (mem_piece.2 ⟨hy1, huni y hy1 hny⟩)
        rw [add_comm]
        refine mem_sdiff.2 ⟨hyf t ht, fun h => hy2 (mem_piece.2 ⟨hy1, ?_⟩)⟩
        rw [show y - x = (y + t - x) - t by abel]
        exact sub_mem (mem_piece.1 h).2 ht
      have hsum : #(F \ X) + #X = #F := card_sdiff_add_card_eq_card (filter_subset _ _)
      obtain ⟨c, hc⟩ := hfull
      rcases c4 with c4 | c4
      · left
        refine ⟨c, ?_⟩
        rw [← hsum, c4, hc]; push_cast; ring
      · right
        refine ⟨c + 1, ?_⟩
        rw [← hsum, hc, mul_add, mul_one, ← c4]; push_cast; ring
    · rw [show v - u = (v - x) - (u - x) by abel]
      exact sub_mem (huni v hv hnv) (huni u hu hnu)

lemma circle_cost (hq4 : 4 • q = 0) (hq2 : 2 • q ≠ 0) (ha : 4 ≤ addOrderOf a) (F : Finset G) :
    4 ∣ #F ∨ 2 ≤ defect q F + defect a F := by
  by_cases h : defect q F + defect a F ≤ 3
  · rcases full_or_partial hq4 hq2 ha h with hf | ⟨h1, h2, -⟩
    · left
      have hd : defect q F = 0 :=
        card_eq_zero.2 (filter_eq_empty_iff.2 fun x hx h => h (hf x hx _ (q_mem q a)))
      have := dvd_of_defect (by rw [addOrderOf_four hq4 hq2]; norm_num) hd
      rwa [addOrderOf_four hq4 hq2] at this
    · right; omega
  · right; omega

/-- A set much larger than its number of missing quarter turns contains a full square. -/
lemma exists_square {F : Finset G} (h : 4 * defect q F < #F) :
    ∃ x, ∀ j : ℕ, j < 4 → x + j • q ∈ F := by
  by_contra hno
  push Not at hno
  have h1 : ∀ x ∈ F, ∃ j : ℕ, j < 4 ∧ x + j • q ∈ F ∧ x + j • q + q ∉ F := by
    intro x hx
    by_contra hc
    push Not at hc
    obtain ⟨j, hj, hj'⟩ := hno x
    refine hj' ?_
    clear hj'
    induction j with
    | zero => simpa
    | succ j ih =>
      have := hc j (by omega) (ih (by omega))
      rwa [succ_nsmul, ← add_assoc]
  choose! j hj hj' using h1
  have h2 : F ⊆ ((({x ∈ F | x + q ∉ F} ×ˢ range 4)).image fun t => t.1 - t.2 • q) := by
    intro x hx
    refine mem_image.2 ⟨(x + j x • q, j x), ?_, add_sub_cancel_right _ _⟩
    exact mem_product.2 ⟨mem_filter.2 (hj' x hx), mem_range.2 (hj x hx)⟩
  have h3 := (card_le_card h2).trans card_image_le
  rw [card_product, card_range] at h3
  change #F ≤ defect q F * 4 at h3
  omega

/-- A rotation of infinite order misses four translates of a set with a full square. -/
lemma four_le_defect (hq4 : 4 • q = 0) (hq2 : 2 • q ≠ 0) (ha : ∀ k : ℕ, 0 < k → k • a ≠ 0)
    {F : Finset G} (h : 4 * defect q F < #F) : 4 ≤ defect a F := by
  obtain ⟨x, hx⟩ := exists_square h
  have hinj : Set.InjOn (fun j : ℕ => x + j • q) (range 4) := by
    intro i hi j hj hij
    exact nsmul_injOn_Iio_addOrderOf (by rw [addOrderOf_four hq4 hq2]; exact mem_range.1 hi)
      (by rw [addOrderOf_four hq4 hq2]; exact mem_range.1 hj) (add_left_cancel hij)
  have h1 := card_le_defect (D := a) ha (F := F) (Y := (range 4).image fun j : ℕ => x + j • q)
    (image_subset_iff.2 fun j hj => hx j (mem_range.1 hj)) (by
      intro y hy z hz k hk
      obtain ⟨i, -, rfl⟩ := mem_image.1 hy
      obtain ⟨j, -, rfl⟩ := mem_image.1 hz
      have h2 : k • a = j • q - i • q := by
        have h3 : x + j • q = x + i • q + k • a := hk
        have : j • q - i • q = (x + j • q) - x - i • q := by abel
        rw [this, h3]; abel
      have h3 : (4 * k) • a = 0 := by
        rw [mul_comm, mul_zsmul, show (4 : ℤ) • a = a + a + a + a by
          rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, natCast_zsmul]; abel]
        rw [smul_add, smul_add, smul_add, h2]
        have e : ∀ i : ℕ, i • q + i • q + i • q + i • q = 0 := fun i => by
          have : i • q + i • q + i • q + i • q = i • (4 • q) := by rw [smul_comm]; abel
          rw [this, hq4, smul_zero]
        have : j • q - i • q + (j • q - i • q) + (j • q - i • q) + (j • q - i • q) =
          (j • q + j • q + j • q + j • q) - (i • q + i • q + i • q + i • q) := by abel
        rw [this, e, e, sub_zero]
      have h4 : (4 * k).natAbs • a = 0 := by
        rcases Int.natAbs_eq (4 * k) with h5 | h5
        · rw [← natCast_zsmul, ← h5]; exact h3
        · rw [← natCast_zsmul, show ((4 * k).natAbs : ℤ) = -(4 * k) by omega, neg_zsmul, h3,
            neg_zero]
      have h5 : k = 0 := by
        by_contra hk0
        exact ha _ (by omega) h4
      rw [hk, h5, zero_zsmul, add_zero])
  rwa [card_image_of_injOn hinj, card_range] at h1

end Group

/-! ### The linear comparison -/

section Linear

variable {x y z p0 q0 p1 q1 h e0 e1 e2 c0 c1 c2 E : ℤ}

/-- The comparison with the equilateral score at the same sizes, divided by `n`. -/
lemma linear_compare (w : ℤ) (hn : 1000 ≤ x + y + z)
    (hx : 333 * (x + y + z) ≤ 1000 * x) (hy : 333 * (x + y + z) ≤ 1000 * y)
    (hz : 333 * (x + y + z) ≤ 1000 * z) (hx' : 1000 * x ≤ 334 * (x + y + z))
    (hy' : 1000 * y ≤ 334 * (x + y + z)) (hz' : 1000 * z ≤ 334 * (x + y + z))
    (hp0 : 0 ≤ p0) (hq0 : 0 ≤ q0) (hp1 : 0 ≤ p1) (hq1 : 0 ≤ q1) (hh : 0 ≤ h)
    (he0 : 0 ≤ e0 ∧ e0 ≤ 1) (he1 : 0 ≤ e1 ∧ e1 ≤ 1) (he2 : 0 ≤ e2 ∧ e2 ≤ 1)
    (hw : 0 ≤ w ∧ w ≤ 3) (hc : 1000 * (c0 + c1 + c2) ≤ 334 * (x + y + z) * w)
    (hE : x + y + z - 24 ≤ 3 * E)
    (hm : q0 * y + p0 * z + q1 * x + p1 * z + h * (x + y) + E ≤
      e0 * (y + z) + e1 * (x + z) + e2 * (x + y) + (c0 + c1 + c2)) :
    q0 + p0 + q1 + p1 + 2 * h ≤ 2 * (e0 + e1 + e2) + w - 1 := by
  set n := x + y + z with hndef
  by_contra hcon
  have a1 := mul_le_mul_of_nonneg_left hy hq0
  have a2 := mul_le_mul_of_nonneg_left hz hp0
  have a3 := mul_le_mul_of_nonneg_left hx hq1
  have a4 := mul_le_mul_of_nonneg_left hz hp1
  have a5 := mul_le_mul_of_nonneg_left (add_le_add hx hy) hh
  have b1 := mul_le_mul_of_nonneg_left (add_le_add hy' hz') he0.1
  have b2 := mul_le_mul_of_nonneg_left (add_le_add hx' hz') he1.1
  have b3 := mul_le_mul_of_nonneg_left (add_le_add hx' hy') he2.1
  have hT : 2 * (e0 + e1 + e2) + w ≤ q0 + p0 + q1 + p1 + 2 * h := by omega
  have c := mul_le_mul_of_nonneg_left hT (show 0 ≤ 333 * n by omega)
  have d1 := mul_le_mul_of_nonneg_left hw.2 (show 0 ≤ n by omega)
  have d2 := mul_le_mul_of_nonneg_left (show e0 + e1 + e2 ≤ 3 by omega) (show 0 ≤ n by omega)
  have key : 333 * n * (2 * (e0 + e1 + e2) + w) + 1000 * E ≤
      668 * n * (e0 + e1 + e2) + 334 * n * w := by nlinarith
  nlinarith

end Linear

lemma internal_ge (m : ℕ) : (m : ℤ) - 8 ≤ 3 * internalEquilaterals m := by
  unfold internalEquilaterals; omega

/-- The regular score of three sizes in integers. -/
lemma regular_cast (x y z : ℕ) : (regularScore (x + y + z) ![x, y, z] : ℤ) =
    x * y * z + (x - eps x) * (y + z) + (y - eps y) * (x + z) + (z - eps z) * (x + y) +
      (internalEquilaterals x + internalEquilaterals y + internalEquilaterals z) := by
  have h3 : ∑ T ∈ (Finset.univ : Finset (Fin 3)).powersetCard 3, ∏ i ∈ T, ![x, y, z] i =
      x * y * z := by
    have : (Finset.univ : Finset (Fin 3)).powersetCard 3 = {Finset.univ} := by decide
    rw [this, sum_singleton, Fin.prod_univ_three]; rfl
  unfold regularScore rigidScore
  rw [h3, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show x + y + z - x = y + z by omega, show x + y + z - y = x + z by omega,
    show x + y + z - z = x + y by omega]
  push_cast
  rw [orthogonalPairs_cast, orthogonalPairs_cast, orthogonalPairs_cast]
  ring

/-- What the count forces. -/
structure LevelData (α Δ : Real.Angle) (F : Fin 3 → Finset Real.Angle) (L : ℕ) : Prop where
  four : 4 ∣ L
  eight : 8 ≤ L
  third : ¬ 4 ∣ #(F 2)
  excess : defect qt (F 0) + defect α (F 0) + defect qt (F 1) + defect α (F 1) ≤
    2 * eps #(F 0) + 2 * eps #(F 1) + 1
  levels : ∀ i : Fin 3, i ≠ 2 → (defect qt (F i) = 0 ∧ defect α (F i) = 0 ∧ L ∣ #(F i)) ∨
    (0 < defect qt (F i) ∧ 0 < defect α (F i) ∧ (defect qt (F i) = 1 → defect α (F i) = 1 →
      (L : ℤ) ∣ #(F i) - 1 ∨ (L : ℤ) ∣ #(F i) + 1))
  column : ∀ i : Fin 3, i ≠ 2 → ctr Δ (F i) + 2 * L ≤ #(F i) ∨ ctr Δ (F i) = 0
  none : ctr Δ (F 2) = 0

/-- The chord angles of an isosceles shape. -/
structure Angs (α β Δ : Real.Angle) : Prop where
  lo : -1 / 3 < α.cos
  hi : α.cos < 1
  ne : α.cos ≠ 0
  beta : β.cos = 2 * α.cos / (1 + α.cos)
  delta : Δ.cos = -(1 + α.cos) / 2

namespace Angs

variable {α β Δ : Real.Angle} (h : Angs α β Δ)
include h

lemma indep (hl : 0 < addOrderOf α) {j k : ℤ} (hjk : j • Δ = k • β) : j = 0 ∧ k = 0 :=
  independent h.lo h.hi h.ne hl h.beta h.delta hjk

lemma ord5 (hl : 0 < addOrderOf α) : 5 ≤ addOrderOf α := order_ge_five h.lo h.hi h.ne hl

lemma beta_free (hl : 0 < addOrderOf α) (k : ℕ) (hk : 0 < k) : k • β ≠ 0 := fun h0 => by
  have := (h.indep hl (j := 0) (k := k) (by rw [zero_zsmul, natCast_zsmul, h0])).2
  omega

lemma ne_qt (hl : 0 < addOrderOf α) (j : ℕ) : α ≠ j • qt := by
  intro hj
  have h1 : 4 • α = 0 := by rw [hj, smul_comm, four_qt, smul_zero]
  have h2 := Nat.le_of_dvd (by norm_num) (addOrderOf_dvd_of_nsmul_eq_zero h1)
  have := h.ord5 hl
  omega

omit h in
lemma lev_finite (hl : 0 < addOrderOf α) : Finite (lev qt α) := by
  have h1 : Set.Finite ((fun t : ℕ × ℕ => t.1 • α + t.2 • qt) ''
      (Set.Iio (addOrderOf α) ×ˢ Set.Iio 4)) :=
    ((Set.finite_Iio _).prod (Set.finite_Iio _)).image _
  refine Set.Finite.to_subtype (h1.subset fun t ht => ?_)
  unfold lev at ht
  obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.1 ht
  obtain ⟨i, hi⟩ := (addOrderOf_pos_iff.1 hl).mem_multiples_iff_mem_zmultiples.2
    (AddSubgroup.zsmul_mem_zmultiples α n)
  obtain ⟨j, hj⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨4, by norm_num, four_qt⟩).mem_multiples_iff_mem_zmultiples.2
    (AddSubgroup.zsmul_mem_zmultiples qt m)
  refine ⟨(i % addOrderOf α, j % 4), ⟨Nat.mod_lt _ hl, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
  have h4 : addOrderOf qt = 4 := addOrderOf_four four_qt two_qt_ne
  have e1 : (i % addOrderOf α) • α = i • α := mod_addOrderOf_nsmul α i
  have e2 : (j % 4) • qt = j • qt := by rw [← h4]; exact mod_addOrderOf_nsmul qt j
  change (i % addOrderOf α) • α + (j % 4) • qt = _
  rw [e1, e2, ← hi, ← hj]; exact add_comm _ _

lemma delta_free (hl : 0 < addOrderOf α) (k : ℤ) (hk : k • Δ ∈ lev qt α) : k = 0 := by
  obtain ⟨i, j, hij⟩ := lev_repr four_qt two_qt_ne (by have := h.ord5 hl; omega) hl hk
  have h1 : ((4 * addOrderOf α : ℕ) * k) • Δ = (0 : ℤ) • β := by
    rw [mul_zsmul, hij, natCast_zsmul, zero_zsmul, smul_add, smul_comm _ i, smul_comm _ j,
      mul_nsmul' α, addOrderOf_nsmul_eq_zero, smul_zero, smul_zero, mul_nsmul, four_qt, smul_zero,
      smul_zero, add_zero]
  have h2 := (h.indep hl h1).1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exfalso; have : 4 * addOrderOf α = 0 := by exact_mod_cast h3
    omega
  · exact h3

lemma lev_card (hl : 0 < addOrderOf α) :
    4 ∣ Nat.card (lev qt α) ∧ 8 ≤ Nat.card (lev qt α) := by
  have := lev_finite hl
  have h4 : addOrderOf qt = 4 := addOrderOf_four four_qt two_qt_ne
  have h1 : AddSubgroup.zmultiples qt ≤ lev qt α :=
    AddSubgroup.zmultiples_le_of_mem (q_mem qt α)
  have h2 : 4 ∣ Nat.card (lev qt α) := by
    rw [← h4, ← Nat.card_zmultiples]; exact AddSubgroup.card_dvd_of_le h1
  refine ⟨h2, ?_⟩
  have h3 : 0 < Nat.card (lev qt α) := Nat.card_pos
  have h5 : Nat.card (lev qt α) ≠ 4 := by
    intro h5
    have h6 : AddSubgroup.zmultiples qt = lev qt α := by
      refine AddSubgroup.eq_of_le_of_card_ge h1 ?_
      rw [h5, Nat.card_zmultiples, h4]
    have h7 := a_mem qt α
    rw [← h6] at h7
    obtain ⟨j, hj⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero.2
      ⟨4, by norm_num, four_qt⟩).mem_multiples_iff_mem_zmultiples.2 h7
    exact h.ne_qt hl j hj.symm
  omega

end Angs

lemma eps_le_defect (F : Finset Real.Angle) : eps #F ≤ defect qt F := by
  unfold eps
  split_ifs with h
  · omega
  · have : defect qt F ≠ 0 := fun h0 => h (by
      have := dvd_of_defect (by rw [addOrderOf_four four_qt two_qt_ne]; norm_num) h0
      rwa [addOrderOf_four four_qt two_qt_ne] at this)
    omega

/-- The sizes of the three circles are nearly equal. -/
def Even3 (F : Fin 3 → Finset Real.Angle) : Prop := 1000 ≤ #(F 0) + #(F 1) + #(F 2) ∧
  ∀ i, 333 * (#(F 0) + #(F 1) + #(F 2)) ≤ 1000 * #(F i) ∧
    1000 * #(F i) ≤ 334 * (#(F 0) + #(F 1) + #(F 2))

/-- The linear comparison for a configuration with `c` pairs on the third circle. -/
lemma main_linear {α Δ : Real.Angle} {F : Fin 3 → Finset Real.Angle} (hs : Even3 F) {c : ℕ}
    (hc : c ≤ #(F 2)) (w : ℤ) (hw : 0 ≤ w ∧ w ≤ 3)
    (hw' : 1000 * ((ctr Δ (F 0) : ℤ) + ctr Δ (F 1) + ctr Δ (F 2)) ≤
      334 * (#(F 0) + #(F 1) + #(F 2)) * w)
    (h : regularScore (#(F 0) + #(F 1) + #(F 2)) ![#(F 0), #(F 1), #(F 2)] ≤
      unevenMain α F c + ∑ i, ctr Δ (F i)) :
    (defect α (F 0) + defect qt (F 0) + defect α (F 1) + defect qt (F 1) + 2 * (#(F 2) - c) : ℤ) ≤
      2 * (eps #(F 0) + eps #(F 1) + eps #(F 2)) + w - 1 := by
  obtain ⟨hn, hs⟩ := hs
  have h1 := Nat.cast_le (α := ℤ).2 h
  rw [regular_cast] at h1
  unfold unevenMain at h1
  rw [Fin.sum_univ_three] at h1
  have e1 := sh_add_defect α (F 0)
  have e2 := sh_add_defect α (F 1)
  have e3 := sh_add_defect qt (F 0)
  have e4 := sh_add_defect qt (F 1)
  have i1 := internal_ge #(F 0)
  have i2 := internal_ge #(F 1)
  have i3 := internal_ge #(F 2)
  have s0 := hs 0
  have s1 := hs 1
  have s2 := hs 2
  refine linear_compare (x := #(F 0)) (y := #(F 1)) (z := #(F 2)) (e0 := eps #(F 0))
    (e1 := eps #(F 1)) (e2 := eps #(F 2)) (c0 := ctr Δ (F 0)) (c1 := ctr Δ (F 1))
    (c2 := ctr Δ (F 2)) (E := internalEquilaterals #(F 0) + internalEquilaterals #(F 1) +
      internalEquilaterals #(F 2)) w (by exact_mod_cast hn) (by exact_mod_cast s0.1)
    (by exact_mod_cast s1.1) (by exact_mod_cast s2.1) (by exact_mod_cast s0.2)
    (by exact_mod_cast s1.2) (by exact_mod_cast s2.2) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by rw [sub_nonneg]; exact_mod_cast hc)
    (eps_bounds _) (eps_bounds _) (eps_bounds _) hw hw' (by linarith) ?_
  have f1 : (sh α (F 0) : ℤ) = #(F 0) - defect α (F 0) := by rw [← e1]; push_cast; ring
  have f2 : (sh α (F 1) : ℤ) = #(F 1) - defect α (F 1) := by rw [← e2]; push_cast; ring
  have f3 : (sh qt (F 0) : ℤ) = #(F 0) - defect qt (F 0) := by rw [← e3]; push_cast; ring
  have f4 : (sh qt (F 1) : ℤ) = #(F 1) - defect qt (F 1) := by rw [← e4]; push_cast; ring
  push_cast at h1
  rw [f1, f2, f3, f4] at h1
  linarith

lemma ctr_third {α β Δ : Real.Angle} (h : Angs α β Δ) (hl : 0 < addOrderOf α)
    {F : Finset Real.Angle} (hF : defect β F ≤ 2) : ctr Δ F = 0 := by
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun x hx => ?_)
  rintro ⟨h1, h2⟩
  have hk : ∀ j : ℤ, j ≠ 0 → j • Δ ≠ 0 := fun j hj h0 => hj
    (h.indep hl (j := j) (k := 0) (by rw [h0, zero_zsmul])).1
  have d1 : x ≠ x + Δ := fun h0 => hk 1 one_ne_zero (by rw [one_zsmul]; exact left_eq_add.1 h0)
  have d2 : x ≠ x - Δ := fun h0 => hk 1 one_ne_zero (by rw [one_zsmul]; exact sub_eq_self.1 h0.symm)
  have d3 : x + Δ ≠ x - Δ := fun h0 => hk 2 two_ne_zero (by
    rw [two_zsmul]
    have : Δ + Δ = (x + Δ) - (x - Δ) := by abel
    rw [this, h0, sub_self])
  have h3 : #({x, x + Δ, x - Δ} : Finset Real.Angle) = 3 := by
    rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; tauto), card_pair d3]
  have h4 := card_le_defect (D := β) (h.beta_free hl) (F := F)
    (Y := {x, x + Δ, x - Δ}) (by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption) (by
      have red : ∀ y z : Real.Angle, ∀ i j k : ℤ, y = x + i • Δ → z = x + j • Δ → z = y + k • β →
          z = y := by
        intro y z i j k hy hz hk
        have h5 : (j - i) • Δ = k • β := by
          rw [sub_zsmul, ← sub_eq_add_neg, sub_eq_iff_eq_add]
          have : x + j • Δ = x + (k • β + i • Δ) := by rw [← hz, hk, hy]; abel
          exact add_left_cancel this
        rw [hk, (h.indep hl h5).2, zero_zsmul, add_zero]
      have pt : ∀ y ∈ ({x, x + Δ, x - Δ} : Finset Real.Angle), ∃ i : ℤ, y = x + i • Δ := by
        intro y hy
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · exact ⟨-1, by simp [sub_eq_add_neg]⟩
      intro y hy z hz k hk
      obtain ⟨i, hi⟩ := pt y hy
      obtain ⟨j, hj⟩ := pt z hz
      exact red y z i j k hi hj hk)
  omega

/-- Large configurations are made of levels. -/
theorem exists_levels {α β Δ : Real.Angle} (ha : Angs α β Δ) {F : Fin 3 → Finset Real.Angle}
    (hs : Even3 F) (h : regularScore (#(F 0) + #(F 1) + #(F 2)) ![#(F 0), #(F 1), #(F 2)] ≤
      unevenMain α F (sh β (F 2)) + ∑ i, ctr Δ (F i)) :
    0 < addOrderOf α ∧ defect β (F 2) = 1 ∧ LevelData α Δ F (Nat.card (lev qt α)) := by
  have hlow : ∀ i, 333 ≤ #(F i) := fun i => by have := hs.1; have := (hs.2 i).1; omega
  have hhigh : ∀ i, (1000 * ctr Δ (F i) : ℤ) ≤ 334 * (#(F 0) + #(F 1) + #(F 2)) := fun i => by
    have h1 := ctr_le Δ (F i)
    have h2 := (hs.2 i).2
    exact_mod_cast (Nat.mul_le_mul_left 1000 h1).trans h2
  have b := sh_add_defect β (F 2)
  have hsb : (#(F 2) : ℤ) - sh β (F 2) = defect β (F 2) := by rw [← b]; push_cast; ring
  have t1 := main_linear hs (sh_le β (F 2)) 3 (by norm_num)
    (by linarith [hhigh 0, hhigh 1, hhigh 2]) h
  rw [hsb] at t1
  have p0 := eps_le_defect (F 0)
  have p1 := eps_le_defect (F 1)
  have b0 := eps_bounds #(F 0)
  have b1 := eps_bounds #(F 1)
  have b2 := eps_bounds #(F 2)
  have hl : 0 < addOrderOf α := by
    by_contra h0
    have h0 : ∀ k : ℕ, 0 < k → k • α ≠ 0 := fun k hk hk' => h0
      (addOrderOf_pos_iff.2 (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨k, hk, hk'⟩))
    have l0 := hlow 0
    have l1 := hlow 1
    have q0 := four_le_defect four_qt two_qt_ne h0 (F := F 0) (by omega)
    have q1 := four_le_defect four_qt two_qt_ne h0 (F := F 1) (by omega)
    omega
  have h5 := ha.ord5 hl
  have c0 := circle_cost four_qt two_qt_ne (by omega : 4 ≤ addOrderOf α) (F 0)
  have c1 := circle_cost four_qt two_qt_ne (by omega : 4 ≤ addOrderOf α) (F 1)
  have c0' : 2 * eps #(F 0) ≤ defect qt (F 0) + defect α (F 0) := by
    unfold eps; split_ifs with h6 <;> omega
  have c1' : 2 * eps #(F 1) ≤ defect qt (F 1) + defect α (F 1) := by
    unfold eps; split_ifs with h6 <;> omega
  have hb : 1 ≤ defect β (F 2) := by
    have l2 := hlow 2
    obtain ⟨x, hx⟩ := card_pos.1 (show 0 < #(F 2) by omega)
    obtain ⟨k, hk, hk'⟩ := exists_end (ha.beta_free hl) hx
    exact defect_pos hk hk'
  have hz := ctr_third ha hl (F := F 2) (by omega)
  have t2 := main_linear hs (sh_le β (F 2)) 2 (by norm_num)
    (by rw [hz]; push_cast; linarith [hhigh 0, hhigh 1]) h
  rw [hsb] at t2
  have he2 : eps #(F 2) = 1 := by omega
  have := Angs.lev_finite hl
  have hcirc := fun (F : Finset Real.Angle) (hF : defect qt F + defect α F ≤ 3) =>
    circle_levels four_qt two_qt_ne (by omega : 4 ≤ addOrderOf α) (ha.ne_qt hl)
      (ha.delta_free hl) hF
  have r0 := hcirc (F 0) (by omega)
  have r1 := hcirc (F 1) (by omega)
  have hi : ∀ i : Fin 3, i ≠ 2 → i = 0 ∨ i = 1 := by decide
  refine ⟨hl, by omega, (ha.lev_card hl).1, (ha.lev_card hl).2, fun h4 => ?_, by omega,
    fun i hi' => ?_, fun i hi' => ?_, hz⟩
  · unfold eps at he2; rw [ite_eq_left h4] at he2; exact zero_ne_one he2
  · rcases hi i hi' with rfl | rfl
    · exact r0.1
    · exact r1.1
  · rcases hi i hi' with rfl | rfl
    · exact r0.2
    · exact r1.2

end ErdosPurdyTriangleShapes
