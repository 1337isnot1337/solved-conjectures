import Conjectures.LetacUnfairDice.Rect

/-!
# The first fractional pair and the common fractional maximum
-/

namespace LetacUnfairDice

open Finset

set_option linter.unusedSectionVars false

lemma r2_comm (X Y : Finset ℤ) (m : ℤ) : r2 X Y m = r2 Y X m := by
  unfold r2 rr
  apply card_nbij' Prod.swap Prod.swap
  · intro x hx; simp only [mem_coe, mem_filter, mem_product] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, by rw [← hx.2]; simp [add_comm]⟩
  · intro x hx; simp only [mem_coe, mem_filter, mem_product] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, by rw [← hx.2]; simp [add_comm]⟩
  · intro x _; simp
  · intro x _; simp

namespace Setup

variable (W : Setup)

/-- Some label on either die is fractional. -/
def HasFrac : Prop := (∃ i ∈ W.S, W.a i < 1) ∨ (∃ j ∈ W.T, W.b j < 1)

/-- Offsets of fractional labels from the least labels. -/
noncomputable def offs : Finset ℤ :=
  ((W.S.filter (fun i => W.a i < 1)).image (· - W.S.min' W.hS)) ∪
    ((W.T.filter (fun j => W.b j < 1)).image (· - W.T.min' W.hT))

/-- The offset of the first fractional label. -/
noncomputable def e0 : ℤ := if h : W.offs.Nonempty then W.offs.min' h else 0

/-- The first fractional label of the first die. -/
noncomputable def dS : ℤ := W.S.min' W.hS + W.e0
/-- The first fractional label of the second die. -/
noncomputable def dT : ℤ := W.T.min' W.hT + W.e0

lemma offs_nonempty (hF : W.HasFrac) : W.offs.Nonempty := by
  rcases hF with ⟨i, hi, h⟩ | ⟨j, hj, h⟩
  · exact ⟨_, mem_union_left _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, h⟩, rfl⟩)⟩
  · exact ⟨_, mem_union_right _ (mem_image.mpr ⟨j, mem_filter.mpr ⟨hj, h⟩, rfl⟩)⟩

lemma swap_offs : W.swap.offs = W.offs := by
  unfold offs; rw [union_comm]; rfl

lemma swap_e0 : W.swap.e0 = W.e0 := by
  unfold e0; rw [swap_offs]

lemma swap_dS : W.swap.dS = W.dT := by
  unfold dS dT; rw [swap_e0]; rfl

lemma swap_dT : W.swap.dT = W.dS := by
  unfold dS dT; rw [swap_e0]; rfl

lemma swap_hasFrac (hF : W.HasFrac) : W.swap.HasFrac := by
  rcases hF with h | h
  · exact Or.inr h
  · exact Or.inl h

lemma unit_below_S (hF : W.HasFrac) {i : ℤ} (hi : i ∈ W.S) (hlt : i < W.dS) : W.a i = 1 := by
  by_contra hne
  have h1 : W.a i < 1 := lt_of_le_of_ne (W.ha1 i hi) hne
  have hmem : i - W.S.min' W.hS ∈ W.offs :=
    mem_union_left _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, h1⟩, rfl⟩)
  have := W.offs.min'_le _ hmem
  unfold dS e0 at hlt
  rw [dite_eq_left_of_eq_true (eq_true (W.offs_nonempty hF))] at hlt
  linarith

lemma unit_below_T (hF : W.HasFrac) {j : ℤ} (hj : j ∈ W.T) (hlt : j < W.dT) : W.b j = 1 := by
  have := W.swap.unit_below_S (W.swap_hasFrac hF) (i := j) hj (by rw [swap_dS]; exact hlt)
  simpa using this

/-- Case where the first offset is attained on the first die. -/
lemma first_frac_aux (hF : W.HasFrac) (hS : W.dS ∈ W.S) (hlt : W.a W.dS < 1) :
    W.dT ∈ W.T ∧ W.a W.dS + W.b W.dT = 1 := by
  set t0 := W.T.min' W.hT
  have ht0 := W.T.min'_mem W.hT
  have hb0 : W.b t0 = 1 := W.a_min.2
  have hl : W.a W.dS * W.b t0 < 1 := by rw [hb0, mul_one]; exact hlt
  rcases hpt : W.pt (W.dS, t0) with ⟨i', j'⟩
  obtain ⟨hi', hj', hs, hw, hne, -⟩ := W.pt_row hS ht0 hl hpt
  have := W.T.min'_le _ hj'
  have hlt' : i' < W.dS := by
    rcases lt_or_ge i' W.dS with h | h
    · exact h
    · exfalso; apply hne; linarith
  have ha' := W.unit_below_S hF hi' hlt'
  rw [ha', one_mul, hb0, mul_one] at hw
  have hjle : j' ≤ W.dT := by
    have := W.S.min'_le _ hi'
    unfold dS dT at *; linarith
  have hjeq : j' = W.dT := by
    rcases lt_or_eq_of_le hjle with h | h
    · have := W.unit_below_T hF hj' h
      have := W.ha0 _ hS
      linarith
    · exact h
  subst hjeq
  exact ⟨hj', by linarith⟩

/-- The first fractional labels lie on both dice and their weights sum to one. -/
lemma first_frac (hF : W.HasFrac) :
    W.dS ∈ W.S ∧ W.dT ∈ W.T ∧ W.a W.dS + W.b W.dT = 1 ∧ W.a W.dS < 1 ∧ W.b W.dT < 1 := by
  have hmem := W.offs.min'_mem (W.offs_nonempty hF)
  have he : W.e0 = W.offs.min' (W.offs_nonempty hF) := by
    unfold e0; rw [dite_eq_left_of_eq_true (eq_true (W.offs_nonempty hF))]
  rcases mem_union.mp hmem with h | h
  · obtain ⟨i, hi, hie⟩ := mem_image.mp h
    rw [mem_filter] at hi
    have hd : W.dS = i := by unfold dS; rw [he, ← hie]; ring
    rw [← hd] at hi
    obtain ⟨h1, h2⟩ := W.first_frac_aux hF hi.1 hi.2
    refine ⟨hi.1, h1, h2, hi.2, ?_⟩
    have := W.ha0 _ hi.1; linarith
  · obtain ⟨j, hj, hje⟩ := mem_image.mp h
    rw [mem_filter] at hj
    have hd : W.dT = j := by unfold dT; rw [he, ← hje]; ring
    rw [← hd] at hj
    have := W.swap.first_frac_aux (W.swap_hasFrac hF) (by rw [swap_dS]; exact hj.1)
      (by rw [swap_dS]; exact hj.2)
    rw [swap_dT, swap_dS] at this
    obtain ⟨h1, h2⟩ := this
    simp only [swap_T, swap_a, swap_b] at h1 h2
    refine ⟨h1, hj.1, by linarith, ?_, hj.2⟩
    have := W.hb0 _ hj.1; linarith

/-- Row `dS` misses `max T`. -/
lemma omit_row (hF : W.HasFrac) {j p h : ℤ} (hj : j ∈ W.T) (hpt : W.pt (W.dS, j) = (p, h)) :
    h ≠ W.T.max' W.hT := by
  obtain ⟨hS, -, -, hlt, -⟩ := W.first_frac hF
  obtain ⟨hp, hh, hs, hw, -, hhj⟩ := W.pt_row hS hj (W.lt_one_of_ne hS hj hlt) hpt
  rintro rfl
  have := W.T.le_max' _ hj
  have hjlt : j < W.T.max' W.hT := lt_of_le_of_ne this hhj.symm
  have hpd : p < W.dS := by linarith
  rw [W.unit_below_S hF hp hpd, W.a_max.2] at hw
  have := W.prod_pos hS hj
  linarith

/-- Column `dT` misses `max S`. -/
lemma omit_col (hF : W.HasFrac) {i p h : ℤ} (hi : i ∈ W.S) (hpt : W.pt (i, W.dT) = (p, h)) :
    p ≠ W.S.max' W.hS := by
  obtain ⟨-, hT, -, -, hlt⟩ := W.first_frac hF
  obtain ⟨hp, hh, hs, hw, hpi, -⟩ := W.pt_row hi hT (W.lt_one_of_ne' hi hT hlt) hpt
  rintro rfl
  have := W.S.le_max' _ hi
  have hilt : i < W.S.max' W.hS := lt_of_le_of_ne this hpi.symm
  have hhd : h < W.dT := by linarith
  rw [W.unit_below_T hF hh hhd, W.a_max.1] at hw
  have := W.prod_pos hi hT
  linarith

/-! ### Minimum weights -/

/-- Least weight on the first die. -/
noncomputable def amin : ℝ := W.S.inf' W.hS W.a
/-- Least weight on the second die. -/
noncomputable def bmin : ℝ := W.T.inf' W.hT W.b

lemma amin_le {i : ℤ} (hi : i ∈ W.S) : W.amin ≤ W.a i := inf'_le _ hi
lemma bmin_le {j : ℤ} (hj : j ∈ W.T) : W.bmin ≤ W.b j := inf'_le _ hj
lemma amin_mem : ∃ i ∈ W.S, W.a i = W.amin := by
  obtain ⟨i, hi, h⟩ := exists_mem_eq_inf' W.hS W.a; exact ⟨i, hi, h.symm⟩
lemma bmin_mem : ∃ j ∈ W.T, W.b j = W.bmin := by
  obtain ⟨j, hj, h⟩ := exists_mem_eq_inf' W.hT W.b; exact ⟨j, hj, h.symm⟩
lemma amin_pos : 0 < W.amin := by
  obtain ⟨i, hi, h⟩ := W.amin_mem; rw [← h]; exact W.ha0 i hi
lemma bmin_pos : 0 < W.bmin := by
  obtain ⟨j, hj, h⟩ := W.bmin_mem; rw [← h]; exact W.hb0 j hj
lemma int_amin : IsIntegral ℤ W.amin := by
  obtain ⟨i, hi, h⟩ := W.amin_mem; rw [← h]; exact W.int_a hi
lemma int_bmin : IsIntegral ℤ W.bmin := by
  obtain ⟨j, hj, h⟩ := W.bmin_mem; rw [← h]; exact W.int_b hj

lemma swap_amin : W.swap.amin = W.bmin := rfl
lemma swap_bmin : W.swap.bmin = W.amin := rfl

/-- The largest product below one. -/
noncomputable def M : ℝ := 1 - W.amin * W.bmin

section Main

variable (hF : W.HasFrac) (hle : W.amin ≤ W.bmin)
include hF hle

lemma basic_ineq : W.amin + W.bmin ≤ 1 ∧ W.amin < 1 / 2 ∧ W.bmin < 1 ∧
    W.amin * W.bmin < 1 / 4 := by
  obtain ⟨hS, hT, hsum, hlt1, hlt2⟩ := W.first_frac hF
  have h1 := W.amin_le hS; have h2 := W.bmin_le hT
  have hab : W.amin + W.bmin ≤ 1 := by linarith
  have ha0 := W.amin_pos; have hb0 := W.bmin_pos
  have hne : W.amin ≠ 1 / 2 := ne_half_of_integral W.int_amin
  have hne4 : W.amin * W.bmin ≠ 1 / 4 := ne_quarter_of_integral (W.int_amin.mul W.int_bmin)
  refine ⟨hab, ?_, by linarith, ?_⟩
  · rcases lt_or_eq_of_le (show W.amin ≤ 1 / 2 by linarith) with h | h
    · exact h
    · exact absurd h hne
  · have : W.amin * W.bmin ≤ 1 / 4 := by nlinarith [sq_nonneg (W.amin - W.bmin)]
    exact lt_of_le_of_ne this hne4

lemma M_bounds : 3 / 4 < W.M ∧ W.M < 1 := by
  obtain ⟨-, -, -, h⟩ := W.basic_ineq hF hle
  have := W.amin_pos; have := W.bmin_pos
  unfold M; constructor <;> nlinarith

lemma prod_le_M {i j : ℤ} (hi : i ∈ W.S) (hj : j ∈ W.T) (hlt : W.a i * W.b j < 1) :
    W.a i * W.b j ≤ W.M := by
  rcases hpt : W.pt (i, j) with ⟨p, h⟩
  obtain ⟨hp, hh, -, hw, -, -⟩ := W.pt_row hi hj hlt hpt
  have h1 := W.amin_le hp; have h2 := W.bmin_le hh
  have := W.amin_pos; have := W.bmin_pos
  have : W.amin * W.bmin ≤ W.a p * W.b h := mul_le_mul h1 h2 W.bmin_pos.le (W.ha0 p hp).le
  unfold M; linarith

lemma frac_a_le_M {i : ℤ} (hi : i ∈ W.S) (hlt : W.a i < 1) : W.a i ≤ W.M := by
  have := W.prod_le_M hF hle hi (W.T.max'_mem W.hT) (by rw [W.a_max.2, mul_one]; exact hlt)
  rwa [W.a_max.2, mul_one] at this

lemma frac_b_le_M {j : ℤ} (hj : j ∈ W.T) (hlt : W.b j < 1) : W.b j ≤ W.M := by
  have := W.prod_le_M hF hle (W.S.max'_mem W.hS) hj (by rw [W.a_max.1, one_mul]; exact hlt)
  rwa [W.a_max.1, one_mul] at this

/-- A product above `M²` and below one has exactly one unit label. -/
lemma big_prod {i j : ℤ} (hi : i ∈ W.S) (hj : j ∈ W.T) (hbig : W.M ^ 2 < W.a i * W.b j)
    (_hlt : W.a i * W.b j < 1) : W.a i = 1 ∨ W.b j = 1 := by
  by_contra hcon
  push Not at hcon
  have h1 := W.frac_a_le_M hF hle hi (lt_of_le_of_ne (W.ha1 i hi) hcon.1)
  have h2 := W.frac_b_le_M hF hle hj (lt_of_le_of_ne (W.hb1 j hj) hcon.2)
  have := W.ha0 i hi; have := W.hb0 j hj
  have : W.a i * W.b j ≤ W.M * W.M := mul_le_mul h1 h2 (W.hb0 j hj).le (by linarith)
  nlinarith

/-- A pair of product `ab` consists of minimum weights. -/
lemma min_pair {i j : ℤ} (hi : i ∈ W.S) (hj : j ∈ W.T) (h : W.a i * W.b j = W.amin * W.bmin) :
    W.a i = W.amin ∧ W.b j = W.bmin := by
  have h1 := W.amin_le hi; have h2 := W.bmin_le hj
  have := W.amin_pos; have := W.bmin_pos
  constructor
  · by_contra hne
    have : W.amin < W.a i := lt_of_le_of_ne h1 (Ne.symm hne)
    nlinarith
  · by_contra hne
    have : W.bmin < W.b j := lt_of_le_of_ne h2 (Ne.symm hne)
    nlinarith

/-- Partners of `F × G`. -/
lemma pt_FG {i j : ℤ} (hi : i ∈ W.A W.amin) (hj : j ∈ W.B W.bmin) :
    W.pt (i, j) ∈ (W.A 1 ×ˢ W.B W.M) ∪ (W.A W.M ×ˢ W.B 1) := by
  rw [mem_A] at hi; rw [mem_B] at hj
  obtain ⟨hM1, hM2⟩ := W.M_bounds hF hle
  have hl : W.a i * W.b j < 1 := by
    rw [hi.2, hj.2]; obtain ⟨-, -, -, h⟩ := W.basic_ineq hF hle; linarith
  rcases hpt : W.pt (i, j) with ⟨p, h⟩
  obtain ⟨hp, hh, -, hw, -, -⟩ := W.pt_row hi.1 hj.1 hl hpt
  rw [hi.2, hj.2] at hw
  have hwM : W.a p * W.b h = W.M := by unfold M; linarith
  have hbig : W.M ^ 2 < W.a p * W.b h := by rw [hwM]; nlinarith
  rcases W.big_prod hF hle hp hh hbig (by linarith) with h1 | h1
  · rw [h1, one_mul] at hwM
    exact mem_union_left _ (mem_product.mpr ⟨W.mem_A.mpr ⟨hp, h1⟩, W.mem_B.mpr ⟨hh, hwM⟩⟩)
  · rw [h1, mul_one] at hwM
    exact mem_union_right _ (mem_product.mpr ⟨W.mem_A.mpr ⟨hp, hwM⟩, W.mem_B.mpr ⟨hh, h1⟩⟩)

/-- Partners of pairs of product `M`. -/
lemma pt_M {p h : ℤ} (hp : p ∈ W.S) (hh : h ∈ W.T) (hw : W.a p * W.b h = W.M) :
    W.pt (p, h) ∈ W.A W.amin ×ˢ W.B W.bmin := by
  obtain ⟨hM1, hM2⟩ := W.M_bounds hF hle
  rcases hpt : W.pt (p, h) with ⟨i, j⟩
  obtain ⟨hi, hj, -, hw', -, -⟩ := W.pt_row hp hh (by linarith) hpt
  rw [hw] at hw'
  have := W.min_pair hF hle hi hj (by unfold M at hw'; linarith)
  exact mem_product.mpr ⟨W.mem_A.mpr ⟨hi, this.1⟩, W.mem_B.mpr ⟨hj, this.2⟩⟩

lemma rr_FG (m : ℤ) : rr (W.A W.amin ×ˢ W.B W.bmin) m =
    rr ((W.A 1 ×ˢ W.B W.M) ∪ (W.A W.M ×ˢ W.B 1)) m := by
  obtain ⟨hM1, hM2⟩ := W.M_bounds hF hle
  apply W.rr_eq_of_pt
  · intro x hx
    rw [mem_product, mem_A, mem_B] at hx
    refine ⟨hx.1.1, hx.2.1, ?_, W.pt_FG hF hle (W.mem_A.mpr hx.1) (W.mem_B.mpr hx.2)⟩
    rw [hx.1.2, hx.2.2]; obtain ⟨-, -, -, h⟩ := W.basic_ineq hF hle; linarith
  · intro y hy
    have : y.1 ∈ W.S ∧ y.2 ∈ W.T ∧ W.a y.1 * W.b y.2 = W.M := by
      rcases mem_union.mp hy with h | h <;> rw [mem_product, mem_A, mem_B] at h
      · exact ⟨h.1.1, h.2.1, by rw [h.1.2, h.2.2, one_mul]⟩
      · exact ⟨h.1.1, h.2.1, by rw [h.1.2, h.2.2, mul_one]⟩
    exact ⟨this.1, this.2.1, by linarith [this.2.2], W.pt_M hF hle this.1 this.2.1 this.2.2⟩

lemma F_nonempty : (W.A W.amin).Nonempty := by
  obtain ⟨i, hi, h⟩ := W.amin_mem; exact ⟨i, W.mem_A.mpr ⟨hi, h⟩⟩
lemma G_nonempty : (W.B W.bmin).Nonempty := by
  obtain ⟨j, hj, h⟩ := W.bmin_mem; exact ⟨j, W.mem_B.mpr ⟨hj, h⟩⟩
lemma U_nonempty : (W.A 1).Nonempty := ⟨_, W.mem_A.mpr ⟨W.S.max'_mem W.hS, W.a_max.1⟩⟩
lemma V_nonempty : (W.B 1).Nonempty := ⟨_, W.mem_B.mpr ⟨W.T.max'_mem W.hT, W.a_max.2⟩⟩

/-- Both `P = A_M` and `Q = B_M` are nonempty. -/
lemma PQ_nonempty : (W.A W.M).Nonempty ∧ (W.B W.M).Nonempty := by
  obtain ⟨-, ha2, hb1, -⟩ := W.basic_ineq hF hle
  have hFG : (W.A W.amin ×ˢ W.B W.bmin).Nonempty :=
    (W.F_nonempty hF hle).product (W.G_nonempty hF hle)
  have hne : W.A W.M ×ˢ W.B 1 ≠ ∅ ∨ W.A 1 ×ˢ W.B W.M ≠ ∅ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨i, j⟩, hx⟩ := hFG
    have := W.pt_FG hF hle (mem_product.mp hx).1 (mem_product.mp hx).2
    rw [hcon.1, hcon.2] at this; simp at this
  constructor
  · by_contra hP
    rw [not_nonempty_iff_eq_empty] at hP
    have hQ : (W.B W.M).Nonempty := by
      rcases hne with h | h
      · rw [hP] at h; simp at h
      · exact (nonempty_product.mp (nonempty_iff_ne_empty.mpr h)).2
    apply W.rect (by linarith : W.amin < 1) (W.F_nonempty hF hle) (W.G_nonempty hF hle) hQ
    intro m
    have := W.rr_FG hF hle m
    rw [hP, empty_product, union_empty] at this
    exact this
  · by_contra hQ
    rw [not_nonempty_iff_eq_empty] at hQ
    have hP : (W.A W.M).Nonempty := by
      rcases hne with h | h
      · exact (nonempty_product.mp (nonempty_iff_ne_empty.mpr h)).1
      · rw [hQ] at h; simp at h
    apply W.swap.rect (s := W.bmin) (e := W.amin) (h := W.M) hb1 (W.G_nonempty hF hle)
      (W.F_nonempty hF hle) hP
    intro m
    have := W.rr_FG hF hle m
    rw [hQ, product_empty, empty_union] at this
    change r2 (W.B W.bmin) (W.A W.amin) m = r2 (W.B 1) (W.A W.M) m
    rw [r2_comm, r2_comm (W.B 1)]
    exact this

lemma card_U_le_F : (W.A 1).card ≤ (W.A W.amin).card := by
  obtain ⟨-, hQ⟩ := W.PQ_nonempty hF hle
  have hM := (W.M_bounds hF hle).2
  have hinj : (W.A 1 ×ˢ W.B W.M).card ≤ (W.A W.amin ×ˢ W.B W.M).card := by
    apply card_le_card_of_injOn (fun y => ((W.pt y).1, y.2))
    · rintro ⟨p, h⟩ hy
      rw [mem_coe, mem_product] at hy ⊢
      obtain ⟨hp, hpa⟩ := W.mem_A.mp hy.1; obtain ⟨hh, hhb⟩ := W.mem_B.mp hy.2
      have := W.pt_M hF hle hp hh (by rw [hpa, hhb, one_mul])
      exact ⟨(mem_product.mp this).1, hy.2⟩
    · rintro ⟨p, h⟩ hy ⟨p', h'⟩ hy' heq
      rw [mem_coe, mem_product] at hy hy'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h1, h2⟩ := heq
      subst h2
      obtain ⟨hp, hpa⟩ := W.mem_A.mp hy.1; obtain ⟨hh, hhb⟩ := W.mem_B.mp hy.2
      obtain ⟨hp', hpa'⟩ := W.mem_A.mp hy'.1
      have m1 := W.pt_M hF hle hp hh (by rw [hpa, hhb, one_mul])
      have m2 := W.pt_M hF hle hp' hh (by rw [hpa', hhb, one_mul])
      rcases e1 : W.pt (p, h) with ⟨i, j⟩
      rcases e2 : W.pt (p', h) with ⟨i', j'⟩
      rw [e1, e2] at h1; rw [e1] at m1; rw [e2] at m2
      simp only at h1; subst h1
      obtain ⟨-, -, s1, -, -, -⟩ := W.pt_row hp hh (by rw [hpa, hhb, one_mul]; exact hM) e1
      obtain ⟨-, -, s2, -, -, -⟩ := W.pt_row hp' hh (by rw [hpa', hhb, one_mul]; exact hM) e2
      rw [mem_product] at m1 m2
      have := W.class_diff hp (W.mem_B.mp m1.2).1 hp' (W.mem_B.mp m2.2).1 (by rw [hpa, hpa'])
        (by rw [(W.mem_B.mp m1.2).2, (W.mem_B.mp m2.2).2]) (by linarith)
      simp only at this; rw [this.1]
  rw [card_product, card_product] at hinj
  exact Nat.le_of_mul_le_mul_right hinj (card_pos.mpr hQ)

lemma card_V_le_G : (W.B 1).card ≤ (W.B W.bmin).card := by
  obtain ⟨hP, -⟩ := W.PQ_nonempty hF hle
  have hM := (W.M_bounds hF hle).2
  have hinj : (W.A W.M ×ˢ W.B 1).card ≤ (W.A W.M ×ˢ W.B W.bmin).card := by
    apply card_le_card_of_injOn (fun y => (y.1, (W.pt y).2))
    · rintro ⟨p, h⟩ hy
      rw [mem_coe, mem_product] at hy ⊢
      obtain ⟨hp, hpa⟩ := W.mem_A.mp hy.1; obtain ⟨hh, hhb⟩ := W.mem_B.mp hy.2
      have := W.pt_M hF hle hp hh (by rw [hpa, hhb, mul_one])
      exact ⟨hy.1, (mem_product.mp this).2⟩
    · rintro ⟨p, h⟩ hy ⟨p', h'⟩ hy' heq
      rw [mem_coe, mem_product] at hy hy'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h1, h2⟩ := heq
      subst h1
      obtain ⟨hp, hpa⟩ := W.mem_A.mp hy.1; obtain ⟨hh, hhb⟩ := W.mem_B.mp hy.2
      obtain ⟨hh', hhb'⟩ := W.mem_B.mp hy'.2
      have m1 := W.pt_M hF hle hp hh (by rw [hpa, hhb, mul_one])
      have m2 := W.pt_M hF hle hp hh' (by rw [hpa, hhb', mul_one])
      rcases e1 : W.pt (p, h) with ⟨i, j⟩
      rcases e2 : W.pt (p, h') with ⟨i', j'⟩
      rw [e1, e2] at h2; rw [e1] at m1; rw [e2] at m2
      simp only at h2; subst h2
      obtain ⟨-, -, s1, -, -, -⟩ := W.pt_row hp hh (by rw [hpa, hhb, mul_one]; exact hM) e1
      obtain ⟨-, -, s2, -, -, -⟩ := W.pt_row hp hh' (by rw [hpa, hhb', mul_one]; exact hM) e2
      rw [mem_product] at m1 m2
      have := W.class_diff (W.mem_A.mp m1.1).1 hh (W.mem_A.mp m2.1).1 hh'
        (by rw [(W.mem_A.mp m1.1).2, (W.mem_A.mp m2.1).2]) (by rw [hhb, hhb']) (by linarith)
      simp only at this; rw [this.2]
  rw [card_product, card_product] at hinj
  exact Nat.le_of_mul_le_mul_left hinj (card_pos.mpr hP)

end Main

end Setup

end LetacUnfairDice
