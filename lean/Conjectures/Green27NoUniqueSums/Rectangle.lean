import Conjectures.Green27NoUniqueSums.Bounds

/-!
# The rectangle fact (Section 1)

For disjoint nonempty `B, D ⊆ A` with `|B| + |D| < log₂ p`, some pair across `B, D` has its row
image outside the rectangle of all pairs with one member in each set.

The proof follows the written one: a minimal invariant subrectangle has only side-wise constant
rational solutions (`side_const`), the labels minus a pinned element on each side give a nonzero
solution modulo `p`, and the determinant core with rows of squared norm at most `4` gives
`p ≤ 2 ^ (s - 2)`.
-/

open Finset Matrix

namespace Green27NoUniqueSums

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The row map sends every pair across `B, D` to a pair across `B, D`. -/
def RectInvariant (μ : Sym2 G → Sym2 G) (B D : Finset G) : Prop :=
  ∀ b ∈ B, ∀ d ∈ D, ∃ c ∈ B, ∃ e ∈ D, μ s(b, d) = s(c, e)

omit [AddCommGroup G] [DecidableEq G] in
/-- On a minimal invariant rectangle every ordered-field solution of the row equations is
constant on each side (the maximizers form an invariant subrectangle). -/
theorem side_const {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (μ : Sym2 G → Sym2 G) (B D : Finset G) (hBne : B.Nonempty) (hDne : D.Nonempty)
    (hinv : RectInvariant μ B D)
    (hmin : ∀ B₁ ⊆ B, ∀ D₁ ⊆ D, B₁.Nonempty → D₁.Nonempty → RectInvariant μ B₁ D₁ →
      B.card + D.card ≤ B₁.card + D₁.card)
    (z : G → K) (hz : ∀ b ∈ B, ∀ d ∈ D, zsum z (μ s(b, d)) = z b + z d) :
    (∀ b ∈ B, ∀ b' ∈ B, z b = z b') ∧ (∀ d ∈ D, ∀ d' ∈ D, z d = z d') := by
  classical
  set mB := B.sup' hBne z
  set mD := D.sup' hDne z
  set MB := B.filter (fun x => z x = mB) with hMB
  set MD := D.filter (fun x => z x = mD) with hMD
  have hMBne : MB.Nonempty := by
    obtain ⟨x, hx, hxm⟩ := exists_mem_eq_sup' hBne z
    exact ⟨x, mem_filter.2 ⟨hx, hxm.symm⟩⟩
  have hMDne : MD.Nonempty := by
    obtain ⟨x, hx, hxm⟩ := exists_mem_eq_sup' hDne z
    exact ⟨x, mem_filter.2 ⟨hx, hxm.symm⟩⟩
  have hinvM : RectInvariant μ MB MD := by
    intro b hb d hd
    rw [mem_filter] at hb hd
    obtain ⟨c, hc, e, he, hce⟩ := hinv b hb.1 d hd.1
    have h := hz b hb.1 d hd.1
    rw [hce, zsum_mk] at h
    have h1 : z c ≤ mB := le_sup' z hc
    have h2 : z e ≤ mD := le_sup' z he
    refine ⟨c, mem_filter.2 ⟨hc, ?_⟩, e, mem_filter.2 ⟨he, ?_⟩, hce⟩
    · linarith [hb.2, hd.2]
    · linarith [hb.2, hd.2]
  have hc := hmin MB (filter_subset _ _) MD (filter_subset _ _) hMBne hMDne hinvM
  have hcB : MB.card ≤ B.card := card_le_card (filter_subset _ _)
  have hcD : MD.card ≤ D.card := card_le_card (filter_subset _ _)
  have hEB : MB = B := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have hED : MD = D := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  constructor
  · intro b hb b' hb'
    have h1 : b ∈ MB := hEB ▸ hb
    have h2 : b' ∈ MB := hEB ▸ hb'
    rw [mem_filter] at h1 h2
    rw [h1.2, h2.2]
  · intro d hd d' hd'
    have h1 : d ∈ MD := hED ▸ hd
    have h2 : d' ∈ MD := hED ▸ hd'
    rw [mem_filter] at h1 h2
    rw [h1.2, h2.2]

/-- For `0 ≤ x, y ≤ 1`, `(x - y) ^ 2 ≤ x + y`. -/
theorem sq_sub_le_add_of_le_one {x y : ℤ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) : (x - y) ^ 2 ≤ x + y := by
  interval_cases x <;> interval_cases y <;> norm_num

/-- **The rectangle fact (Section 1).**  Let `R` be a row system on `A ⊆ ZMod p` and let
`B, D ⊆ A` be disjoint and nonempty with `|B| + |D| < log₂ p`.  Then some pair `s(b, d)` with
`b ∈ B`, `d ∈ D` has its image `R.μ s(b, d)` outside the rectangle, that is, not of the form
`s(c, e)` with `c ∈ B`, `e ∈ D`. -/
theorem rectangle_fact {p : ℕ} [hp : Fact p.Prime] {A : Finset (ZMod p)} (R : RowSystem A)
    {B D : Finset (ZMod p)} (hB : B ⊆ A) (hD : D ⊆ A) (hBD : Disjoint B D)
    (hBne : B.Nonempty) (hDne : D.Nonempty)
    (hlog : ((B.card + D.card : ℕ) : ℝ) < Real.logb 2 p) :
    ∃ b ∈ B, ∃ d ∈ D, ∀ c ∈ B, ∀ e ∈ D, R.μ s(b, d) ≠ s(c, e) := by
  classical
  by_contra hcon
  push Not at hcon
  have hinv : RectInvariant R.μ B D := hcon
  -- a minimal invariant subrectangle
  set S := (B.powerset ×ˢ D.powerset).filter
    (fun P => P.1.Nonempty ∧ P.2.Nonempty ∧ RectInvariant R.μ P.1 P.2) with hS
  have hSne : S.Nonempty :=
    ⟨(B, D), mem_filter.2 ⟨mem_product.2 ⟨mem_powerset_self B, mem_powerset_self D⟩,
      hBne, hDne, hinv⟩⟩
  obtain ⟨⟨B', D'⟩, hP, hPmin⟩ := exists_min_image S (fun P => P.1.card + P.2.card) hSne
  simp only [hS, mem_filter, mem_product, mem_powerset] at hP
  obtain ⟨⟨hB'B, hD'D⟩, hB'ne, hD'ne, hinv'⟩ := hP
  have hmin : ∀ B₁ ⊆ B', ∀ D₁ ⊆ D', B₁.Nonempty → D₁.Nonempty → RectInvariant R.μ B₁ D₁ →
      B'.card + D'.card ≤ B₁.card + D₁.card := by
    intro B₁ hB₁ D₁ hD₁ h1 h2 h3
    exact hPmin (B₁, D₁) (by
      simp only [hS, mem_filter, mem_product, mem_powerset]
      exact ⟨⟨hB₁.trans hB'B, hD₁.trans hD'D⟩, h1, h2, h3⟩)
  have hdisj : Disjoint B' D' := disjoint_of_subset_left hB'B (disjoint_of_subset_right hD'D hBD)
  obtain ⟨b0, hb0⟩ := hB'ne
  obtain ⟨d0, hd0⟩ := hD'ne
  have hb0d0 : b0 ≠ d0 := fun h => disjoint_left.1 hdisj hb0 (h ▸ hd0)
  have hd0B : d0 ∉ B' := fun h => disjoint_left.1 hdisj h hd0
  have hpairA : ∀ b ∈ B', ∀ d ∈ D', s(b, d) ∈ A.sym2 := fun b hb d hd =>
    mk_mem_sym2_iff.2 ⟨hB (hB'B hb), hD (hD'D hd)⟩
  -- some element other than the two pinned ones
  set cols := ((B' ∪ D').erase b0).erase d0 with hcols
  have hy : ∃ y ∈ cols, True := by
    by_contra hno
    push Not at hno
    have hB1 : ∀ b ∈ B', b = b0 := by
      intro b hb
      by_contra hne
      have hbd : b ≠ d0 := fun h => hd0B (h ▸ hb)
      exact hno b (mem_erase.2 ⟨hbd, mem_erase.2 ⟨hne, mem_union_left _ hb⟩⟩)
    have hD1 : ∀ d ∈ D', d = d0 := by
      intro d hd
      by_contra hne
      have hdb : d ≠ b0 := fun h => hd0B (by
        have := disjoint_left.1 hdisj hb0; rw [← h] at this; exact absurd hd this)
      exact hno d (mem_erase.2 ⟨hne, mem_erase.2 ⟨hdb, mem_union_right _ hd⟩⟩)
    obtain ⟨c, hc, e, he, hce⟩ := hinv' b0 hb0 d0 hd0
    rw [hB1 c hc, hD1 e he] at hce
    exact R.ne_self _ (hpairA b0 hb0 d0 hd0) hce
  obtain ⟨y0, hy0, -⟩ := hy
  -- the matrix
  let κ := {y // y ∈ cols}
  let ι := {P // P ∈ B' ×ˢ D'}
  let M : Matrix ι κ ℤ := fun P y => cnt s(P.1.1, P.1.2) y.1 - cnt (R.μ s(P.1.1, P.1.2)) y.1
  have hPmem : ∀ P : ι, P.1.1 ∈ B' ∧ P.1.2 ∈ D' := fun P => mem_product.1 P.2
  have rowsum : ∀ {T : Type} [CommRing T] (z : ZMod p → T), z b0 = 0 → z d0 = 0 →
      ∀ P : ι, ∑ y : κ, ((M P y : ℤ) : T) * z y.1 =
        zsum z s(P.1.1, P.1.2) - zsum z (R.μ s(P.1.1, P.1.2)) := by
    intro T _ z hzb hzd P
    obtain ⟨hb, hd⟩ := hPmem P
    obtain ⟨c, hc, e, he, hce⟩ := hinv' _ hb _ hd
    have h1 : ∑ y : κ, ((M P y : ℤ) : T) * z y.1 =
        ∑ y ∈ cols, ((cnt s(P.1.1, P.1.2) y : T) - cnt (R.μ s(P.1.1, P.1.2)) y) * z y := by
      rw [← sum_coe_sort cols]
      refine sum_congr rfl fun y _ => ?_
      simp [M]
    rw [h1, hcols, sum_erase_of_zero _ _ _ (by simp [hzd]),
      sum_erase_of_zero _ _ _ (by simp [hzb])]
    rw [← sum_cnt_eq_zsum (B' ∪ D') z _ (mk_mem_sym2_iff.2
        ⟨mem_union_left _ hb, mem_union_right _ hd⟩),
      ← sum_cnt_eq_zsum (B' ∪ D') z (R.μ s(P.1.1, P.1.2)) (by
        rw [hce]; exact mk_mem_sym2_iff.2 ⟨mem_union_left _ hc, mem_union_right _ he⟩),
      ← sum_sub_distrib]
    simp only [sub_mul]
  have hQ : ∀ x : κ → ℚ, (M.map (Int.cast : ℤ → ℚ)) *ᵥ x = 0 → x = 0 := by
    intro x hx
    let z : ZMod p → ℚ := fun y => if h : y ∈ cols then x ⟨y, h⟩ else 0
    have hzb : z b0 = 0 := by simp [z, hcols]
    have hzd : z d0 = 0 := by simp [z, hcols]
    have hzx : ∀ y : κ, z y.1 = x y := fun y => by simp only [z, y.2, dite_true]; rfl
    have hrow : ∀ b ∈ B', ∀ d ∈ D', zsum z (R.μ s(b, d)) = z b + z d := by
      intro b hb d hd
      have h1 := congrFun hx ⟨(b, d), mem_product.2 ⟨hb, hd⟩⟩
      have h2 := rowsum z hzb hzd ⟨(b, d), mem_product.2 ⟨hb, hd⟩⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at h1
      simp_rw [hzx] at h2
      rw [h1, zsum_mk] at h2
      linarith
    obtain ⟨hcB, hcD⟩ := side_const R.μ B' D' ⟨b0, hb0⟩ ⟨d0, hd0⟩ hinv' hmin z hrow
    funext y
    rw [← hzx y, Pi.zero_apply]
    have hy : y.1 ∈ ((B' ∪ D').erase b0).erase d0 := y.2
    rw [mem_erase, mem_erase, mem_union] at hy
    rcases hy.2.2 with hyB | hyD
    · rw [hcB _ hyB _ hb0, hzb]
    · rw [hcD _ hyD _ hd0, hzd]
  -- the labels, pinned on each side
  let v' : ZMod p → ZMod p := fun y => if y ∈ B' then y - b0 else if y ∈ D' then y - d0 else 0
  have hvb : v' b0 = 0 := by simp [v', hb0]
  have hvd : v' d0 = 0 := by simp [v', hd0B, hd0]
  let v : κ → ZMod p := fun y => v' y.1
  have hv0 : v ≠ 0 := by
    intro h
    have h1 := congrFun h ⟨y0, hy0⟩
    simp only [v, Pi.zero_apply] at h1
    have hy := hy0
    rw [hcols, mem_erase, mem_erase, mem_union] at hy
    by_cases hyB : y0 ∈ B'
    · simp only [v', hyB, ite_true] at h1
      exact hy.2.1 (sub_eq_zero.1 h1)
    · have hyD : y0 ∈ D' := hy.2.2.resolve_left hyB
      simp only [v', hyB, hyD, ite_false, ite_true] at h1
      exact hy.1 (sub_eq_zero.1 h1)
  have hv : (M.map (Int.cast : ℤ → ZMod p)) *ᵥ v = 0 := by
    funext P
    have h2 := rowsum v' hvb hvd P
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    rw [h2]
    obtain ⟨hb, hd⟩ := hPmem P
    obtain ⟨c, hc, e, he, hce⟩ := hinv' _ hb _ hd
    have hsum := R.sum_eq _ (hpairA _ hb _ hd)
    rw [hce] at hsum ⊢
    simp only [pairSum_mk] at hsum
    have hdB : P.1.2 ∉ B' := fun h => disjoint_left.1 hdisj h hd
    have heB : e ∉ B' := fun h => disjoint_left.1 hdisj h he
    simp only [zsum_mk, v', hb, hc, hdB, heB, hd, he, ite_true, ite_false]
    linear_combination -hsum
  have hB4 : ∀ P, ∑ y, ((M P y : ℝ) / (fun _ => (1 : ℝ)) y) ^ 2 ≤ 4 := by
    intro P
    obtain ⟨hb, hd⟩ := hPmem P
    obtain ⟨c, hc, e, he, hce⟩ := hinv' _ hb _ hd
    have hbd : P.1.1 ≠ P.1.2 := fun h => disjoint_left.1 hdisj hb (h ▸ hd)
    have hce' : c ≠ e := fun h => disjoint_left.1 hdisj hc (h ▸ he)
    simp only [div_one]
    have hint : ∑ y ∈ cols, (cnt s(P.1.1, P.1.2) y - cnt (R.μ s(P.1.1, P.1.2)) y) ^ 2 ≤ 4 := by
      calc ∑ y ∈ cols, (cnt s(P.1.1, P.1.2) y - cnt (R.μ s(P.1.1, P.1.2)) y) ^ 2
          ≤ ∑ y ∈ cols, (cnt s(P.1.1, P.1.2) y + cnt (R.μ s(P.1.1, P.1.2)) y) := by
            refine sum_le_sum fun y _ => ?_
            rw [hce]
            exact sq_sub_le_add_of_le_one (cnt_nonneg _ _) (cnt_le_one_of_ne hbd _)
              (cnt_nonneg _ _) (cnt_le_one_of_ne hce' _)
        _ ≤ 4 := by
            rw [sum_add_distrib]
            have := sum_cnt_le_two s(P.1.1, P.1.2) cols
            have := sum_cnt_le_two (R.μ s(P.1.1, P.1.2)) cols
            linarith
    have hcast : ∑ y : κ, ((M P y : ℤ) : ℝ) ^ 2 =
        ((∑ y ∈ cols, (cnt s(P.1.1, P.1.2) y - cnt (R.μ s(P.1.1, P.1.2)) y) ^ 2 : ℤ) : ℝ) := by
      rw [← sum_coe_sort cols]
      push_cast
      refine sum_congr rfl fun y _ => ?_
      simp [M]
    rw [hcast]
    exact_mod_cast hint
  have key := prime_sq_le M p hQ v hv0 hv (fun _ => 1) (fun _ => one_pos) 4 hB4
  simp only [prod_const_one, one_pow, mul_one] at key
  -- counting the columns
  have hcard : Fintype.card κ + 2 = B'.card + D'.card := by
    rw [Fintype.card_coe, hcols, card_erase_of_mem (mem_erase.2 ⟨hb0d0.symm,
      mem_union_right _ hd0⟩), card_erase_of_mem (mem_union_left _ hb0),
      card_union_of_disjoint hdisj]
    have : 1 ≤ B'.card := card_pos.2 ⟨b0, hb0⟩
    have : 1 ≤ D'.card := card_pos.2 ⟨d0, hd0⟩
    omega
  have hsub : B'.card + D'.card ≤ B.card + D.card :=
    add_le_add (card_le_card hB'B) (card_le_card hD'D)
  set k := Fintype.card κ
  have key2 : (p : ℝ) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num; exact key
  have hp2 : (p : ℝ) ≤ 2 ^ k :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 key2
  have hlt : (2 : ℝ) ^ ((B.card + D.card : ℕ) : ℝ) < p :=
    (Real.lt_logb_iff_rpow_lt (by norm_num) (by exact_mod_cast hp.out.pos)).1 hlog
  rw [Real.rpow_natCast] at hlt
  have : (2 : ℝ) ^ k ≤ 2 ^ (B.card + D.card) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

end Green27NoUniqueSums
