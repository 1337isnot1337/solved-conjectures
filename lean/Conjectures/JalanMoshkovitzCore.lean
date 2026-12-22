import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jalan–Moshkovitz: Core Phase, Character Bias, Disjoint Pairs, Balancing, and Greedy Potential

Shared foundational lemmas for the constant-bias and variable-error constructions in
`results/jalan-moshkovitz-abelian-bias/`.
-/

namespace JalanMoshkovitz

open scoped BigOperators

/-! ## 1. Phase distance to the nearest integer -/

/-- Distance from a real number (measured in turns) to the nearest integer. -/
noncomputable def phaseDist (x : ℝ) : ℝ :=
  |x - (⌊x + 1 / 2⌋ : ℤ)|

theorem phaseDist_nonneg (x : ℝ) : 0 ≤ phaseDist x :=
  abs_nonneg _

theorem phaseDist_zero : phaseDist 0 = 0 := by
  unfold phaseDist
  have h : ⌊(0 : ℝ) + 1 / 2⌋ = 0 := by
    rw [zero_add]
    exact Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [h]
  simp

theorem phaseDist_le_half (x : ℝ) : phaseDist x ≤ 1 / 2 := by
  unfold phaseDist
  rw [abs_le]
  have h1 : (⌊x + 1 / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have h2 : x + 1 / 2 < (⌊x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  constructor <;> linarith

theorem phaseDist_le_abs_sub_int (x : ℝ) (k : ℤ) : phaseDist x ≤ |x - k| := by
  unfold phaseDist
  set m : ℤ := ⌊x + 1 / 2⌋
  have h1 : (m : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have h2 : x + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  rcases lt_trichotomy k m with hlt | rfl | hgt
  · have hkm : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    rw [abs_le]
    have hpos : 0 ≤ x - (k : ℝ) := by linarith
    rw [abs_of_nonneg hpos]
    constructor <;> linarith
  · exact le_rfl
  · have hmk : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    rw [abs_le]
    have hneg : x - (k : ℝ) ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]
    constructor <;> linarith

theorem phaseDist_add_int (x : ℝ) (k : ℤ) : phaseDist (x + k) = phaseDist x := by
  unfold phaseDist
  have h : ⌊x + (k : ℝ) + 1 / 2⌋ = ⌊x + 1 / 2⌋ + k := by
    have : x + (k : ℝ) + 1 / 2 = (x + 1 / 2) + (k : ℝ) := by ring
    rw [this, Int.floor_add_intCast]
  rw [h]
  push_cast
  ring_nf

theorem phaseDist_sub_int (x : ℝ) (k : ℤ) : phaseDist (x - k) = phaseDist x := by
  have h := phaseDist_add_int x (-k)
  simpa [sub_eq_add_neg] using h

theorem phaseDist_neg (x : ℝ) : phaseDist (-x) = phaseDist x := by
  apply le_antisymm
  · have h := phaseDist_le_abs_sub_int (-x) (-⌊x + 1 / 2⌋)
    refine h.trans ?_
    unfold phaseDist
    push_cast
    rw [show -x - -(⌊x + 1 / 2⌋ : ℝ) = -(x - (⌊x + 1 / 2⌋ : ℝ)) by ring, abs_neg]
  · have h := phaseDist_le_abs_sub_int x (-⌊-x + 1 / 2⌋)
    refine h.trans ?_
    unfold phaseDist
    push_cast
    rw [show x - -(⌊-x + 1 / 2⌋ : ℝ) = -(-x - (⌊-x + 1 / 2⌋ : ℝ)) by ring, abs_neg]

theorem phaseDist_add_le (x y : ℝ) : phaseDist (x + y) ≤ phaseDist x + phaseDist y := by
  have h := phaseDist_le_abs_sub_int (x + y) (⌊x + 1 / 2⌋ + ⌊y + 1 / 2⌋)
  refine h.trans ?_
  push_cast
  have hrew : x + y - ((⌊x + 1 / 2⌋ : ℝ) + (⌊y + 1 / 2⌋ : ℝ)) =
      (x - (⌊x + 1 / 2⌋ : ℝ)) + (y - (⌊y + 1 / 2⌋ : ℝ)) := by ring
  rw [hrew]
  exact abs_add_le _ _

theorem phaseDist_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) : phaseDist x = |x| := by
  apply le_antisymm
  · simpa using phaseDist_le_abs_sub_int x 0
  · unfold phaseDist
    set m : ℤ := ⌊x + 1 / 2⌋
    have h1 : (m : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
    have h2 : x + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
    have hx' := abs_le.mp hx
    have hm0 : 0 ≤ m := by
      have : (-1 : ℝ) < (m : ℝ) := by linarith
      have : (-1 : ℤ) < m := by exact_mod_cast this
      omega
    have hm1 : m ≤ 1 := by
      have : (m : ℝ) ≤ 1 := by linarith
      exact_mod_cast this
    have hcases : m = 0 ∨ m = 1 := by omega
    rcases hcases with hm | hm
    · rw [hm]; simp
    · rw [hm] at h1 ⊢
      have hxeq : x = 1 / 2 := by push_cast at h1; linarith
      rw [hxeq]
      norm_num

theorem phaseDist_eq_min_of_mem_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    phaseDist x = min x (1 - x) := by
  by_cases hx : x ≤ 1 / 2
  · have habs : |x| ≤ 1 / 2 := by rw [abs_of_nonneg h0]; exact hx
    rw [phaseDist_of_abs_le_half habs, abs_of_nonneg h0, min_eq_left (by linarith)]
  · push Not at hx
    have hsub : phaseDist x = phaseDist (x - 1) := by simpa using (phaseDist_sub_int x 1).symm
    have habs : |x - 1| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    rw [hsub, phaseDist_of_abs_le_half habs, abs_of_nonpos (by linarith), min_eq_right (by linarith)]
    ring

theorem phaseDist_mul_nat_le (k : ℕ) (x : ℝ) : phaseDist (k * x) ≤ k * phaseDist x := by
  induction k with
  | zero => simp [phaseDist_zero]
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul]
    exact (phaseDist_add_le _ _).trans (by linarith)

theorem norm_one_add_exp_two_pi_mul_I (x : ℝ) :
    ‖(1 : ℂ) + Complex.exp (2 * Real.pi * Complex.I * x)‖ =
      2 * Real.cos (Real.pi * phaseDist x) := by
  set m : ℤ := ⌊x + 1 / 2⌋
  set r : ℝ := x - (m : ℝ)
  have hr_abs : |r| = phaseDist x := rfl
  have hr_le : |r| ≤ 1 / 2 := phaseDist_le_half x
  have hexp_shift : Complex.exp (2 * Real.pi * Complex.I * x) =
      Complex.exp (2 * Real.pi * Complex.I * r) := by
    have hsplit : (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) =
        (2 : ℂ) * Real.pi * Complex.I * (r : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [r]; push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp_shift]
  have hfactor : (1 : ℂ) + Complex.exp (2 * Real.pi * Complex.I * r) =
      Complex.exp ((Real.pi * r : ℝ) * Complex.I) *
        ((2 * Real.cos (Real.pi * r) : ℝ) : ℂ) := by
    have h1 : Complex.exp ((Real.pi * r : ℝ) * Complex.I) *
        Complex.exp ((-(Real.pi * r) : ℝ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      have : ((Real.pi * r : ℝ) : ℂ) * Complex.I + ((-(Real.pi * r) : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast; ring
      rw [this, Complex.exp_zero]
    have h2 : Complex.exp ((Real.pi * r : ℝ) * Complex.I) *
        Complex.exp ((Real.pi * r : ℝ) * Complex.I) =
        Complex.exp (2 * Real.pi * Complex.I * r) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hcos : Complex.exp ((Real.pi * r : ℝ) * Complex.I) +
        Complex.exp ((-(Real.pi * r) : ℝ) * Complex.I) =
        ((2 * Real.cos (Real.pi * r) : ℝ) : ℂ) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
      push_cast; ring
    rw [← hcos, mul_add, h2, h1, add_comm]
  rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have hcos_eq : Real.cos (Real.pi * r) = Real.cos (Real.pi * |r|) := by
    rcases le_or_gt 0 r with hr | hr
    · rw [abs_of_nonneg hr]
    · rw [abs_of_neg hr, mul_neg, Real.cos_neg]
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi * |r|) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · have : 0 ≤ Real.pi * |r| := by positivity
      linarith [Real.pi_pos]
    · have : Real.pi * |r| ≤ Real.pi * (1 / 2) :=
        mul_le_mul_of_nonneg_left hr_le (le_of_lt Real.pi_pos)
      linarith
  rw [hcos_eq, Real.norm_eq_abs, abs_of_nonneg (by positivity), hr_abs]

theorem norm_one_add_exp_le_of_phaseDist_ge {x τ : ℝ} (hτ : 0 ≤ τ) (h : τ ≤ phaseDist x) :
    ‖(1 : ℂ) + Complex.exp (2 * Real.pi * Complex.I * x)‖ ≤ 2 * Real.cos (Real.pi * τ) := by
  rw [norm_one_add_exp_two_pi_mul_I]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 0 ≤ Real.pi * τ := by positivity
  have h2 : Real.pi * phaseDist x ≤ Real.pi := by
    have := phaseDist_le_half x
    nlinarith
  have h3 : Real.pi * τ ≤ Real.pi * phaseDist x :=
    mul_le_mul_of_nonneg_left h (le_of_lt hpi)
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi h1 h2 h3
  linarith

/-! ## 2. Complex additive characters, bias, disjoint pairs, and symmetrization -/

section Characters

variable {H : Type*} [AddCommGroup H]

theorem addChar_norm_eq_one [Finite H] (χ : AddChar H ℂ) (a : H) : ‖χ a‖ = 1 := by
  have hfin : IsOfFinAddOrder a := isOfFinAddOrder_of_finite a
  obtain ⟨n, hn_pos, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
  have hpow : (χ a) ^ n = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, hn, AddChar.map_zero_eq_one]
  have hnorm_pow : ‖χ a‖ ^ n = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hnn : 0 ≤ ‖χ a‖ := norm_nonneg _
  rcases lt_trichotomy ‖χ a‖ 1 with hlt | heq | hgt
  · have : ‖χ a‖ ^ n < 1 ^ n := pow_lt_pow_left₀ hlt hnn (Nat.ne_of_gt hn_pos)
    rw [one_pow] at this; linarith
  · exact heq
  · have : 1 ^ n < ‖χ a‖ ^ n := pow_lt_pow_left₀ hgt zero_le_one (Nat.ne_of_gt hn_pos)
    rw [one_pow] at this; linarith

theorem addChar_pair_norm [Finite H] (χ : AddChar H ℂ) (a g : H) :
    ‖χ a + χ (a + g)‖ = ‖(1 : ℂ) + χ g‖ := by
  rw [AddChar.map_add_eq_mul, show χ a + χ a * χ g = χ a * (1 + χ g) by ring,
    norm_mul, addChar_norm_eq_one χ a, one_mul]

/-- Character bias of `χ` on a finite subset `S ⊆ H`: `‖∑ x ∈ S, χ x‖ / |S|`. -/
noncomputable def charBias (χ : AddChar H ℂ) (S : Finset H) : ℝ :=
  ‖∑ x ∈ S, χ x‖ / (S.card : ℝ)

theorem charBias_nonneg (χ : AddChar H ℂ) (S : Finset H) : 0 ≤ charBias χ S := by
  unfold charBias; positivity

theorem charBias_univ_eq_zero [Fintype H] (χ : AddChar H ℂ) (hχ : χ ≠ 1) :
    charBias χ Finset.univ = 0 := by
  unfold charBias
  have h0 : χ ≠ 0 := hχ
  have hsum : ∑ x : H, χ x = 0 := by
    have h := AddChar.sum_eq_ite (ψ := χ)
    classical
    simpa [h0] using h
  simp [hsum]

theorem charBias_map_equiv {K : Type*} [AddCommGroup K]
    (e : H ≃+ K) (S : Finset H) (χ : AddChar K ℂ) :
    charBias χ (S.map e.toEquiv.toEmbedding) =
      charBias (χ.compAddMonoidHom e.toAddMonoidHom) S := by
  unfold charBias
  simp [Finset.sum_map, AddChar.compAddMonoidHom_apply]

/-- Symmetrization of a finite subset `U` of an abelian group: `U ∪ (-U)`. -/
def symmetrize [DecidableEq H] (U : Finset H) : Finset H :=
  U ∪ U.image (fun x => -x)

theorem mem_symmetrize_neg [DecidableEq H] (U : Finset H) (x : H) :
    -x ∈ symmetrize U ↔ x ∈ symmetrize U := by
  simp only [symmetrize, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨y, hy, hyx⟩)
    · right; exact ⟨-x, h, neg_neg x⟩
    · left; exact (neg_inj.mp hyx) ▸ hy
  · rintro (h | ⟨y, hy, hyx⟩)
    · right; exact ⟨x, h, rfl⟩
    · left; rw [← hyx, neg_neg]; exact hy

theorem card_le_card_symmetrize [DecidableEq H] (U : Finset H) :
    U.card ≤ (symmetrize U).card :=
  Finset.card_le_card Finset.subset_union_left

theorem card_symmetrize_le [DecidableEq H] (U : Finset H) :
    (symmetrize U).card ≤ 2 * U.card := by
  calc
    (symmetrize U).card ≤ U.card + (U.image (fun x => -x)).card := Finset.card_union_le _ _
    _ ≤ U.card + U.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * U.card := by ring

theorem symmetrize_nonempty [DecidableEq H] {U : Finset H} (hU : U.Nonempty) :
    (symmetrize U).Nonempty :=
  hU.mono Finset.subset_union_left

/-- Symmetrization step from `construction.md`: if `U` has character bias at most `1 - δ`
    with `δ ≥ 0`, then `S = U ∪ (-U)` is symmetric and has bias at most `1 - δ / 2`. -/
theorem charBias_symmetrize_le [DecidableEq H] [Finite H] (χ : AddChar H ℂ) (U : Finset H)
    (hU : U.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ) (hbias : charBias χ U ≤ 1 - δ) :
    charBias χ (symmetrize U) ≤ 1 - δ / 2 := by
  set S := symmetrize U
  have hUS : U ⊆ S := Finset.subset_union_left
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hSpos : (0 : ℝ) < (S.card : ℝ) :=
    lt_of_lt_of_le hUpos (Nat.cast_le.mpr (card_le_card_symmetrize U))
  have hUsum : ‖∑ x ∈ U, χ x‖ ≤ (1 - δ) * (U.card : ℝ) := by
    unfold charBias at hbias
    exact (div_le_iff₀ hUpos).mp hbias
  have hsplit : ∑ x ∈ S, χ x = (∑ x ∈ U, χ x) + (∑ x ∈ S \ U, χ x) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hUS]
  have hdiff_bound : ‖∑ x ∈ S \ U, χ x‖ ≤ ((S \ U).card : ℝ) := by
    calc
      ‖∑ x ∈ S \ U, χ x‖ ≤ ∑ x ∈ S \ U, ‖χ x‖ := norm_sum_le _ _
      _ = ∑ _x ∈ S \ U, (1 : ℝ) := Finset.sum_congr rfl (fun x _ => addChar_norm_eq_one χ x)
      _ = ((S \ U).card : ℝ) := by simp
  have hcard_split : ((S \ U).card : ℝ) + (U.card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hUS
  have hcard_two : (S.card : ℝ) ≤ 2 * (U.card : ℝ) := by
    exact_mod_cast card_symmetrize_le U
  have hSsum : ‖∑ x ∈ S, χ x‖ ≤ (1 - δ / 2) * (S.card : ℝ) := by
    calc
      ‖∑ x ∈ S, χ x‖ = ‖(∑ x ∈ U, χ x) + (∑ x ∈ S \ U, χ x)‖ := by rw [hsplit]
      _ ≤ ‖∑ x ∈ U, χ x‖ + ‖∑ x ∈ S \ U, χ x‖ := norm_add_le _ _
      _ ≤ (1 - δ) * (U.card : ℝ) + ((S \ U).card : ℝ) := add_le_add hUsum hdiff_bound
      _ = (S.card : ℝ) - δ * (U.card : ℝ) := by linarith
      _ ≤ (S.card : ℝ) - δ * ((S.card : ℝ) / 2) := by
        have : (S.card : ℝ) / 2 ≤ (U.card : ℝ) := by linarith
        nlinarith
      _ = (1 - δ / 2) * (S.card : ℝ) := by ring
  unfold charBias
  exact (div_le_iff₀ hSpos).mpr hSsum

/-- Disjoint pair-selection existence from `construction.md`: given `q` nonzero elements
    in a finite abelian group `H` of order `N > 4 * q`, there exist offsets `a : Fin q → H`
    such that all `2 * q` elements `a i` and `a i + g i` are pairwise distinct. -/
theorem exists_disjoint_pairs [DecidableEq H] [Fintype H]
    (q : ℕ) (g : Fin q → H) (hg : ∀ i, g i ≠ 0) (hN : 4 * q < Fintype.card H) :
    ∃ a : Fin q → H,
      (∀ i, a i ≠ a i + g i) ∧
      (∀ i j, i ≠ j → a i ≠ a j ∧ a i ≠ a j + g j ∧ a i + g i ≠ a j ∧ a i + g i ≠ a j + g j) := by
  induction q with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ q ih =>
    have hN' : 4 * q < Fintype.card H := by omega
    obtain ⟨a₀, hself₀, hdisj₀⟩ :=
      ih (fun i => g i.castSucc) (fun i => hg i.castSucc) hN'
    let used : Finset H :=
      (Finset.univ.image a₀) ∪ (Finset.univ.image (fun i : Fin q => a₀ i + g i.castSucc))
    let lastg := g (Fin.last q)
    let forbidden : Finset H := used ∪ used.image (fun y => y - lastg)
    have hused_card : used.card ≤ 2 * q := by
      calc
        used.card ≤ (Finset.univ.image a₀).card +
            (Finset.univ.image (fun i : Fin q => a₀ i + g i.castSucc)).card :=
          Finset.card_union_le _ _
        _ ≤ (Finset.univ : Finset (Fin q)).card + (Finset.univ : Finset (Fin q)).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * q := by simp; ring
    have hforb_card : forbidden.card ≤ 4 * q := by
      calc
        forbidden.card ≤ used.card + (used.image (fun y => y - lastg)).card :=
          Finset.card_union_le _ _
        _ ≤ used.card + used.card := Nat.add_le_add_left Finset.card_image_le _
        _ ≤ 2 * q + 2 * q := Nat.add_le_add hused_card hused_card
        _ = 4 * q := by ring
    have hlt : forbidden.card < (Finset.univ : Finset H).card := by
      rw [Finset.card_univ]; omega
    obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hx_not_used : x ∉ used := fun h => hx (Finset.mem_union_left _ h)
    have hxg_not_used : x + lastg ∉ used := by
      intro h
      apply hx
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨x + lastg, h, add_sub_cancel_right x lastg⟩
    let a : Fin (q + 1) → H := Fin.snoc a₀ x
    refine ⟨a, ?_, ?_⟩
    · intro i heq
      have : g i = 0 := by
        have h' := congrArg (fun z => z - a i) heq
        simp at h'
        exact h'.symm
      exact hg i this
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
        have hj1 : a₀ j' ∈ used :=
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, rfl⟩)
        have hj2 : a₀ j' + g j'.castSucc ∈ used :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, rfl⟩)
        simp only [a, Fin.snoc_last, Fin.snoc_castSucc]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h; exact hx_not_used (h ▸ hj1)
        · intro h; exact hx_not_used (h ▸ hj2)
        · intro h; exact hxg_not_used (h ▸ hj1)
        · intro h; exact hxg_not_used (h ▸ hj2)
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro _
          have hi1 : a₀ i' ∈ used :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, rfl⟩)
          have hi2 : a₀ i' + g i'.castSucc ∈ used :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, rfl⟩)
          simp only [a, Fin.snoc_last, Fin.snoc_castSucc]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro h; exact hx_not_used (h ▸ hi1)
          · intro h; exact hxg_not_used (h ▸ hi1)
          · intro h; exact hx_not_used (h ▸ hi2)
          · intro h; exact hxg_not_used (h ▸ hi2)
        · intro hij'
          have hne : i' ≠ j' := fun h => hij' (congrArg Fin.castSucc h)
          simp only [a, Fin.snoc_castSucc]
          exact hdisj₀ i' j' hne

/-- From a separating list of nonzero elements to a genuine symmetric subset (`construction.md`). -/
theorem exists_symmetric_set_of_separating_list [DecidableEq H] [Fintype H]
    (hN : 1 < Fintype.card H)
    (q : ℕ) (hq : 0 < q) (g : Fin q → H) (hg : ∀ i, g i ≠ 0)
    {σ c : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hsep : ∀ χ : AddChar H ℂ, χ ≠ 1 →
      σ * (q : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin q => ‖(1 : ℂ) + χ (g i)‖ ≤ 2 * c)).card : ℝ)) :
    ∃ S : Finset H,
      S.Nonempty ∧
      (∀ s ∈ S, -s ∈ S) ∧
      S.card ≤ 4 * q + 2 ∧
      ∀ χ : AddChar H ℂ, χ ≠ 1 → charBias χ S ≤ 1 - σ * (1 - c) / 2 := by
  by_cases hsmall : Fintype.card H ≤ 4 * q + 2
  · refine ⟨Finset.univ, ?_, fun _ _ => Finset.mem_univ _, by simpa using hsmall, ?_⟩
    · exact Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
    · intro χ hχ
      rw [charBias_univ_eq_zero χ hχ]
      nlinarith
  · push Not at hsmall
    obtain ⟨a, hself, hdisj⟩ := exists_disjoint_pairs q g hg (by omega)
    let pairFun : Fin q × Bool → H := fun p => if p.2 then a p.1 + g p.1 else a p.1
    have hpair_inj : Function.Injective pairFun := by
      rintro ⟨i, bi⟩ ⟨j, bj⟩ h
      by_cases hij : i = j
      · subst hij
        cases bi <;> cases bj
        · rfl
        · exact absurd h (hself i)
        · exact absurd h.symm (hself i)
        · rfl
      · have hd := hdisj i j hij
        cases bi <;> cases bj
        · exact absurd h hd.1
        · exact absurd h hd.2.1
        · exact absurd h hd.2.2.1
        · exact absurd h hd.2.2.2
    let U : Finset H := Finset.univ.map ⟨pairFun, hpair_inj⟩
    have hU_card : U.card = 2 * q := by
      simp [U, mul_comm]
    have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
    have hU_bias : ∀ χ : AddChar H ℂ, χ ≠ 1 → charBias χ U ≤ 1 - σ * (1 - c) := by
      intro χ hχ
      have hsum_eq : ∑ x ∈ U, χ x = ∑ i : Fin q, (χ (a i) + χ (a i + g i)) := by
        rw [Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk]
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro i _
        simp [pairFun, add_comm]
      have hnorm_le : ‖∑ x ∈ U, χ x‖ ≤ ∑ i : Fin q, ‖(1 : ℂ) + χ (g i)‖ := by
        rw [hsum_eq]
        calc
          ‖∑ i : Fin q, (χ (a i) + χ (a i + g i))‖ ≤
              ∑ i : Fin q, ‖χ (a i) + χ (a i + g i)‖ := norm_sum_le _ _
          _ = ∑ i : Fin q, ‖(1 : ℂ) + χ (g i)‖ :=
              Finset.sum_congr rfl (fun i _ => addChar_pair_norm χ (a i) (g i))
      set G : Finset (Fin q) := Finset.univ.filter (fun i : Fin q => ‖(1 : ℂ) + χ (g i)‖ ≤ 2 * c)
      have hsplit : ∑ i : Fin q, ‖(1 : ℂ) + χ (g i)‖ =
          (∑ i ∈ G, ‖(1 : ℂ) + χ (g i)‖) + (∑ i ∈ Finset.univ \ G, ‖(1 : ℂ) + χ (g i)‖) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ G)]
      have hG_bound : ∑ i ∈ G, ‖(1 : ℂ) + χ (g i)‖ ≤ (2 * c) * (G.card : ℝ) := by
        calc
          ∑ i ∈ G, ‖(1 : ℂ) + χ (g i)‖ ≤ ∑ _i ∈ G, (2 * c) :=
            Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
          _ = (2 * c) * (G.card : ℝ) := by simp [mul_comm]
      have hGc_bound : ∑ i ∈ Finset.univ \ G, ‖(1 : ℂ) + χ (g i)‖ ≤
          2 * ((Finset.univ \ G).card : ℝ) := by
        calc
          ∑ i ∈ Finset.univ \ G, ‖(1 : ℂ) + χ (g i)‖ ≤ ∑ _i ∈ Finset.univ \ G, (2 : ℝ) := by
            apply Finset.sum_le_sum
            intro i _
            calc
              ‖(1 : ℂ) + χ (g i)‖ ≤ ‖(1 : ℂ)‖ + ‖χ (g i)‖ := norm_add_le _ _
              _ = 2 := by rw [norm_one, addChar_norm_eq_one χ (g i)]; norm_num
          _ = 2 * ((Finset.univ \ G).card : ℝ) := by simp [mul_comm]
      have hcard_split : ((Finset.univ \ G).card : ℝ) + (G.card : ℝ) = (q : ℝ) := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ G)
        simpa using (congrArg (fun n : ℕ => (n : ℝ)) this)
      have hG_ge : σ * (q : ℝ) ≤ (G.card : ℝ) := hsep χ hχ
      have hUpos : (0 : ℝ) < (U.card : ℝ) := by rw [hU_card]; positivity
      have hUcardR : (U.card : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hU_card
      unfold charBias
      rw [div_le_iff₀ hUpos, hUcardR]
      have h1mc : 0 ≤ 1 - c := by linarith
      nlinarith
    refine ⟨symmetrize U, symmetrize_nonempty hU_ne, fun s hs => (mem_symmetrize_neg U s).mpr hs, ?_, ?_⟩
    · have hle := card_symmetrize_le U
      omega
    · intro χ hχ
      exact charBias_symmetrize_le χ U hU_ne (by nlinarith) (hU_bias χ hχ)

end Characters

/-! ## 3. List balancing and repetition (`construction.md`) -/

/-- Repeating the shorter of two positive-length lists `⌈b / a⌉` times gives each
    list at least `1/3` of the combined length (`construction.md`). -/
theorem list_balance_third {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    let r := (b + a - 1) / a
    b ≤ r * a ∧ r * a + b ≤ 3 * b ∧ r * a + b ≤ 3 * (r * a) := by
  dsimp only
  have hdiv : a * ((b + a - 1) / a) + (b + a - 1) % a = b + a - 1 :=
    Nat.div_add_mod (b + a - 1) a
  have hmod : (b + a - 1) % a < a := Nat.mod_lt _ ha
  have hcomm : a * ((b + a - 1) / a) = ((b + a - 1) / a) * a := Nat.mul_comm _ _
  have hge : b ≤ ((b + a - 1) / a) * a := by omega
  have hle : ((b + a - 1) / a) * a < b + a := by omega
  refine ⟨hge, ?_, ?_⟩ <;> omega

/-- Concatenate `r` copies of a list `L`. -/
def repeatList {α : Type*} (r : ℕ) (L : List α) : List α :=
  (List.replicate r L).flatten

theorem repeatList_length {α : Type*} (r : ℕ) (L : List α) :
    (repeatList r L).length = r * L.length := by
  induction r with
  | zero => simp [repeatList]
  | succ r ih =>
    simp only [repeatList, List.replicate_succ, List.flatten_cons, List.length_append]
    rw [show (List.replicate r L).flatten.length = r * L.length from ih]
    ring

theorem repeatList_countP {α : Type*} (p : α → Bool) (r : ℕ) (L : List α) :
    (repeatList r L).countP p = r * L.countP p := by
  induction r with
  | zero => simp [repeatList]
  | succ r ih =>
    simp only [repeatList, List.replicate_succ, List.flatten_cons, List.countP_append]
    rw [show (List.replicate r L).flatten.countP p = r * L.countP p from ih]
    ring

theorem mem_repeatList {α : Type*} {r : ℕ} {L : List α} {x : α} (hx : x ∈ repeatList r L) :
    x ∈ L := by
  induction r with
  | zero => simp [repeatList] at hx
  | succ r ih =>
    simp only [repeatList, List.replicate_succ, List.flatten_cons, List.mem_append] at hx
    rcases hx with h | h
    · exact h
    · exact ih h

/-- Balance two nonempty lists by repeating the shorter `⌈max/min⌉` times so each
    accounts for at least `1/3` of the combined length (`construction.md`). -/
def balanceTwoLists {α : Type*} (L₁ L₂ : List α) : List α :=
  if L₁.length ≤ L₂.length then
    repeatList ((L₂.length + L₁.length - 1) / L₁.length) L₁ ++ L₂
  else
    L₁ ++ repeatList ((L₁.length + L₂.length - 1) / L₂.length) L₂

theorem balanceTwoLists_length_pos {α : Type*} {L₁ L₂ : List α}
    (h₁ : 0 < L₁.length) (h₂ : 0 < L₂.length) :
    0 < (balanceTwoLists L₁ L₂).length := by
  unfold balanceTwoLists
  split_ifs <;> simp [repeatList_length] <;> omega

theorem balanceTwoLists_length_le {α : Type*} {L₁ L₂ : List α}
    (h₁ : 0 < L₁.length) (h₂ : 0 < L₂.length) :
    (balanceTwoLists L₁ L₂).length ≤ 3 * max L₁.length L₂.length := by
  unfold balanceTwoLists
  split_ifs with hle
  · rw [List.length_append, repeatList_length]
    have ⟨_, h3b, _⟩ := list_balance_third h₁ hle
    have hmax : max L₁.length L₂.length = L₂.length := max_eq_right hle
    omega
  · push Not at hle
    rw [List.length_append, repeatList_length]
    have ⟨_, h3b, _⟩ := list_balance_third h₂ (le_of_lt hle)
    have hmax : max L₁.length L₂.length = L₁.length := max_eq_left (le_of_lt hle)
    omega

theorem balanceTwoLists_countP_left {α : Type*} (p : α → Bool) {L₁ L₂ : List α}
    (h₁ : 0 < L₁.length) (h₂ : 0 < L₂.length) {c : ℝ}
    (hc : c * (L₁.length : ℝ) ≤ (L₁.countP p : ℝ)) :
    (c / 3) * ((balanceTwoLists L₁ L₂).length : ℝ) ≤ ((balanceTwoLists L₁ L₂).countP p : ℝ) := by
  unfold balanceTwoLists
  split_ifs with hle
  · have ⟨_, _, h3a⟩ := list_balance_third h₁ hle
    rw [List.length_append, repeatList_length, List.countP_append, repeatList_countP]
    push_cast
    set r : ℕ := (L₂.length + L₁.length - 1) / L₁.length
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hlen : ((r : ℝ) * (L₁.length : ℝ) + (L₂.length : ℝ)) ≤ 3 * ((r : ℝ) * (L₁.length : ℝ)) := by
      exact_mod_cast h3a
    have hcnt : c * ((r : ℝ) * (L₁.length : ℝ)) ≤ (r : ℝ) * (L₁.countP p : ℝ) := by
      calc
        c * ((r : ℝ) * (L₁.length : ℝ)) = (r : ℝ) * (c * (L₁.length : ℝ)) := by ring
        _ ≤ (r : ℝ) * (L₁.countP p : ℝ) := mul_le_mul_of_nonneg_left hc hr
    have h2 : (0 : ℝ) ≤ (L₂.countP p : ℝ) := Nat.cast_nonneg _
    by_cases hc0 : 0 ≤ c
    · nlinarith
    · have hpos : 0 ≤ (r : ℝ) * (L₁.length : ℝ) + (L₂.length : ℝ) := by positivity
      nlinarith
  · push Not at hle
    have ⟨_, h3b, _⟩ := list_balance_third h₂ (le_of_lt hle)
    rw [List.length_append, repeatList_length, List.countP_append, repeatList_countP]
    push_cast
    set r : ℕ := (L₁.length + L₂.length - 1) / L₂.length
    have hlen : (L₁.length : ℝ) + (r : ℝ) * (L₂.length : ℝ) ≤ 3 * (L₁.length : ℝ) := by
      have : L₁.length + r * L₂.length ≤ 3 * L₁.length := by
        simpa [r, Nat.add_comm] using h3b
      exact_mod_cast this
    have h2 : (0 : ℝ) ≤ (r : ℝ) * (L₂.countP p : ℝ) := by positivity
    by_cases hc0 : 0 ≤ c
    · nlinarith
    · have hpos : 0 ≤ (L₁.length : ℝ) + (r : ℝ) * (L₂.length : ℝ) := by positivity
      nlinarith

theorem balanceTwoLists_countP_right {α : Type*} (p : α → Bool) {L₁ L₂ : List α}
    (h₁ : 0 < L₁.length) (h₂ : 0 < L₂.length) {c : ℝ}
    (hc : c * (L₂.length : ℝ) ≤ (L₂.countP p : ℝ)) :
    (c / 3) * ((balanceTwoLists L₁ L₂).length : ℝ) ≤ ((balanceTwoLists L₁ L₂).countP p : ℝ) := by
  unfold balanceTwoLists
  split_ifs with hle
  · have ⟨_, h3b, _⟩ := list_balance_third h₁ hle
    rw [List.length_append, repeatList_length, List.countP_append, repeatList_countP]
    push_cast
    set r : ℕ := (L₂.length + L₁.length - 1) / L₁.length
    have hlen : (r : ℝ) * (L₁.length : ℝ) + (L₂.length : ℝ) ≤ 3 * (L₂.length : ℝ) := by
      exact_mod_cast h3b
    have h1 : (0 : ℝ) ≤ (r : ℝ) * (L₁.countP p : ℝ) := by positivity
    by_cases hc0 : 0 ≤ c
    · nlinarith
    · have hpos : 0 ≤ (r : ℝ) * (L₁.length : ℝ) + (L₂.length : ℝ) := by positivity
      nlinarith
  · push Not at hle
    have ⟨_, _, h3a⟩ := list_balance_third h₂ (le_of_lt hle)
    rw [List.length_append, repeatList_length, List.countP_append, repeatList_countP]
    push_cast
    set r : ℕ := (L₁.length + L₂.length - 1) / L₂.length
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hlen : (L₁.length : ℝ) + (r : ℝ) * (L₂.length : ℝ) ≤ 3 * ((r : ℝ) * (L₂.length : ℝ)) := by
      have : L₁.length + r * L₂.length ≤ 3 * (r * L₂.length) := by
        simpa [r, Nat.add_comm] using h3a
      exact_mod_cast this
    have hcnt : c * ((r : ℝ) * (L₂.length : ℝ)) ≤ (r : ℝ) * (L₂.countP p : ℝ) := by
      calc
        c * ((r : ℝ) * (L₂.length : ℝ)) = (r : ℝ) * (c * (L₂.length : ℝ)) := by ring
        _ ≤ (r : ℝ) * (L₂.countP p : ℝ) := mul_le_mul_of_nonneg_left hc hr
    have h1 : (0 : ℝ) ≤ (L₁.countP p : ℝ) := Nat.cast_nonneg _
    by_cases hc0 : 0 ≤ c
    · nlinarith
    · have hpos : 0 ≤ (L₁.length : ℝ) + (r : ℝ) * (L₂.length : ℝ) := by positivity
      nlinarith

/-! ## 4. Abstract greedy dyadic potential lemma (`construction.md`) -/

/-- Greedy selection minimizing the dyadic potential `∑ y ∈ Y, 2 ^ (-g_y)`: if every test
    `y ∈ Y` succeeds on at least a `1 / a` fraction of `X`, then after `M` steps there exists
    a list `L` of length `M` of elements of `X` with potential at most
    `|Y| * (1 - 1 / (2 * a)) ^ M`. -/
theorem exists_greedy_potential_list {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (hX : X.Nonempty) (Y : Finset β)
    (good : α → β → Bool) {a : ℝ} (ha : 1 ≤ a)
    (hgood : ∀ y ∈ Y, (X.card : ℝ) ≤ a * ((X.filter (fun x => good x y)).card : ℝ)) :
    ∀ M : ℕ, ∃ L : List α, L.length = M ∧ (∀ x ∈ L, x ∈ X) ∧
      ∑ y ∈ Y, ((1 / 2 : ℝ) ^ (L.countP (fun x => good x y))) ≤
        (Y.card : ℝ) * (1 - 1 / (2 * a)) ^ M := by
  have ha_pos : 0 < a := by linarith
  intro M
  induction M with
  | zero =>
    refine ⟨[], rfl, ?_, ?_⟩
    · intro _ h; cases h
    · simp
  | succ M ih =>
    obtain ⟨L, hLlen, hLmem, hLpot⟩ := ih
    let w : β → ℝ := fun y => (1 / 2 : ℝ) ^ (L.countP (fun x => good x y))
    let stepPot : α → ℝ := fun x =>
      ∑ y ∈ Y, if good x y then w y / 2 else w y
    have hsum : ∑ x ∈ X, stepPot x ≤ (X.card : ℝ) * (1 - 1 / (2 * a)) * ∑ y ∈ Y, w y := by
      have hswap : ∑ x ∈ X, stepPot x =
          ∑ y ∈ Y, ∑ x ∈ X, (if good x y then w y / 2 else w y) :=
        Finset.sum_comm
      rw [hswap]
      have hinner : ∀ y ∈ Y,
          ∑ x ∈ X, (if good x y then w y / 2 else w y) ≤
            (X.card : ℝ) * (1 - 1 / (2 * a)) * w y := by
        intro y hy
        have hrew : ∑ x ∈ X, (if good x y then w y / 2 else w y) =
            ∑ x ∈ X, (w y - if good x y then w y / 2 else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          cases good x y
          · simp
          · simp; ring
        rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have hfilt : ∑ x ∈ X, (if good x y then w y / 2 else (0 : ℝ)) =
            ((X.filter (fun x => good x y)).card : ℝ) * (w y / 2) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hfilt]
        have hgy := hgood y hy
        have hdiv : (X.card : ℝ) / a ≤ ((X.filter (fun x => good x y)).card : ℝ) :=
          (div_le_iff₀ ha_pos).mpr (by linarith)
        have hwy : 0 ≤ w y / 2 := by dsimp [w]; positivity
        have hmul := mul_le_mul_of_nonneg_right hdiv hwy
        have halg : (X.card : ℝ) * w y - (X.card : ℝ) / a * (w y / 2) =
            (X.card : ℝ) * (1 - 1 / (2 * a)) * w y := by
          field_simp
        linarith
      calc
        ∑ y ∈ Y, ∑ x ∈ X, (if good x y then w y / 2 else w y) ≤
            ∑ y ∈ Y, (X.card : ℝ) * (1 - 1 / (2 * a)) * w y := Finset.sum_le_sum hinner
        _ = (X.card : ℝ) * (1 - 1 / (2 * a)) * ∑ y ∈ Y, w y := by
            rw [Finset.mul_sum]
    have hXpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hX.card_pos
    have hex : ∃ x ∈ X, stepPot x ≤ (1 - 1 / (2 * a)) * ∑ y ∈ Y, w y := by
      by_contra hnone
      push Not at hnone
      have hgt : ∑ x ∈ X, (1 - 1 / (2 * a)) * ∑ y ∈ Y, w y < ∑ x ∈ X, stepPot x :=
        Finset.sum_lt_sum_of_nonempty hX hnone
      rw [Finset.sum_const, nsmul_eq_mul] at hgt
      linarith
    obtain ⟨x₀, hx₀, hstep⟩ := hex
    refine ⟨x₀ :: L, by simp [hLlen], ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hx₀
      · exact hLmem x hx
    · have hpot_eq :
          ∑ y ∈ Y, ((1 / 2 : ℝ) ^ ((x₀ :: L).countP (fun x => good x y))) = stepPot x₀ := by
        apply Finset.sum_congr rfl
        intro y _
        simp only [List.countP_cons, w]
        cases good x₀ y <;> simp [pow_succ, div_eq_mul_inv]
      rw [hpot_eq]
      have hfac_nn : 0 ≤ 1 - 1 / (2 * a) := by
        have : 1 / (2 * a) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        linarith
      calc
        stepPot x₀ ≤ (1 - 1 / (2 * a)) * ∑ y ∈ Y, w y := hstep
        _ ≤ (1 - 1 / (2 * a)) * ((Y.card : ℝ) * (1 - 1 / (2 * a)) ^ M) :=
          mul_le_mul_of_nonneg_left hLpot hfac_nn
        _ = (Y.card : ℝ) * (1 - 1 / (2 * a)) ^ (M + 1) := by rw [pow_succ]; ring

end JalanMoshkovitz

