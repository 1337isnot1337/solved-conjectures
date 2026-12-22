import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Bounds used in the Jalan–Moshkovitz abelian bias problem

These lemmas treat phase distance, disjoint pairs, symmetrization, the crowded
fraction, schedule size, walk polynomials and list balancing. They do not
construct the full family of sets.
-/

namespace JalanMoshkovitzBias

open scoped BigOperators

/-! ## 1. Phase distance to the nearest integer (`construction.md`) -/

/-- Distance from a real number (measured in turns) to the nearest integer. -/
noncomputable def phaseDist (x : ℝ) : ℝ :=
  |x - (⌊x + 1 / 2⌋ : ℤ)|

theorem phaseDist_nonneg (x : ℝ) : 0 ≤ phaseDist x :=
  abs_nonneg _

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

theorem phaseDist_add_le (x y : ℝ) : phaseDist (x + y) ≤ phaseDist x + phaseDist y := by
  have h := phaseDist_le_abs_sub_int (x + y) (⌊x + 1 / 2⌋ + ⌊y + 1 / 2⌋)
  refine h.trans ?_
  push_cast
  have hrew : x + y - ((⌊x + 1 / 2⌋ : ℝ) + (⌊y + 1 / 2⌋ : ℝ)) =
      (x - (⌊x + 1 / 2⌋ : ℝ)) + (y - (⌊y + 1 / 2⌋ : ℝ)) := by ring
  rw [hrew]
  exact abs_add_le _ _

/-! ## 2. Unitary characters, bias, disjoint pairs and symmetrization (`construction.md`) -/

/-- A unitary additive character of an additive abelian group `H`. -/
structure UnitaryChar (H : Type*) [AddCommGroup H] where
  toFun : H → ℂ
  map_zero' : toFun 0 = 1
  map_add' : ∀ a b, toFun (a + b) = toFun a * toFun b
  norm_eq_one' : ∀ a, ‖toFun a‖ = 1

namespace UnitaryChar

variable {H : Type*} [AddCommGroup H]

instance : CoeFun (UnitaryChar H) (fun _ => H → ℂ) := ⟨UnitaryChar.toFun⟩

theorem map_zero (χ : UnitaryChar H) : χ 0 = 1 := χ.map_zero'
theorem map_add (χ : UnitaryChar H) (a b : H) : χ (a + b) = χ a * χ b := χ.map_add' a b
theorem norm_eq_one (χ : UnitaryChar H) (a : H) : ‖χ a‖ = 1 := χ.norm_eq_one' a

theorem pair_norm (χ : UnitaryChar H) (a g : H) :
    ‖χ a + χ (a + g)‖ = ‖(1 : ℂ) + χ g‖ := by
  rw [χ.map_add, show χ a + χ a * χ g = χ a * (1 + χ g) by ring, norm_mul, χ.norm_eq_one, one_mul]

/-- Bias of a character `χ` on a finite set `S`: `‖(∑ x ∈ S, χ x)‖ / |S|`. -/
noncomputable def setBias (χ : UnitaryChar H) (S : Finset H) : ℝ :=
  ‖∑ x ∈ S, χ x‖ / (S.card : ℝ)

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

/-- Symmetrization step from `construction.md`: if `U` has character bias at most `1 - δ`
    with `δ ≥ 0`, then `S = U ∪ (-U)` is symmetric and has bias at most `1 - δ / 2`. -/
theorem setBias_symmetrize_le [DecidableEq H] (χ : UnitaryChar H) (U : Finset H)
    (hU : U.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbias : setBias χ U ≤ 1 - δ) :
    setBias χ (symmetrize U) ≤ 1 - δ / 2 := by
  set S := symmetrize U
  have hUS : U ⊆ S := Finset.subset_union_left
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hSpos : (0 : ℝ) < (S.card : ℝ) :=
    lt_of_lt_of_le hUpos (Nat.cast_le.mpr (card_le_card_symmetrize U))
  have hUsum : ‖∑ x ∈ U, χ x‖ ≤ (1 - δ) * (U.card : ℝ) := by
    unfold setBias at hbias
    exact (div_le_iff₀ hUpos).mp hbias
  have hsplit : ∑ x ∈ S, χ x = (∑ x ∈ U, χ x) + (∑ x ∈ S \ U, χ x) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hUS]
  have hdiff_bound : ‖∑ x ∈ S \ U, χ x‖ ≤ ((S \ U).card : ℝ) := by
    calc
      ‖∑ x ∈ S \ U, χ x‖ ≤ ∑ x ∈ S \ U, ‖χ x‖ := norm_sum_le _ _
      _ = ∑ _x ∈ S \ U, (1 : ℝ) := Finset.sum_congr rfl (fun x _ => χ.norm_eq_one x)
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
  unfold setBias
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

end UnitaryChar

/-! ## 3. Lossless expander second-moment inequality (`lossless.md`) -/

/-- Core quadratic / Cauchy–Schwarz crowded-incidence bound from `lossless.md`:
    if `v ^ 2 ≤ u * (v / k + f ^ 2 + lam * f)` with `f ≤ u / mu` and `u ≤ alpha`,
    then `v / u ≤ 1 / k + √(alpha / mu ^ 2 + lam / mu)`. -/
theorem lossless_crowded_fraction_le
    {u v f k mu alpha lam : ℝ}
    (hu : 0 < u) (hf : 0 ≤ f) (hk : 0 < k) (hmu : 0 < mu)
    (hlam : 0 ≤ lam) (hfu : f ≤ u / mu) (hualpha : u ≤ alpha)
    (hcs : v ^ 2 ≤ u * (v / k + f ^ 2 + lam * f)) :
    v / u ≤ 1 / k + Real.sqrt (alpha / mu ^ 2 + lam / mu) := by
  set x := v / u
  set B := alpha / mu ^ 2 + lam / mu
  have hB : 0 ≤ B := by
    have halpha : 0 ≤ alpha := le_trans (le_of_lt hu) hualpha
    positivity
  have hfx : f ^ 2 + lam * f ≤ u * B := by
    have h1 : f ^ 2 ≤ (u / mu) ^ 2 := by nlinarith
    have h2 : (u / mu) ^ 2 ≤ u * (alpha / mu ^ 2) := by
      have : (u / mu) ^ 2 = u * (u / mu ^ 2) := by field_simp
      rw [this]
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hu)
      exact div_le_div_of_nonneg_right hualpha (sq_nonneg mu)
    have h3 : lam * f ≤ u * (lam / mu) := by
      have : lam * (u / mu) = u * (lam / mu) := by ring
      calc
        lam * f ≤ lam * (u / mu) := mul_le_mul_of_nonneg_left hfu hlam
        _ = u * (lam / mu) := this
    have : u * (alpha / mu ^ 2) + u * (lam / mu) = u * B := by ring
    linarith
  have hquad : x ^ 2 ≤ x / k + B := by
    have h1 : v ^ 2 ≤ u * (v / k + u * B) := by
      calc
        v ^ 2 ≤ u * (v / k + f ^ 2 + lam * f) := hcs
        _ ≤ u * (v / k + u * B) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hu)
          linarith
    have h2 : (v / u) ^ 2 = v ^ 2 / u ^ 2 := by ring
    have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
    rw [show x = v / u from rfl, h2, div_le_iff₀ hu2]
    have h3 : (v / u / k + B) * u ^ 2 = u * (v / k + u * B) := by field_simp
    linarith
  have hsq : (x - 1 / (2 * k)) ^ 2 ≤ (1 / (2 * k) + Real.sqrt B) ^ 2 := by
    have hsqrt : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
    have hnn : 0 ≤ Real.sqrt B := Real.sqrt_nonneg B
    have hcross : 0 ≤ Real.sqrt B / k := div_nonneg hnn (le_of_lt hk)
    have hexp1 : (x - 1 / (2 * k)) ^ 2 = x ^ 2 - x / k + 1 / (4 * k ^ 2) := by
      field_simp; ring
    have hexp2 : (1 / (2 * k) + Real.sqrt B) ^ 2 =
        1 / (4 * k ^ 2) + Real.sqrt B / k + Real.sqrt B ^ 2 := by
      field_simp; ring
    linarith
  have hpos_rhs : 0 ≤ 1 / (2 * k) + Real.sqrt B := by positivity
  have habs : x - 1 / (2 * k) ≤ 1 / (2 * k) + Real.sqrt B := by
    nlinarith [sq_nonneg ((1 / (2 * k) + Real.sqrt B) - (x - 1 / (2 * k)))]
  have hx_le : x ≤ 1 / k + Real.sqrt B := by
    have : 1 / (2 * k) + 1 / (2 * k) = 1 / k := by field_simp; ring
    linarith
  exact hx_le

/-- Two-stage lossless bound from `lossless.md`: `(1 - η/2)^2 ≥ 1 - η`. -/
theorem lossless_two_stage_factor (η : ℝ) : 1 - η ≤ (1 - η / 2) ^ 2 := by
  nlinarith [sq_nonneg (η / 2)]

/-! ## 4. Double conflict-free register schedule (`amplification.md`) -/

/-- Recursive register schedule from `amplification.md`:
    `schedule 0 = []`, `schedule (j + 1) = schedule j ++ [2*j + 1, 2*j + 2] ++ schedule j`. -/
def regSchedule : ℕ → List ℕ
  | 0 => []
  | j + 1 => regSchedule j ++ [2 * j + 1, 2 * j + 2] ++ regSchedule j

theorem regSchedule_length (j : ℕ) : (regSchedule j).length = 2 * (2 ^ j - 1) := by
  induction j with
  | zero => simp [regSchedule]
  | succ j ih =>
    simp only [regSchedule, List.length_append, List.length_cons, List.length_nil, ih]
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    omega

theorem regSchedule_mem_le (j x : ℕ) (hx : x ∈ regSchedule j) : 1 ≤ x ∧ x ≤ 2 * j := by
  induction j with
  | zero => simp [regSchedule] at hx
  | succ j ih =>
    simp only [regSchedule, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (h | (rfl | rfl)) | h
    · have ⟨h1, h2⟩ := ih h; omega
    · omega
    · omega
    · have ⟨h1, h2⟩ := ih h; omega

/-- A list contains two adjacent elements each occurring exactly once. -/
def HasUniqueAdjPair (w : List ℕ) : Prop :=
  ∃ i : ℕ, ∃ hi : i + 1 < w.length,
    w.count (w[i]'(Nat.lt_of_succ_lt hi)) = 1 ∧
    w.count (w[i + 1]'hi) = 1

theorem hasUniqueAdjPair_of_length_two {a b : ℕ} (hab : a ≠ b) :
    HasUniqueAdjPair [a, b] := by
  refine ⟨0, by simp, ?_, ?_⟩ <;> simp [hab, Ne.symm hab]

/-! ## 5. Nonbacktracking walk polynomials `B_j(x)` (`registers.md`) -/

/-- Nonbacktracking walk polynomial sequence `B_0 = 1`, `B_1 = x`,
    `B_{j+2}(x) = x B_{j+1}(x) - p B_j(x)` from `registers.md`. -/
def walkPoly (p : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | j + 2, x => x * walkPoly p (j + 1) x - p * walkPoly p j x

/-- Closed-form geometric-sum identity for `walkPoly p j (z + p / z)`. -/
theorem walkPoly_sum_formula (p z : ℝ) (hz : z ≠ 0) (j : ℕ) :
    walkPoly p j (z + p / z) = ∑ a ∈ Finset.range (j + 1), z ^ (j - a) * (p / z) ^ a := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => simp [walkPoly]
    | 1 => simp [walkPoly, Finset.sum_range_succ]
    | j + 2 =>
      rw [walkPoly, ih (j + 1) (by omega), ih j (by omega)]
      have hsplit :
          ∑ a ∈ Finset.range (j + 3), z ^ (j + 2 - a) * (p / z) ^ a =
          z ^ (j + 2) + ∑ a ∈ Finset.range (j + 2), z ^ (j + 1 - a) * (p / z) ^ (a + 1) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, pow_zero, mul_one, Nat.succ_sub_succ_eq_sub]
        ring
      have hterm1 :
          z * ∑ a ∈ Finset.range (j + 2), z ^ (j + 1 - a) * (p / z) ^ a =
          z ^ (j + 2) +
            p * ∑ a ∈ Finset.range (j + 1), z ^ (j - a) * (p / z) ^ a := by
        rw [Finset.mul_sum, Finset.sum_range_succ', Finset.mul_sum]
        simp only [Nat.sub_zero, pow_zero, mul_one, Nat.succ_sub_succ_eq_sub]
        have h0 : z * z ^ (j + 1) = z ^ (j + 2) := by ring
        rw [h0, add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        rw [pow_succ]
        field_simp
      have hterm2 :
          (p / z) * ∑ a ∈ Finset.range (j + 2), z ^ (j + 1 - a) * (p / z) ^ a =
          ∑ a ∈ Finset.range (j + 2), z ^ (j + 1 - a) * (p / z) ^ (a + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      have hdist :
          (z + p / z) * ∑ a ∈ Finset.range (j + 2), z ^ (j + 1 - a) * (p / z) ^ a =
          z * (∑ a ∈ Finset.range (j + 2), z ^ (j + 1 - a) * (p / z) ^ a) +
          (p / z) * (∑ a ∈ Finset.range (j + 2), z ^ (j + 1 - a) * (p / z) ^ a) := by
        ring
      rw [hdist, hterm1, hterm2, hsplit]
      ring

/-- Even-index positivity/growth lower bound from `registers.md`:
    for `p ≥ 0` and `z > 0`, `walkPoly p j (z + p / z) ≥ z ^ j`. -/
theorem walkPoly_ge_pow_of_pos {p z : ℝ} (hp : 0 ≤ p) (hz : 0 < z) (j : ℕ) :
    z ^ j ≤ walkPoly p j (z + p / z) := by
  rw [walkPoly_sum_formula p z (ne_of_gt hz) j]
  have hmem : (0 : ℕ) ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.succ_pos j)
  have hnonneg : ∀ a ∈ Finset.range (j + 1), 0 ≤ z ^ (j - a) * (p / z) ^ a := by
    intro a _
    positivity
  have hle := Finset.single_le_sum hnonneg hmem
  simpa using hle

/-- Symmetry of `walkPoly` under negation: `walkPoly p j (-x) = (-1)^j * walkPoly p j x`. -/
theorem walkPoly_neg (p x : ℝ) (j : ℕ) :
    walkPoly p j (-x) = (-1 : ℝ) ^ j * walkPoly p j x := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => simp [walkPoly]
    | 1 => simp [walkPoly]
    | j + 2 =>
      rw [walkPoly, walkPoly, ih (j + 1) (by omega), ih j (by omega)]
      ring

/-- For `|x| > 2 √p` (`p ≥ 0`), putting `z = (|x| + √(x^2 - 4p)) / 2`, we have `z + p / z = |x|`
    and `walkPoly p (2 * m) x ≥ z ^ (2 * m)` (exact lower bound of `registers.md`). -/
theorem walkPoly_even_ge_z_pow {p x : ℝ} (hp : 0 ≤ p) (hx : 4 * p < x ^ 2) (m : ℕ) :
    ((|x| + Real.sqrt (x ^ 2 - 4 * p)) / 2) ^ (2 * m) ≤ walkPoly p (2 * m) x := by
  set s := Real.sqrt (x ^ 2 - 4 * p)
  set z := (|x| + s) / 2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hz_pos : 0 < z := by
    exact div_pos (add_pos_of_nonneg_of_pos (abs_nonneg x) hs_pos) (by norm_num)
  have hs_sq : s ^ 2 = x ^ 2 - 4 * p := Real.sq_sqrt (by linarith)
  have habs_sq : |x| ^ 2 = x ^ 2 := sq_abs x
  have hz_sum : z + p / z = |x| := by
    have hz_ne : z ≠ 0 := ne_of_gt hz_pos
    field_simp
    have hcalc : z ^ 2 + p = |x| * z := by
      dsimp [z]
      nlinarith [hs_sq, habs_sq]
    linarith
  have hge_abs : z ^ (2 * m) ≤ walkPoly p (2 * m) |x| := by
    rw [← hz_sum]
    exact walkPoly_ge_pow_of_pos hp hz_pos (2 * m)
  rcases le_or_gt 0 x with hx0 | hx0
  · rwa [abs_of_nonneg hx0] at hge_abs
  · rw [abs_of_neg hx0, walkPoly_neg] at hge_abs
    have heven : (-1 : ℝ) ^ (2 * m) = 1 := by
      rw [pow_mul]; norm_num
    rw [heven, one_mul] at hge_abs
    exact hge_abs

/-! ## 6. List balancing inequality (`construction.md`) -/

/-- Repeating the shorter of two positive-length lists `⌈b / a⌉` times gives each
    list at least `1/3` of the combined length (`construction.md`). -/
theorem list_balance_third {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    let r := (b + a - 1) / a
    b ≤ r * a ∧ r * a + b ≤ 3 * b ∧ r * a + b ≤ 3 * (r * a) := by
  dsimp only
  set r := (b + a - 1) / a
  have hge : b ≤ r * a := by
    have hdiv := Nat.div_add_mod (b + a - 1) a
    have hmod : (b + a - 1) % a < a := Nat.mod_lt _ ha
    change a * r + _ = _ at hdiv
    rw [Nat.mul_comm a r] at hdiv
    omega
  have hle : r * a < b + a := by
    have hdiv := Nat.div_add_mod (b + a - 1) a
    change a * r + _ = _ at hdiv
    rw [Nat.mul_comm a r] at hdiv
    omega
  refine ⟨hge, ?_, ?_⟩ <;> omega

end JalanMoshkovitzBias
