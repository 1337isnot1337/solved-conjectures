import Conjectures.ErdosRogersStarNumber.Cells
import Conjectures.ErdosRogersStarNumber.Prism
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# A tiling of six-dimensional space with star number at most 123

The sites are pairs of points of the A15 structure `E ∪ O` in `ℤ³`, given by residues modulo four.
The squared distance is perturbed by `ε (h₁(u) - t·x) (h₂(v) - t·y)`.
-/

open Set Metric Topology Pointwise Filter

namespace ErdosRogersStarNumber

namespace Six

/-- integer points -/
abbrev Pt := ℤ × ℤ × ℤ

/-- The residues `(0,0,0)` and `(2,2,2)` modulo four. -/
def isE (u : Pt) : Bool :=
  (u.1 % 4 == 0 && u.2.1 % 4 == 0 && u.2.2 % 4 == 0) ||
  (u.1 % 4 == 2 && u.2.1 % 4 == 2 && u.2.2 % 4 == 2)

/-- The residues `(±1,2,0)`, `(0,±1,2)` and `(2,0,±1)` modulo four. -/
def isO (u : Pt) : Bool :=
  (u.1 % 2 == 1 && u.2.1 % 4 == 2 && u.2.2 % 4 == 0) ||
  (u.1 % 4 == 0 && u.2.1 % 2 == 1 && u.2.2 % 4 == 2) ||
  (u.1 % 4 == 2 && u.2.1 % 4 == 0 && u.2.2 % 2 == 1)

/-- The A15 structure. -/
def isA (u : Pt) : Bool := isE u || isO u

/-- The residue vector. -/
def red (u : Pt) : Pt := (u.1 % 4, u.2.1 % 4, u.2.2 % 4)

theorem isE_red_add (u w : Pt) : isE (red u + w) = isE (u + w) := by
  simp only [isE, red, Prod.fst_add, Prod.snd_add, Int.emod_add_emod]

theorem isO_red_add (u w : Pt) : isO (red u + w) = isO (u + w) := by
  have h : ∀ a b : ℤ, (a % 4 + b) % 2 = (a + b) % 2 := by omega
  simp only [isO, red, Prod.fst_add, Prod.snd_add, Int.emod_add_emod, h]

theorem isA_red_add (u w : Pt) : isA (red u + w) = isA (u + w) := by
  rw [isA, isA, isE_red_add, isO_red_add]

theorem isE_red (u : Pt) : isE (red u) = isE u := by simpa using isE_red_add u 0

theorem isA_red (u : Pt) : isA (red u) = isA u := by simpa using isA_red_add u 0

/-- All residue vectors. -/
def residues : Finset Pt := Finset.Ico 0 4 ×ˢ Finset.Ico 0 4 ×ˢ Finset.Ico 0 4

theorem red_mem (u : Pt) : red u ∈ residues := by
  simp only [residues, red, Finset.mem_product, Finset.mem_Ico]
  omega

/-- The box that contains all steps. -/
def box : Finset Pt := Finset.Icc (-3) 3 ×ˢ Finset.Icc (-3) 3 ×ˢ Finset.Icc (-3) 3

/-- Squared length. -/
def sq (w : Pt) : ℤ := w.1 * w.1 + w.2.1 * w.2.1 + w.2.2 * w.2.2

theorem mem_box {w : Pt} (h : sq w ≤ 12) : w ∈ box := by
  simp only [box, sq, Finset.mem_product, Finset.mem_Icc] at *
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    nlinarith [mul_self_nonneg w.1, mul_self_nonneg w.2.1, mul_self_nonneg w.2.2]

/-- The linear form `(8, 2, 1)`. -/
def tdot (w : Pt) : ℤ := 8 * w.1 + 2 * w.2.1 + w.2.2

/-- The change of height along a step `w` from `u`, if points of `E` are raised by `c`. -/
def dh (c : ℤ) (u w : Pt) : ℤ :=
  tdot w + (if isE (u + w) then c else 0) - (if isE u then c else 0)

/-- The steps inside the A15 structure with squared length below twelve. -/
def steps (u : Pt) : Finset Pt := box.filter fun w => isA (u + w) && decide (sq w < 12)

theorem steps_red (u : Pt) : steps (red u) = steps u := by
  simp only [steps, isA_red_add]

theorem dh_red (c : ℤ) (u : Pt) : dh c (red u) = dh c u := by
  ext w; simp only [dh, isE_red_add, isE_red]

/-- The numbers of steps, of rising steps and of falling steps. -/
def stats (c : ℤ) (u : Pt) : ℕ × ℕ × ℕ :=
  ((steps u).card, ((steps u).filter fun w => 0 < dh c u w).card,
    ((steps u).filter fun w => dh c u w < 0).card)

set_option maxRecDepth 100000 in
/-- The counts for the first block. -/
theorem stats_one : ∀ u ∈ residues, isA u → stats 20 u = (13, 0, 12) ∨ stats 20 u = (15, 9, 5) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The counts for the second block. -/
theorem stats_two : ∀ u ∈ residues, isA u → stats 8 u = (13, 3, 9) ∨ stats 8 u = (15, 8, 6) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Every unit cube has a vertex in the A15 structure. -/
theorem cover_decide : ∀ u ∈ residues,
    ∃ d ∈ (Finset.Icc 0 1 ×ˢ Finset.Icc 0 1 ×ˢ Finset.Icc 0 1 : Finset Pt), isA (u + d) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The midpoint of two sites at squared distance twelve has a closer site. -/
theorem closer_decide : ∀ u ∈ residues, isA u → ∀ w ∈ box, sq w = 12 → isA (u + w) →
    ∃ s ∈ box, isA (u + s) ∧ sq (s + s - w) < 12 := by
  decide +kernel

/-- At most 123 pairs of steps do not change the two heights in the same direction. -/
theorem pairs_le {u v : Pt} (hu : isA u) (hv : isA v) :
    ((steps u ×ˢ steps v).filter fun w => dh 20 u w.1 * dh 8 v w.2 ≤ 0).card ≤ 123 := by
  have h1 := stats_one (red u) (red_mem u) (by rwa [isA_red])
  have h2 := stats_two (red v) (red_mem v) (by rwa [isA_red])
  simp only [stats, steps_red, dh_red, Prod.mk.injEq] at h1 h2
  set P := (steps u).filter fun w => 0 < dh 20 u w
  set N := (steps u).filter fun w => dh 20 u w < 0
  set P' := (steps v).filter fun w => 0 < dh 8 v w
  set N' := (steps v).filter fun w => dh 8 v w < 0
  have hd1 : Disjoint (P ×ˢ P') (N ×ˢ N') := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [P, N, P', N', Finset.mem_product, Finset.mem_filter] at hw hw'
    omega
  have hd2 : Disjoint ((steps u ×ˢ steps v).filter fun w => dh 20 u w.1 * dh 8 v w.2 ≤ 0)
      (P ×ˢ P' ∪ N ×ˢ N') := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [P, N, P', N', Finset.mem_product, Finset.mem_filter, Finset.mem_union] at hw hw'
    rcases hw' with hw' | hw'
    · exact hw.2.not_gt (mul_pos hw'.1.2 hw'.2.2)
    · exact hw.2.not_gt (mul_pos_of_neg_of_neg hw'.1.2 hw'.2.2)
  have hsub : ((steps u ×ˢ steps v).filter fun w => dh 20 u w.1 * dh 8 v w.2 ≤ 0) ∪
      (P ×ˢ P' ∪ N ×ˢ N') ⊆ steps u ×ˢ steps v := by
    refine Finset.union_subset (Finset.filter_subset _ _) (Finset.union_subset ?_ ?_) <;>
      exact Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, Finset.card_product,
    Finset.card_product, Finset.card_product] at hc
  rcases h1 with ⟨h1, h3, h4⟩ | ⟨h1, h3, h4⟩ <;> rcases h2 with ⟨h2, h5, h6⟩ | ⟨h2, h5, h6⟩ <;>
    rw [h1, h2, h3, h4, h5, h6] at hc <;> omega

/-- Three-dimensional space. -/
abbrev V := EuclideanSpace ℝ (Fin 3)

/-- An integer point as a vector. -/
noncomputable def toV (u : Pt) : V := !₂[(u.1 : ℝ), (u.2.1 : ℝ), (u.2.2 : ℝ)]

theorem toV_add (u v : Pt) : toV (u + v) = toV u + toV v := by
  ext i; fin_cases i <;> simp [toV]

theorem toV_injective : Function.Injective toV := by
  intro u v h
  have h0 := congrArg (fun x : V => x 0) h
  have h1 := congrArg (fun x : V => x 1) h
  have h2 := congrArg (fun x : V => x 2) h
  simp only [toV, PiLp.toLp_apply, Matrix.cons_val, Int.cast_inj] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

theorem norm_sq_V (x : V) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

theorem norm_toV (u : Pt) : ‖toV u‖ ^ 2 = sq u := by
  rw [norm_sq_V]; simp [toV, sq]; ring

theorem toV_sub (u v : Pt) : toV (u - v) = toV u - toV v := by
  ext i; fin_cases i <;> simp [toV]

/-- Every point is within squared distance three of the A15 structure. -/
theorem exists_near (x : V) : ∃ u, isA u ∧ ‖toV u - x‖ ^ 2 ≤ 3 := by
  set k : Pt := (⌊x 0⌋, ⌊x 1⌋, ⌊x 2⌋) with hk
  obtain ⟨d, hd, hA⟩ := cover_decide (red k) (red_mem k)
  rw [isA_red_add] at hA
  refine ⟨k + d, hA, ?_⟩
  simp only [Finset.mem_product, Finset.mem_Icc] at hd
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hd
  have key : ∀ (y : ℝ) (e : ℤ), 0 ≤ e → e ≤ 1 → (((⌊y⌋ + e : ℤ) : ℝ) - y) ^ 2 ≤ 1 := by
    intro y e he he'
    have h7 : (0 : ℝ) ≤ e := by exact_mod_cast he
    have h8 : (e : ℝ) ≤ 1 := by exact_mod_cast he'
    have h9 := Int.floor_le y
    have h10 := Int.lt_floor_add_one y
    push_cast
    rw [sq_le_one_iff_abs_le_one, abs_le]
    constructor <;> linarith
  rw [norm_sq_V]
  have e0 := key (x 0) d.1 h1 h2
  have e1 := key (x 1) d.2.1 h3 h4
  have e2 := key (x 2) d.2.2 h5 h6
  simp only [PiLp.sub_apply, toV, Matrix.cons_val, hk, Prod.fst_add, Prod.snd_add]
  linarith

/-- Two sites that are both nearest to some point have squared distance below twelve. -/
theorem sq_lt_of_nearest {u v : Pt} (hu : isA u) (hv : isA v) {x : V}
    (h1 : ∀ w, isA w → ‖toV u - x‖ ^ 2 ≤ ‖toV w - x‖ ^ 2)
    (h2 : ∀ w, isA w → ‖toV v - x‖ ^ 2 ≤ ‖toV w - x‖ ^ 2) : sq (v - u) < 12 := by
  obtain ⟨n, hn, hn3⟩ := exists_near x
  have h3 := (h1 n hn).trans hn3
  have h4 := (h2 n hn).trans hn3
  have hpar := parallelogram_law_with_norm ℝ (toV v - x) (toV u - x)
  rw [show toV v - x - (toV u - x) = toV (v - u) by rw [toV_sub]; abel] at hpar
  have h5 := norm_toV (v - u)
  rw [h5] at hpar
  by_contra hge
  have h6 : (12 : ℝ) ≤ (sq (v - u) : ℝ) := by exact_mod_cast not_lt.1 hge
  have h7 : ‖toV v - x + (toV u - x)‖ ^ 2 = 0 := by
    have := sq_nonneg ‖toV v - x + (toV u - x)‖
    linarith
  have h8 : ‖toV u - x‖ ^ 2 = 3 := by linarith
  have h9 : (sq (v - u) : ℝ) = 12 := by linarith
  have h9 : sq (v - u) = 12 := by exact_mod_cast h9
  have h10 : toV v - x + (toV u - x) = 0 := by simpa using h7
  obtain ⟨s, -, hs, hs'⟩ := closer_decide (red u) (red_mem u) (by rwa [isA_red]) (v - u)
    (mem_box h9.le) h9 (by rw [isA_red_add]; simpa using hv)
  rw [isA_red_add] at hs
  have h11 := h1 _ hs
  have h12 : (2 : ℝ) • (toV (u + s) - x) = toV (s + s - (v - u)) := by
    rw [toV_sub, toV_sub, toV_add, toV_add]
    have : x = (2⁻¹ : ℝ) • (toV v + toV u) := by
      have h13 : (2 : ℝ) • x = toV v + toV u := by
        rw [two_smul, ← sub_eq_zero, ← neg_eq_zero, ← h10]; abel
      rw [← h13, smul_smul]; norm_num
    rw [this]; module
  have h13 := norm_toV (s + s - (v - u))
  rw [← h12, norm_smul, mul_pow] at h13
  have h14 : (sq (s + s - (v - u)) : ℝ) < 12 := by exact_mod_cast hs'
  norm_num at h13
  linarith

/-- The linear form `(8, 2, 1)` on vectors. -/
noncomputable def tV : V →ₗ[ℝ] ℝ where
  toFun x := 8 * x 0 + 2 * x 1 + x 2
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

theorem tV_toV (u : Pt) : tV (toV u) = tdot u := by simp [tV, toV, tdot]

theorem tV_sq_le (x : V) : tV x ^ 2 ≤ 69 * ‖x‖ ^ 2 := by
  rw [norm_sq_V]
  change (8 * x 0 + 2 * x 1 + x 2) ^ 2 ≤ _
  nlinarith [sq_nonneg (8 * x 1 - 2 * x 0), sq_nonneg (8 * x 2 - x 0), sq_nonneg (2 * x 2 - x 1)]

open Classical in
/-- The indicator of the set `E`, as a function of vectors. -/
noncomputable def indE (x : V) : ℝ := if ∃ u, isE u ∧ toV u = x then 1 else 0

theorem indE_toV (u : Pt) : indE (toV u) = if isE u then 1 else 0 := by
  have : (∃ v, isE v ∧ toV v = toV u) ↔ isE u :=
    ⟨fun ⟨v, hv, h⟩ => toV_injective h ▸ hv, fun h => ⟨u, h, rfl⟩⟩
  simp only [indE, this]

theorem indE_mem (x : V) : 0 ≤ indE x ∧ indE x ≤ 1 := by
  unfold indE; split_ifs <;> norm_num

/-- Periods are the vectors with all coordinates divisible by four. -/
def period (i : Fin 3) : Pt := if i = 0 then (4, 0, 0) else if i = 1 then (0, 4, 0) else (0, 0, 4)

theorem isE_period (i : Fin 3) (u : Pt) : isE (u + period i) = isE u := by
  fin_cases i <;> simp [isE, period]

theorem isO_period (i : Fin 3) (u : Pt) : isO (u + period i) = isO u := by
  have h : ∀ a : ℤ, (a + 4) % 2 = a % 2 := by omega
  fin_cases i <;> simp [isO, period, h]

theorem isA_period (i : Fin 3) (u : Pt) : isA (u + period i) = isA u := by
  rw [isA, isA, isE_period, isO_period]

theorem indE_period (i : Fin 3) (x : V) : indE (x + toV (period i)) = indE x := by
  have : (∃ u, isE u ∧ toV u = x + toV (period i)) ↔ ∃ u, isE u ∧ toV u = x := by
    constructor
    · rintro ⟨u, hu, h⟩
      refine ⟨u - period i, ?_, by rw [toV_sub, h, add_sub_cancel_right]⟩
      rwa [← isE_period i, sub_add_cancel]
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u + period i, by rwa [isE_period], toV_add _ _⟩
  unfold indE
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (this.1 h1) h2
  · exact absurd (this.2 h2) h1
  · rfl

/-- The points of the A15 structure as vectors. -/
def sitesV : Set V := {x | ∃ u, isA u ∧ toV u = x}

theorem sitesV_period (i : Fin 3) (x : V) : x + toV (period i) ∈ sitesV ↔ x ∈ sitesV := by
  constructor
  · rintro ⟨u, hu, h⟩
    refine ⟨u - period i, ?_, by rw [toV_sub, h, add_sub_cancel_right]⟩
    rwa [← isA_period i, sub_add_cancel]
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u + period i, by rwa [isA_period], toV_add _ _⟩

/-- A basis of periods of one block. -/
noncomputable def basisV : Module.Basis (Fin 3) ℝ V :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.isUnitSMul (w := fun _ => (4 : ℝ))
    fun _ => isUnit_iff_ne_zero.2 (by norm_num)

theorem basisV_apply (i : Fin 3) : basisV i = toV (period i) := by
  rw [basisV, Module.Basis.isUnitSMul_apply]
  ext j; fin_cases i <;> fin_cases j <;> simp [toV, period]

theorem finite_sitesV (r : ℝ) : (sitesV ∩ closedBall 0 r).Finite := by
  obtain ⟨n, hn⟩ := exists_nat_ge r
  refine ((Finset.finite_toSet (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n ×ˢ
    Finset.Icc (-(n : ℤ)) n)).image toV).subset ?_
  rintro _ ⟨⟨u, _, rfl⟩, hr⟩
  refine ⟨u, ?_, rfl⟩
  rw [mem_closedBall, dist_zero_right] at hr
  have h1 : (sq u : ℝ) ≤ n ^ 2 := by
    rw [← norm_toV]
    have := norm_nonneg (toV u)
    gcongr
    exact hr.trans hn
  have h1 : sq u ≤ (n : ℤ) ^ 2 := by exact_mod_cast h1
  have h2 : (0 : ℤ) ≤ n := by positivity
  simp only [sq] at h1
  simp only [Finset.coe_product, mem_prod, Finset.mem_coe, Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    nlinarith [mul_self_nonneg u.1, mul_self_nonneg u.2.1, mul_self_nonneg u.2.2]

/-- Six-dimensional space as a product of two blocks. -/
abbrev W := WithLp 2 (V × V)

theorem fst_mk (a b : V) : (WithLp.toLp 2 (a, b) : W).fst = a := rfl

theorem snd_mk (a b : V) : (WithLp.toLp 2 (a, b) : W).snd = b := rfl

/-- The perturbation: the product of the two height differences. -/
noncomputable def pert (x z : W) : ℝ :=
  (tV z.fst + 20 * indE z.fst - tV x.fst) * (tV z.snd + 8 * indE z.snd - tV x.snd)

theorem pert_continuous (z : W) : Continuous fun x : W => pert x z := by
  have h1 : Continuous fun x : W => tV x.fst :=
    tV.continuous_of_finiteDimensional.comp (WithLp.homeomorphProd 2 V V).continuous.fst
  have h2 : Continuous fun x : W => tV x.snd :=
    tV.continuous_of_finiteDimensional.comp (WithLp.homeomorphProd 2 V V).continuous.snd
  unfold pert
  fun_prop

theorem abs_pert_le (x z : W) : |pert x z| ≤ 464 * (1 + ‖z - x‖ ^ 2) := by
  have h1 := tV_sq_le (z.fst - x.fst)
  have h2 := tV_sq_le (z.snd - x.snd)
  rw [map_sub] at h1 h2
  have h3 := indE_mem z.fst
  have h4 := indE_mem z.snd
  have h5 : ‖z - x‖ ^ 2 = ‖z.fst - x.fst‖ ^ 2 + ‖z.snd - x.snd‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 (z - x)
  rw [h5]
  set a := tV z.fst - tV x.fst
  set b := tV z.snd - tV x.snd
  have h6 : pert x z = (a + 20 * indE z.fst) * (b + 8 * indE z.snd) := by
    simp only [pert, a, b]; ring
  have h7 : (20 * indE z.fst) ^ 2 ≤ 20 ^ 2 := by
    have := h3.1; gcongr; linarith
  have h8 : (8 * indE z.snd) ^ 2 ≤ 8 ^ 2 := by
    have := h4.1; gcongr; linarith
  have h9 := sq_nonneg ‖z.fst - x.fst‖
  have h10 := sq_nonneg ‖z.snd - x.snd‖
  rw [h6, abs_le]
  constructor <;>
    nlinarith [sq_nonneg (a - 20 * indE z.fst), sq_nonneg (b - 8 * indE z.snd),
      sq_nonneg (a + 20 * indE z.fst + (b + 8 * indE z.snd)),
      sq_nonneg (a + 20 * indE z.fst - (b + 8 * indE z.snd))]

/-- The sites and costs of the six-dimensional tiling. -/
noncomputable def family : CostFamily W (Fin 3 ⊕ Fin 3) where
  Z := {z | z.fst ∈ sitesV ∧ z.snd ∈ sitesV}
  b := (basisV.prod basisV).map (WithLp.linearEquiv 2 ℝ (V × V)).symm
  a := fun _ => 0
  g := fun _ => pert
  K := 464
  nonempty := ⟨WithLp.toLp 2 (toV 0, toV 0), ⟨0, by decide, rfl⟩, ⟨0, by decide, rfl⟩⟩
  periodic := by
    rintro (i | i) z
    · have h1 := sitesV_period i z.fst
      rw [← basisV_apply] at h1
      simpa using fun _ => h1
    · have h1 := sitesV_period i z.snd
      rw [← basisV_apply] at h1
      simpa using fun _ => h1
  a_periodic := fun _ _ => rfl
  g_periodic := by
    rintro ε (i | i) x z
    · have h1 := indE_period i z.fst
      rw [← basisV_apply] at h1
      simp [pert, h1]
      left; ring
    · have h1 := indE_period i z.snd
      rw [← basisV_apply] at h1
      simp [pert, h1]
      left; ring
  finite := by
    intro r
    refine (((finite_sitesV r).prod (finite_sitesV r)).image (WithLp.toLp 2)).subset ?_
    rintro z ⟨⟨h1, h2⟩, h3⟩
    rw [mem_closedBall, dist_zero_right] at h3
    refine ⟨(z.fst, z.snd), ⟨⟨h1, ?_⟩, h2, ?_⟩, rfl⟩
    · rw [mem_closedBall, dist_zero_right]; exact (WithLp.norm_fst_le _ z).trans h3
    · rw [mem_closedBall, dist_zero_right]; exact (WithLp.norm_snd_le _ z).trans h3
  K_nonneg := by norm_num
  g_bound := fun _ _ _ x z _ => abs_pert_le x z
  g_affine := by
    intro _ z w
    let H : W → ℝ := fun p => tV p.fst + 20 * indE p.fst
    let G : W → ℝ := fun p => tV p.snd + 8 * indE p.snd
    let F1 : W →ₗ[ℝ] ℝ := tV ∘ₗ LinearMap.fst ℝ V V ∘ₗ (WithLp.linearEquiv 2 ℝ (V × V)).toLinearMap
    let F2 : W →ₗ[ℝ] ℝ := tV ∘ₗ LinearMap.snd ℝ V V ∘ₗ (WithLp.linearEquiv 2 ℝ (V × V)).toLinearMap
    refine ⟨((G w - G z) • F1 + (H w - H z) • F2).toAffineMap +
      AffineMap.const ℝ W (H z * G z - H w * G w), fun x => ?_⟩
    change (H z - tV x.fst) * (G z - tV x.snd) - (H w - tV x.fst) * (G w - tV x.snd) =
      ((G w - G z) * tV x.fst + (H w - H z) * tV x.snd) + (H z * G z - H w * G w)
    ring
  g_continuous := fun z => (pert_continuous z).comp continuous_snd
  strict := by
    intro z _ w _ hzw
    refine strict_of_lt (a := fun _ => 0) (g := fun _ => pert)
      (fun z => (pert_continuous z).comp continuous_snd) ?_
    have : 0 < ‖w - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hzw))
    positivity

/-- A common point forces opposite height changes, for every positive `ε`. -/
theorem crossing {ε : ℝ} (hε : 0 < ε) {p q : W} (hp : p ∈ family.Z) (hq : q ∈ family.Z)
    (h : family.Meet ε p q) :
    ((tV q.fst + 20 * indE q.fst) - (tV p.fst + 20 * indE p.fst)) *
      ((tV q.snd + 8 * indE q.snd) - (tV p.snd + 8 * indE p.snd)) ≤ 0 := by
  obtain ⟨x, h1, h2⟩ := h
  have h3 := h1 (WithLp.toLp 2 (p.fst, q.snd)) ⟨hp.1, hq.2⟩
  have h4 := h2 (WithLp.toLp 2 (q.fst, p.snd)) ⟨hq.1, hp.2⟩
  simp only [CostFamily.cost, family, WithLp.prod_norm_sq_eq_of_L2, pert, WithLp.sub_fst,
    WithLp.sub_snd, fst_mk, snd_mk] at h3 h4
  refine nonpos_of_mul_nonpos_right (a := ε) ?_ hε
  linarith

theorem nearest {p : W} {x : W} (hp : p ∈ family.Z)
    (h : ∀ w ∈ family.Z, ‖p - x‖ ^ 2 + family.a p ≤ ‖w - x‖ ^ 2 + family.a w) :
    (∀ w, isA w → ‖p.fst - x.fst‖ ^ 2 ≤ ‖toV w - x.fst‖ ^ 2) ∧
      ∀ w, isA w → ‖p.snd - x.snd‖ ^ 2 ≤ ‖toV w - x.snd‖ ^ 2 := by
  constructor <;> intro w hw
  · have := h (WithLp.toLp 2 (toV w, p.snd)) ⟨⟨w, hw, rfl⟩, hp.2⟩
    simp only [family, WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd,
      fst_mk, snd_mk] at this
    linarith
  · have := h (WithLp.toLp 2 (p.fst, toV w)) ⟨hp.1, ⟨w, hw, rfl⟩⟩
    simp only [family, WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd,
      fst_mk, snd_mk] at this
    linarith

theorem height_eq (c : ℤ) (u v : Pt) :
    (tV (toV v) + c * indE (toV v)) - (tV (toV u) + c * indE (toV u)) = dh c u (v - u) := by
  rw [tV_toV, tV_toV, indE_toV, indE_toV, dh, add_sub_cancel]
  have : tdot (v - u) = tdot v - tdot u := by simp [tdot]; ring
  rw [this]
  split_ifs <;> push_cast <;> ring

theorem count {p : W} (hp : p ∈ family.Z) :
    {q ∈ family.Z | ∃ᶠ δ in 𝓝[>] (0 : ℝ), family.Meet δ p q}.encard ≤ 123 := by
  obtain ⟨⟨u, hu, hu'⟩, v, hv, hv'⟩ := id hp
  have hsub : {q ∈ family.Z | ∃ᶠ δ in 𝓝[>] (0 : ℝ), family.Meet δ p q} ⊆
      (fun w : Pt × Pt => (WithLp.toLp 2 (toV (u + w.1), toV (v + w.2)) : W)) ''
        ((steps u ×ˢ steps v).filter fun w => dh 20 u w.1 * dh 8 v w.2 ≤ 0 : Finset _) := by
    rintro q ⟨hq, hm⟩
    obtain ⟨⟨u', hu1, hu2⟩, v', hv1, hv2⟩ := id hq
    obtain ⟨x, hx1, hx2⟩ := family.meet_zero hp hm
    obtain ⟨h1, h2⟩ := nearest hp hx1
    obtain ⟨h3, h4⟩ := nearest hq hx2
    rw [← hu'] at h1
    rw [← hv'] at h2
    rw [← hu2] at h3
    rw [← hv2] at h4
    have h5 := sq_lt_of_nearest hu hu1 h1 h3
    have h6 := sq_lt_of_nearest hv hv1 h2 h4
    obtain ⟨δ, hδ, hδ0⟩ := (hm.and_eventually self_mem_nhdsWithin).exists
    have h7 := crossing hδ0 hp hq hδ
    rw [← hu', ← hv', ← hu2, ← hv2] at h7
    have h8 := height_eq 20 u u'
    have h9 := height_eq 8 v v'
    push_cast at h8 h9
    rw [h8, h9] at h7
    refine ⟨(u' - u, v' - v), ?_, ?_⟩
    · simp only [Finset.coe_filter, Finset.mem_product, mem_ofPred_eq, steps, Finset.mem_filter,
        add_sub_cancel, hu1, hv1, Bool.true_and, decide_eq_true_eq]
      exact ⟨⟨⟨mem_box h5.le, h5⟩, mem_box h6.le, h6⟩, by exact_mod_cast h7⟩
    · simp only [add_sub_cancel, hu2, hv2]
      rfl
  refine (encard_le_encard hsub).trans ((encard_image_le _ _).trans ?_)
  rw [encard_coe_eq_coe_finsetCard]
  exact_mod_cast pairs_le hu hv

theorem exists_tiling_W : ∃ T : Set (Set W), IsConvexTiling T ∧ starNumber T ≤ 123 := by
  obtain ⟨ε, h⟩ := (family.eventually_tiling (N := 123) fun u hu => count hu).exists
  exact ⟨_, h⟩

end Six

/-- **The six-dimensional tiling.** There is a periodic locally finite tiling of `ℝ⁶` by convex
polytopes in which every tile meets at most 123 tiles, itself included. -/
theorem exists_tiling_six :
    ∃ T : Set (Set (EuclideanSpace ℝ (Fin 6))), IsConvexTiling T ∧ starNumber T ≤ 123 := by
  obtain ⟨T, hT, hS⟩ := Six.exists_tiling_W
  obtain ⟨e⟩ := exists_isometry (E := Six.W) (F := EuclideanSpace ℝ (Fin 6)) (by
    rw [(WithLp.linearEquiv 2 ℝ (Six.V × Six.V)).finrank_eq]; simp)
  exact ⟨mapFamily e T, mapFamily_isConvexTiling e hT, by rwa [starNumber_mapFamily]⟩

/-- **Theorem (SIX.md).** For every `d ≥ 6` there is a periodic locally finite tiling of `ℝᵈ` by
convex polytopes with star number at most `124 * 2 ^ (d - 6) - 1`, which is smaller than the
conjectured `2 ^ (d + 1) - 1`. -/
theorem exists_tiling_of_six_le {d : ℕ} (hd : 6 ≤ d) :
    ∃ T : Set (Set (EuclideanSpace ℝ (Fin d))), IsConvexTiling T ∧
      starNumber T ≤ ((124 * 2 ^ (d - 6) - 1 : ℕ) : ℕ∞) ∧
      124 * 2 ^ (d - 6) - 1 < 2 ^ (d + 1) - 1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨T, hT, hS⟩ := exists_tiling_six
  obtain ⟨T', h1, h2, -, -⟩ := exists_add hT t
  have hp : 0 < 2 ^ t := by positivity
  refine ⟨T', h1, ?_, ?_⟩
  · have h3 : starNumber T' + 1 ≤ ((124 * 2 ^ (6 + t - 6) - 1 : ℕ) : ℕ∞) + 1 := by
      rw [h2, add_tsub_cancel_left]
      calc 2 ^ t * (starNumber T + 1) ≤ 2 ^ t * (123 + 1) := by gcongr
        _ = ((124 * 2 ^ t - 1 + 1 : ℕ) : ℕ∞) := by
          rw [Nat.sub_add_cancel (by omega)]; push_cast; ring
        _ = _ := by push_cast; rfl
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 h3
  · rw [add_tsub_cancel_left]
    have : 2 ^ (6 + t + 1) = 128 * 2 ^ t := by ring
    omega

end ErdosRogersStarNumber
