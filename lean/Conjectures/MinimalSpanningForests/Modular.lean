import Mathlib.GroupTheory.CoprodI
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The modular group and the Farey tessellation

`Lam` is `PSL₂(ℤ)`, with `sg : w ↦ -1/w` and `gm : w ↦ w + 1`. An element `h` stands for the
directed Farey edge from `h ∞` to `h 0`, so `h * sg` is the reversed edge and `h * gm` is the next
edge at the cusp `h ∞`. The set `h * Bd` consists of the directed edges that lie strictly beyond the
directed edge `h`, on the side of the triangle `h ∞, h 0, h (-1)`. The two other sides of this
triangle, directed away from `h`, are `h * c₁` and `h * c₂`.
-/

namespace MinimalSpanningForests

open Matrix

/-- The modular group `PSL₂(ℤ)`. -/
abbrev Lam := Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ

/-- The matrix with rows `(a, b)` and `(c, d)`. -/
def sl (a b c d : ℤ) (h : a * d - b * c = 1) : SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![a, b; c, d], by rw [det_fin_two_of]; exact h⟩

lemma coe_sl {a b c d : ℤ} (h : a * d - b * c = 1) :
    (sl a b c d h : Matrix (Fin 2) (Fin 2) ℤ) = !![a, b; c, d] := rfl

/-- The class of the matrix with rows `(a, b)` and `(c, d)`. -/
def mat (a b c d : ℤ) (h : a * d - b * c = 1) : Lam := QuotientGroup.mk (sl a b c d h)

lemma exists_mat (x : Lam) : ∃ a b c d, ∃ h, x = mat a b c d h := by
  obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective x
  have h := M.2
  rw [det_fin_two] at h
  exact ⟨M.1 0 0, M.1 0 1, M.1 1 0, M.1 1 1, h,
    congrArg QuotientGroup.mk (Subtype.ext (eta_fin_two M.1))⟩

lemma mat_mul {a b c d a' b' c' d' : ℤ} (h : a * d - b * c = 1) (h' : a' * d' - b' * c' = 1) :
    mat a b c d h * mat a' b' c' d' h' =
      mat (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d')
        (by linear_combination (a' * d' - b' * c') * h + h') := by
  unfold mat
  rw [← QuotientGroup.mk_mul]
  congr 1
  refine Subtype.ext ?_
  rw [SpecialLinearGroup.coe_mul, coe_sl, coe_sl, coe_sl, mul_fin_two]

lemma mat_eq_iff {a b c d a' b' c' d' : ℤ} {h : a * d - b * c = 1} {h' : a' * d' - b' * c' = 1} :
    mat a b c d h = mat a' b' c' d' h' ↔
      (a = a' ∧ b = b' ∧ c = c' ∧ d = d') ∨ (a = -a' ∧ b = -b' ∧ c = -c' ∧ d = -d') := by
  constructor
  · intro e
    have e1 := QuotientGroup.eq.1 e
    rw [SpecialLinearGroup.mem_center_iff] at e1
    obtain ⟨r, hr, e2⟩ := e1
    have hr' : r = 1 ∨ r = -1 := by
      rw [Fintype.card_fin] at hr
      exact sq_eq_one_iff.1 hr
    have e3 : (!![a', b'; c', d'] : Matrix (Fin 2) (Fin 2) ℤ) =
        !![a, b; c, d] * Matrix.scalar (Fin 2) r := by
      rw [e2, ← coe_sl h, ← SpecialLinearGroup.coe_mul, mul_inv_cancel_left, coe_sl]
    rw [scalar_apply] at e3
    have k := fun i j ↦ congrFun (congrFun e3 i) j
    have k1 := k 0 0
    have k2 := k 0 1
    have k3 := k 1 0
    have k4 := k 1 1
    simp [mul_apply, Fin.sum_univ_two] at k1 k2 k3 k4
    rcases hr' with rfl | rfl
    · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · right; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    · rfl
    · refine QuotientGroup.eq.2 ?_
      rw [SpecialLinearGroup.mem_center_iff]
      refine ⟨-1, by simp, ?_⟩
      rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, coe_sl, coe_sl,
        adjugate_fin_two_of, mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> linarith

lemma one_eq : (1 : Lam) = mat 1 0 0 1 (by norm_num) :=
  congrArg QuotientGroup.mk (Subtype.ext (one_fin_two (α := ℤ)))

/-- `w ↦ -1/w`. -/
def sg : Lam := mat 0 (-1) 1 0 (by norm_num)

/-- `w ↦ w + 1`. -/
def gm : Lam := mat 1 1 0 1 (by norm_num)

lemma sg_mul_sg : sg * sg = 1 := by
  rw [sg, mat_mul, one_eq, mat_eq_iff]; norm_num

lemma sg_inv : sg⁻¹ = sg := inv_eq_of_mul_eq_one_left sg_mul_sg

lemma gm_inv : gm⁻¹ = mat 1 (-1) 0 1 (by norm_num) := by
  refine inv_eq_of_mul_eq_one_left ?_
  rw [gm, mat_mul, one_eq, mat_eq_iff]; norm_num

/-- The element `τ` of order three. -/
def ta : Lam := sg * gm

lemma ta_eq : ta = mat 0 (-1) 1 1 (by norm_num) := by
  rw [ta, sg, gm, mat_mul, mat_eq_iff]; norm_num

lemma ta_cube : ta * ta * ta = 1 := by
  rw [ta_eq, mat_mul, mat_mul, one_eq, mat_eq_iff]; norm_num

lemma gm_eq : gm = sg * ta := by rw [ta, ← mul_assoc, sg_mul_sg, one_mul]

/-- The first side of the triangle beyond `h`, directed away from `h`, is `h * c₁`. It has the same
initial cusp as `h`. -/
def c₁ : Lam := gm⁻¹

/-- The second side of the triangle beyond `h`, directed away from `h`, is `h * c₂`. It has the same
final cusp as `h`. -/
def c₂ : Lam := sg * gm * sg

lemma c₂_eq : c₂ = mat 1 0 (-1) 1 (by norm_num) := by
  rw [c₂, sg, gm, mat_mul, mat_mul, mat_eq_iff]; norm_num

lemma ta_mul_sg : ta * sg = c₂ := rfl

lemma ta_sq_mul_sg : ta * ta * sg = c₁ := by
  rw [ta_eq, sg, c₁, gm_inv, mat_mul, mat_mul, mat_eq_iff]; norm_num

lemma gm_zpow (k : ℤ) : gm ^ k = mat 1 k 0 1 (by norm_num) := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, one_eq]
  | succ n ih => rw [zpow_add_one, ih, gm, mat_mul, mat_eq_iff]; left; norm_num; ring
  | pred n ih => rw [zpow_sub_one, ih, gm_inv, mat_mul, mat_eq_iff]; left; norm_num; ring

/-- The directed edges strictly beyond the edge `1`. -/
def Bd : Set Lam := {x | x ≠ 1 ∧ x ≠ sg ∧ ∃ a b c d h, x = mat a b c d h ∧ a * c ≤ 0 ∧ b * d ≤ 0}

lemma mat_mem_Bd {a b c d : ℤ} {h : a * d - b * c = 1} :
    mat a b c d h ∈ Bd ↔ a * c ≤ 0 ∧ b * d ≤ 0 ∧ (a ≠ 0 ∨ d ≠ 0) ∧ (b ≠ 0 ∨ c ≠ 0) := by
  have hz : (a = 0 ∧ d = 0) ↔ mat a b c d h = sg := by
    rw [sg, mat_eq_iff]
    constructor
    · rintro ⟨rfl, rfl⟩
      have : b * -c = 1 := by linarith
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; omega
      · left; omega
    · omega
  have hz' : (b = 0 ∧ c = 0) ↔ mat a b c d h = 1 := by
    rw [one_eq, mat_eq_iff]
    constructor
    · rintro ⟨rfl, rfl⟩
      have : a * d = 1 := by linarith
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; omega
      · right; omega
    · omega
  constructor
  · rintro ⟨h1, h2, a', b', c', d', h', e, h3, h4⟩
    have h1' := mt hz'.1 h1
    have h2' := mt hz.1 h2
    rcases mat_eq_iff.1 e with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨h3, h4, by tauto, by tauto⟩
    · refine ⟨by linarith, by linarith, by tauto, by tauto⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun e ↦ by have := hz'.2 e; tauto, fun e ↦ by have := hz.2 e; tauto,
      a, b, c, d, h, rfl, h1, h2⟩

lemma one_notMem_Bd : (1 : Lam) ∉ Bd := fun h ↦ h.1 rfl

lemma sg_notMem_Bd : sg ∉ Bd := fun h ↦ h.2.1 rfl

/-- The directed edges beyond the edge `1`, and this edge with both directions. -/
def Cl (x : Lam) : Prop := x = 1 ∨ x = sg ∨ x ∈ Bd

lemma cl_mat {a b c d : ℤ} {h : a * d - b * c = 1} :
    Cl (mat a b c d h) ↔ a * c ≤ 0 ∧ b * d ≤ 0 := by
  constructor
  · rintro (e | e | e)
    · rw [one_eq, mat_eq_iff] at e
      rcases e with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> norm_num
    · rw [sg, mat_eq_iff] at e
      rcases e with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> norm_num
    · have := mat_mem_Bd.1 e
      exact ⟨this.1, this.2.1⟩
  · rintro ⟨h1, h2⟩
    by_cases e1 : mat a b c d h = 1
    · exact Or.inl e1
    by_cases e2 : mat a b c d h = sg
    · exact Or.inr (Or.inl e2)
    exact Or.inr (Or.inr ⟨e1, e2, a, b, c, d, h, rfl, h1, h2⟩)

lemma Cl.mul_sg {x : Lam} (h : Cl x) : Cl (x * sg) := by
  obtain ⟨a, b, c, d, hx, rfl⟩ := exists_mat x
  rw [cl_mat] at h
  rw [sg, mat_mul, cl_mat]
  constructor <;> nlinarith

lemma mul_sg_mem_Bd {x : Lam} (h : x ∈ Bd) : x * sg ∈ Bd := by
  rcases Cl.mul_sg (Or.inr (Or.inr h)) with e | e | e
  · rw [mul_eq_one_iff_eq_inv, sg_inv] at e
    exact (h.2.1 e).elim
  · rw [mul_eq_right] at e
    exact (h.1 e).elim
  · exact e

lemma mul_gm_cl {x : Lam} (h : x ∈ Bd) : Cl (x * gm) := by
  obtain ⟨a, b, c, d, hx, rfl⟩ := exists_mat x
  obtain ⟨h1, h2, h3, h4⟩ := mat_mem_Bd.1 h
  rw [gm, mat_mul, cl_mat]
  refine ⟨by linarith, ?_⟩
  have key : (a * 1 + b * 1) * (c * 1 + d * 1) = a * c + b * d + 2 * (b * c) + 1 := by
    linear_combination hx
  rw [key]
  have hpq : (a * c) * (b * d) = (b * c) * (b * c + 1) := by linear_combination (b * c) * hx
  rcases lt_trichotomy (b * c) 0 with hn | hn | hn
  · linarith
  · rcases eq_or_ne (a * c) 0 with h5 | h5
    · rcases eq_or_ne (b * d) 0 with h6 | h6
      · have had : a * d = 1 := by linarith
        have ha : a ≠ 0 := by rintro rfl; simp at had
        have hd : d ≠ 0 := by rintro rfl; simp at had
        rcases mul_eq_zero.1 h5 with h | h
        · exact (ha h).elim
        · rcases mul_eq_zero.1 h6 with h' | h'
          · rcases h4 with h4 | h4 <;> contradiction
          · exact (hd h').elim
      · have : b * d ≤ -1 := by omega
        linarith
    · have : a * c ≤ -1 := by omega
      linarith
  · by_contra hcon
    push Not at hcon
    nlinarith [sq_nonneg (a * c - b * d), sq_nonneg (a * c + b * d)]

lemma mul_gm_inv_cl {x : Lam} (h : x ∈ Bd) : Cl (x * gm⁻¹) := by
  obtain ⟨a, b, c, d, hx, rfl⟩ := exists_mat x
  obtain ⟨h1, h2, h3, h4⟩ := mat_mem_Bd.1 h
  rw [gm_inv, mat_mul, cl_mat]
  refine ⟨by linarith, ?_⟩
  have key : (a * -1 + b * 1) * (c * -1 + d * 1) = a * c + b * d - 2 * (b * c) - 1 := by
    linear_combination -hx
  rw [key]
  have hpq : (a * c) * (b * d) = (b * c) * (b * c + 1) := by linear_combination (b * c) * hx
  rcases lt_trichotomy (b * c) (-1) with hn | hn | hn
  · by_contra hcon
    push Not at hcon
    nlinarith [sq_nonneg (a * c - b * d), sq_nonneg (a * c + b * d)]
  · rcases eq_or_ne (a * c) 0 with h5 | h5
    · rcases eq_or_ne (b * d) 0 with h6 | h6
      · have hb : b ≠ 0 := by rintro rfl; simp at hn
        have hc : c ≠ 0 := by rintro rfl; simp at hn
        rcases mul_eq_zero.1 h5 with h | h
        · rcases mul_eq_zero.1 h6 with h' | h'
          · exact (hb h').elim
          · rcases h3 with h3 | h3 <;> contradiction
        · exact (hc h).elim
      · have : b * d ≤ -1 := by omega
        linarith
    · have : a * c ≤ -1 := by omega
      linarith
  · linarith

lemma cl_or (x : Lam) : Cl x ∨ Cl (sg * x) := by
  obtain ⟨a, b, c, d, hx, rfl⟩ := exists_mat x
  rw [sg, mat_mul, cl_mat, cl_mat]
  by_contra hcon
  rw [not_or, not_and_or, not_and_or] at hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hpq : (a * c) * (b * d) = (b * c) * (b * c + 1) := by linear_combination (b * c) * hx
  have h0 : 0 ≤ (b * c) * (b * c + 1) := by
    rcases le_or_gt 0 (b * c) with h | h
    · positivity
    · nlinarith
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> nlinarith

lemma sg_mul_notMem {x : Lam} (h : x ∈ Bd) : sg * x ∉ Bd := by
  obtain ⟨a, b, c, d, hx, rfl⟩ := exists_mat x
  rw [sg, mat_mul, mat_mem_Bd]
  rintro ⟨h1, h2, h3, h4⟩
  obtain ⟨h5, h6, h7, h8⟩ := mat_mem_Bd.1 h
  have e1 : a * c = 0 := by linarith
  have e2 : b * d = 0 := by linarith
  rcases mul_eq_zero.1 e1 with rfl | rfl <;> rcases mul_eq_zero.1 e2 with rfl | rfl <;>
    first | (exfalso; simp at hx; done) | simp_all

/-- Every directed edge is `1`, `sg`, beyond `1` or beyond `sg`. -/
lemma trichotomy (x : Lam) : x = 1 ∨ x = sg ∨ x ∈ Bd ∨ sg * x ∈ Bd := by
  rcases cl_or x with (h | h | h) | (h | h | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · rw [mul_eq_one_iff_inv_eq, sg_inv] at h
    exact Or.inr (Or.inl h.symm)
  · rw [mul_eq_left] at h
    exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))

lemma zpow_mem_Bd {k : ℤ} : gm ^ k ∈ Bd ↔ k < 0 := by
  rw [gm_zpow, mat_mem_Bd]; omega

lemma sg_zpow_mem_Bd {k : ℤ} : sg * gm ^ k ∈ Bd ↔ 0 < k := by
  rw [gm_zpow, sg, mat_mul, mat_mem_Bd]; omega

lemma zpow_ne_sg (k : ℤ) : gm ^ k ≠ sg := by
  rw [gm_zpow, sg, Ne, mat_eq_iff]; omega

lemma zpow_eq_one {k : ℤ} : gm ^ k = 1 ↔ k = 0 := by
  rw [gm_zpow, one_eq, mat_eq_iff]; omega

lemma gm_zpow_injective : Function.Injective fun k : ℤ ↦ gm ^ k := fun a b h ↦ by
  have : gm ^ (a - b) = 1 := by rw [zpow_sub, mul_inv_eq_one]; exact h
  have := zpow_eq_one.1 this
  omega

/-! ## Fresh cusps -/

/-- The cusp `x ∞` is a corner of a triangle beyond the edge `1`, and is not an endpoint of this
edge. -/
def Fr (x : Lam) : Prop := ∀ k : ℤ, x * gm ^ k ∈ Bd

lemma Fr.mul_zpow {x : Lam} (h : Fr x) (k : ℤ) : Fr (x * gm ^ k) := fun j ↦ by
  rw [mul_assoc, ← zpow_add]; exact h _

lemma Fr.mem {x : Lam} (h : Fr x) : x ∈ Bd := by simpa using h 0

lemma not_fr_zpow (k : ℤ) : ¬ Fr (gm ^ k) := fun h ↦ by
  have := h (-k)
  rw [← zpow_add, add_neg_cancel, zpow_zero] at this
  exact one_notMem_Bd this

lemma not_fr_sg_zpow (k : ℤ) : ¬ Fr (sg * gm ^ k) := fun h ↦ by
  have := h (-k)
  rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one] at this
  exact sg_notMem_Bd this

/-- The cusps of an edge beyond `1` are fresh, apart from the two endpoints of the edge `1`. -/
lemma fr_or {x : Lam} (h : x ∈ Bd) :
    Fr x ∨ (∃ k : ℤ, k < 0 ∧ x = gm ^ k) ∨ ∃ k : ℤ, 0 < k ∧ x = sg * gm ^ k := by
  by_cases hex : (∃ k : ℤ, x = gm ^ k) ∨ ∃ k : ℤ, x = sg * gm ^ k
  · rcases hex with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact Or.inr (Or.inl ⟨k, zpow_mem_Bd.1 h, rfl⟩)
    · exact Or.inr (Or.inr ⟨k, sg_zpow_mem_Bd.1 h, rfl⟩)
  · push Not at hex
    left
    have h1 : ∀ k : ℤ, x * gm ^ k ≠ 1 := fun k e ↦ hex.1 (-k) (by
      rw [mul_eq_one_iff_eq_inv] at e; rw [e, zpow_neg])
    have h2 : ∀ k : ℤ, x * gm ^ k ≠ sg := fun k e ↦ hex.2 (-k) (by
      rw [← e, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one])
    intro k
    induction k using Int.induction_on with
    | zero => simpa using h
    | succ n ih =>
      have := mul_gm_cl ih
      rw [mul_assoc, ← zpow_add_one] at this
      exact (this.resolve_left (h1 _)).resolve_left (h2 _)
    | pred n ih =>
      have := mul_gm_inv_cl ih
      rw [mul_assoc, ← zpow_sub_one] at this
      exact (this.resolve_left (h1 _)).resolve_left (h2 _)

/-! ## The two children of an edge -/

lemma c₁_mul_mem {x : Lam} (h : Cl x) : c₁ * x ∈ Bd := by
  obtain ⟨a, b, c, d, hx, rfl⟩ := exists_mat x
  rw [cl_mat] at h
  rw [c₁, gm_inv, mat_mul, mat_mem_Bd]
  refine ⟨by nlinarith [sq_nonneg c], by nlinarith [sq_nonneg d], ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have e1 : a = c := by linarith
    have e2 : d = 0 := by linarith
    subst e1 e2
    have := mul_self_eq_zero.1 (le_antisymm h.1 (mul_self_nonneg a)); subst this; simp at hx
  · by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have e1 : b = d := by linarith
    have e2 : c = 0 := by linarith
    subst e1 e2
    have := mul_self_eq_zero.1 (le_antisymm h.2 (mul_self_nonneg b)); subst this; simp at hx

lemma c₂_mul_mem {x : Lam} (h : Cl x) : c₂ * x ∈ Bd := by
  obtain ⟨a, b, c, d, hx, rfl⟩ := exists_mat x
  rw [cl_mat] at h
  rw [c₂_eq, mat_mul, mat_mem_Bd]
  refine ⟨by nlinarith [sq_nonneg a], by nlinarith [sq_nonneg b], ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have e1 : d = b := by linarith
    have e2 : a = 0 := by linarith
    subst e1 e2
    have := mul_self_eq_zero.1 (le_antisymm h.2 (mul_self_nonneg d)); subst this; simp at hx
  · by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have e1 : c = a := by linarith
    have e2 : b = 0 := by linarith
    subst e1 e2
    have := mul_self_eq_zero.1 (le_antisymm h.1 (mul_self_nonneg c)); subst this; simp at hx

/-- The sum of the absolute values of the entries. -/
def nrm (x : Lam) : ℕ :=
  Quotient.liftOn' x (fun M ↦ (M.1 0 0).natAbs + (M.1 0 1).natAbs + (M.1 1 0).natAbs +
    (M.1 1 1).natAbs) fun M N h ↦ by
      have e : (QuotientGroup.mk M : Lam) = QuotientGroup.mk N := Quotient.sound' h
      have hM := M.2
      have hN := N.2
      rw [det_fin_two] at hM hN
      have eM : M = sl _ _ _ _ hM := Subtype.ext (eta_fin_two M.1)
      have eN : N = sl _ _ _ _ hN := Subtype.ext (eta_fin_two N.1)
      rw [eM, eN] at e
      obtain ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ := mat_eq_iff.1 e <;> omega

lemma nrm_mat {a b c d : ℤ} (h : a * d - b * c = 1) :
    nrm (mat a b c d h) = a.natAbs + b.natAbs + c.natAbs + d.natAbs := rfl

private lemma natAbs_add_lt {a c : ℤ} (h : (a + c) * c ≤ 0) :
    (a + c).natAbs + c.natAbs = a.natAbs := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have : 0 ≤ a + c := by by_contra hh; push Not at hh; nlinarith
    omega
  · simp
  · have : a + c ≤ 0 := by by_contra hh; push Not at hh; nlinarith
    omega

private lemma split_aux {a b c d : ℕ} (h : a * d ≤ b * c + 1) (h1 : c < a) (h2 : b < d) :
    b = 0 ∧ c = 0 := by
  have h7 := Nat.mul_le_mul (Nat.succ_le_of_lt h1) (Nat.succ_le_of_lt h2)
  constructor <;> nlinarith

/-- An edge beyond `1` is one of the two other sides of the triangle beyond `1`, or beyond one of
them. -/
lemma bd_cases {x : Lam} (h : x ∈ Bd) :
    (Cl (c₁⁻¹ * x) ∧ nrm (c₁⁻¹ * x) < nrm x) ∨ (Cl (c₂⁻¹ * x) ∧ nrm (c₂⁻¹ * x) < nrm x) := by
  obtain ⟨a, b, c, d, hx, rfl⟩ := exists_mat x
  obtain ⟨h1, h2, h3, h4⟩ := mat_mem_Bd.1 h
  have i2 : c₂⁻¹ = mat 1 0 1 1 (by norm_num) := by
    refine inv_eq_of_mul_eq_one_left ?_
    rw [c₂_eq, mat_mul, one_eq, mat_eq_iff]; norm_num
  have key : ∀ u v : ℤ, u * v ≤ 0 → v.natAbs ≤ u.natAbs → (u + v) * v ≤ 0 := by
    intro u v huv hle
    rcases lt_trichotomy v 0 with hv | rfl | hv
    · have : 0 ≤ u := by by_contra hh; push Not at hh; nlinarith
      have : 0 ≤ u + v := by omega
      nlinarith
    · simp
    · have : u ≤ 0 := by by_contra hh; push Not at hh; nlinarith
      have : u + v ≤ 0 := by omega
      nlinarith
  have hsum : c.natAbs + d.natAbs ≠ 0 := by
    intro h0
    have e1 : c = 0 := by omega
    have e2 : d = 0 := by omega
    subst e1 e2; simp at hx
  have hsum' : a.natAbs + b.natAbs ≠ 0 := by
    intro h0
    have e1 : a = 0 := by omega
    have e2 : b = 0 := by omega
    subst e1 e2; simp at hx
  have hdi : (c.natAbs ≤ a.natAbs ∧ d.natAbs ≤ b.natAbs) ∨
      (a.natAbs ≤ c.natAbs ∧ b.natAbs ≤ d.natAbs) := by
    by_contra hcon
    rw [not_or, not_and_or, not_and_or] at hcon
    obtain ⟨g1, g2⟩ := hcon
    have e1 : (a * d).natAbs = a.natAbs * d.natAbs := Int.natAbs_mul _ _
    have e2 : (b * c).natAbs = b.natAbs * c.natAbs := Int.natAbs_mul _ _
    have e3 : (a * d).natAbs ≤ (b * c).natAbs + 1 := by omega
    have e4 : (b * c).natAbs ≤ (a * d).natAbs + 1 := by omega
    rw [e1, e2] at e3 e4
    by_cases g3 : a.natAbs ≤ c.natAbs
    · have := split_aux (a := c.natAbs) (d := b.natAbs) (b := d.natAbs) (c := a.natAbs)
        (by linarith) (by omega) (by omega)
      omega
    · have := split_aux e3 (by omega) (by omega)
      omega
  rcases hdi with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · left
    have e1 := key a c h1 g1
    have e2 := key b d h2 g2
    have f1 := natAbs_add_lt e1
    have f2 := natAbs_add_lt e2
    rw [c₁, inv_inv, gm, mat_mul, cl_mat, nrm_mat, nrm_mat]
    simp only [one_mul, zero_mul, zero_add]
    exact ⟨⟨e1, e2⟩, by omega⟩
  · right
    have e1 := key c a (by linarith) g1
    have e2 := key d b (by linarith) g2
    have f1 := natAbs_add_lt e1
    have f2 := natAbs_add_lt e2
    rw [i2, mat_mul, cl_mat, nrm_mat, nrm_mat]
    simp only [one_mul, zero_mul, add_zero]
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [add_comm a c, add_comm b d]
    omega

lemma c₁_ne_c₂ {x y : Lam} (hx : Cl x) (hy : Cl y) : c₁ * x ≠ c₂ * y := by
  intro e
  have hy' : y = c₂⁻¹ * (c₁ * x) := by rw [e, inv_mul_cancel_left]
  have i2 : c₂⁻¹ = mat 1 0 1 1 (by norm_num) := by
    refine inv_eq_of_mul_eq_one_left ?_
    rw [c₂_eq, mat_mul, one_eq, mat_eq_iff]; norm_num
  obtain ⟨a, b, c, d, h, rfl⟩ := exists_mat x
  rw [cl_mat] at hx
  rw [hy', i2, c₁, gm_inv, mat_mul, mat_mul, cl_mat] at hy
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  ring_nf at h3 h4
  have e1 : a ^ 2 = a * c := by nlinarith [sq_nonneg a]
  have e2 : b ^ 2 = b * d := by nlinarith [sq_nonneg b]
  have e3 : a = 0 := by nlinarith [sq_nonneg a]
  have e4 : b = 0 := by nlinarith [sq_nonneg b]
  subst e3 e4
  simp at h

end MinimalSpanningForests
