import Conjectures.PythagoreanAverages.Phases
import Mathlib.Analysis.Convex.Basic
import Mathlib.Algebra.GroupWithZero.Hom

/-!
# Pythagorean averages: the scalar input

The statement of Theorem 3.1 of Frantzikinakis, Klurman and Moreira (arXiv:2407.08360v3) on
vanishing of correlations of aperiodic completely multiplicative functions, and its
consequence for the two triples of quadratic forms.  The published theorem is only stated here;
later results take it as an explicit hypothesis.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter Topology
open scoped ComplexConjugate

/-- The even extension to the integers of a completely multiplicative function. -/
def evenExt (f : ℕ →*₀ ℂ) (z : ℤ) : ℂ := f z.natAbs

/-- **Frantzikinakis–Klurman–Moreira, Theorem 3.1** (arXiv:2407.08360v3), as a proposition.
`f 0, …, f s` and `g` are completely multiplicative functions with values in the closed unit
disc, `f 0` is aperiodic, that is, not pretentious, and all are extended to even functions on `ℤ`
(with value `0` at `0`).  The linear form `L 0` is nonzero and independent of each `L j`, `j ≠ 0`,
the quadratic form `α m² + β mn + γ n²` has nonsquare discriminant, and `K` is a convex subset
of the closed quadrant that is stable under multiplication by positive integers. -/
def FKMTheorem : Prop :=
  ∀ (s : ℕ) (f : Fin (s + 1) → ℕ →*₀ ℂ) (g : ℕ →*₀ ℂ),
    (∀ j n, ‖f j n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) → ¬ Pretentious (f 0) →
    ∀ L : Fin (s + 1) → ℤ × ℤ, L 0 ≠ 0 →
    (∀ j, j ≠ 0 → (L 0).1 * (L j).2 - (L 0).2 * (L j).1 ≠ 0) →
    ∀ α β γ : ℤ, ¬ IsSquare (β ^ 2 - 4 * α * γ) →
    ∀ Q a b : ℕ, 0 < Q →
    ∀ K : Set (ℝ × ℝ), Convex ℝ K → (∀ x ∈ K, 0 ≤ x.1 ∧ 0 ≤ x.2) →
    (∀ x ∈ K, ∀ k : ℕ, 0 < k → ((k : ℝ) * x.1, (k : ℝ) * x.2) ∈ K) →
    Tendsto (fun N : ℕ => ((N : ℂ) ^ 2)⁻¹ * ∑ x ∈ box N,
      K.indicator (fun _ => (1 : ℂ)) (((Q * x.1 + a : ℕ) : ℝ), ((Q * x.2 + b : ℕ) : ℝ)) *
      (∏ j, evenExt (f j) ((L j).1 * (Q * x.1 + a : ℕ) + (L j).2 * (Q * x.2 + b : ℕ))) *
      evenExt g (α * ((Q * x.1 + a : ℕ) : ℤ) ^ 2 +
        β * ((Q * x.1 + a : ℕ) : ℤ) * ((Q * x.2 + b : ℕ) : ℤ) +
        γ * ((Q * x.2 + b : ℕ) : ℤ) ^ 2)) atTop (𝓝 0)

/-- The completely multiplicative function on `ℕ` given by a phase, with value `0` at `0`. -/
def phaseHom (ξ : Phase) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else (ξ (pr n) : ℂ)
  map_zero' := by simp
  map_one' := by simp [pr_one]
  map_mul' a b := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    simp only [(Nat.mul_pos ha hb).ne', ha.ne', hb.ne', ite_false, pr_mul ha hb, map_mul,
      Circle.coe_mul]

theorem phaseHom_pos (ξ : Phase) {n : ℕ} (h : 0 < n) : phaseHom ξ n = ξ (pr n) := by
  change (if n = 0 then 0 else (ξ (pr n) : ℂ)) = _
  rw [ite_eq_right h.ne']

theorem norm_phaseHom_le (ξ : Phase) (n : ℕ) : ‖phaseHom ξ n‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · rw [phaseHom_pos ξ h, norm_phase]

theorem pretentious_phaseHom (ξ : Phase) : Pretentious (phaseHom ξ) ↔ ξ ∈ pretSet := by
  have h : ∀ (k : ℕ) (χ : DirichletCharacter ℂ k) (t : ℝ),
      distTerm (phaseHom ξ) (twist χ t) = distTerm (phaseFun ξ) (twist χ t) := by
    intro k χ t; funext p
    simp only [distTerm, phaseHom_pos ξ p.2.pos, phaseFun]
  simp only [pretSet, Set.mem_ofPred_eq, Pretentious, h]

/-- The first linear factor of a split form. -/
def Quad.fst : Quad → ℤ × ℤ
  | .mul => (1, 0)
  | .sub => (1, -1)
  | .add => (1, 1)
  | .sub4 => (1, -2)

/-- The second linear factor of a split form. -/
def Quad.snd : Quad → ℤ × ℤ
  | .mul => (0, 1)
  | .sub => (1, 1)
  | .add => (1, 1)
  | .sub4 => (1, 2)

theorem split_value (ξ : Phase) {a : Quad} (ha : a ≠ .add) {c m n : ℕ} (hc : a.slope ≤ c)
    (h : c * n < m) (hn : 1 ≤ n) :
    evenExt (phaseHom ξ) (a.fst.1 * m + a.fst.2 * n) *
      evenExt (phaseHom ξ) (a.snd.1 * m + a.snd.2 * n) = ξ (pr (a.val m n)) := by
  unfold evenExt
  rw [← map_mul, ← Int.natAbs_mul]
  have h1 : (a.fst.1 * m + a.fst.2 * n) * (a.snd.1 * m + a.snd.2 * n) = a.eval m n := by
    cases a <;> simp only [Quad.fst, Quad.snd, Quad.eval] at ha ⊢
    · ring
    · ring
    · exact absurd rfl ha
    · ring
  rw [h1, ← a.cast_val hc h, Int.natAbs_natCast, phaseHom_pos ξ (a.val_pos hc h hn)]

/-- An open sector, as a convex cone. -/
def sector (c : ℕ) : Set (ℝ × ℝ) := {x | 0 < x.2 ∧ (c : ℝ) * x.2 < x.1}

theorem convex_sector (c : ℕ) : Convex ℝ (sector c) := by
  intro x hx y hy a b ha hb hab
  simp only [sector, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have : b = 1 := by linarith
    subst this; simpa using hy
  · constructor
    · have := mul_pos ha' hx.1
      have := mul_nonneg hb hy.1.le
      linarith
    · have := mul_lt_mul_of_pos_left hx.2 ha'
      have := mul_le_mul_of_nonneg_left hy.2.le hb
      linarith

/-- **Scalar decay.**  If the phase `α` is not pretentious, the first numerator splits and all
forms are positive on the triangle, then the averages of `α(P₁/P₃) ψ(P₂/P₃)` tend to zero. -/
theorem scalar_decay (hFKM : FKMTheorem) {q : Fin 3 → Quad} (hq : Function.Injective q)
    {c : ℕ} (hc : ∀ j, (q j).slope ≤ c) (h0 : q 0 ≠ .add) {α : Phase} (hα : α ∉ pretSet)
    (ψ : Phase) :
    Tendsto (fun N : ℕ => ((N : ℂ) ^ 2)⁻¹ *
      ∑ x ∈ tri c N, (α (ratA q x) : ℂ) * ψ (ratB q x)) atTop (𝓝 0) := by
  set δ : Phase := (α * ψ)⁻¹ with hδ
  let f1 : Phase := if q 1 = .add then 1 else ψ
  let f2 : Phase := if q 2 = .add then 1 else δ
  let g : Phase := if q 1 = .add then ψ else if q 2 = .add then δ else 1
  have h := hFKM 5 ![phaseHom α, phaseHom α, phaseHom f1, phaseHom f1, phaseHom f2, phaseHom f2]
    (phaseHom g) (by intro j n; fin_cases j <;> exact norm_phaseHom_le _ _)
    (norm_phaseHom_le g) (by simpa using (pretentious_phaseHom α).not.mpr hα)
    ![(q 0).fst, (q 0).snd, (q 1).fst, (q 1).snd, (q 2).fst, (q 2).snd]
    (by cases h : q 0 <;> simp [Quad.fst, h] at h0 ⊢)
    (by
      have h1 : q 0 ≠ q 1 := hq.ne (by decide)
      have h2 : q 0 ≠ q 2 := hq.ne (by decide)
      intro j hj
      generalize q 0 = a at *
      generalize q 1 = b at *
      generalize q 2 = d at *
      fin_cases j
      · exact absurd rfl hj
      · change a.fst.1 * a.snd.2 - a.fst.2 * a.snd.1 ≠ 0
        cases a <;> simp_all [Quad.fst, Quad.snd]
      · change a.fst.1 * b.fst.2 - a.fst.2 * b.fst.1 ≠ 0
        cases a <;> cases b <;> simp_all [Quad.fst]
      · change a.fst.1 * b.snd.2 - a.fst.2 * b.snd.1 ≠ 0
        cases a <;> cases b <;> simp_all [Quad.fst, Quad.snd]
      · change a.fst.1 * d.fst.2 - a.fst.2 * d.fst.1 ≠ 0
        cases a <;> cases d <;> simp_all [Quad.fst]
      · change a.fst.1 * d.snd.2 - a.fst.2 * d.snd.1 ≠ 0
        cases a <;> cases d <;> simp_all [Quad.fst, Quad.snd])
    1 0 1 (by
      rintro ⟨r, hr⟩
      have := mul_self_nonneg r
      norm_num at hr; omega)
    1 0 0 one_pos (sector c) (convex_sector c)
    (fun x hx => ⟨(lt_of_le_of_lt (by have := hx.1; positivity) hx.2).le, hx.1.le⟩)
    (fun x hx k hk => by
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      refine ⟨mul_pos hk' hx.1, ?_⟩
      have := mul_lt_mul_of_pos_left hx.2 hk'
      simp only; linarith)
  refine h.congr fun N => ?_
  congr 1
  unfold tri
  rw [sum_filter]
  refine sum_congr rfl fun x hx => ?_
  have hx' := mem_box.mp hx
  have hmem : (((1 * x.1 + 0 : ℕ) : ℝ), ((1 * x.2 + 0 : ℕ) : ℝ)) ∈ sector c ↔ c * x.2 < x.1 := by
    simp only [sector, Set.mem_ofPred_eq, one_mul, add_zero]
    have h2 : (0 : ℝ) < x.2 := by exact_mod_cast hx'.2.1
    simp only [h2, true_and]
    exact_mod_cast Iff.rfl
  by_cases hcx : c * x.2 < x.1
  swap
  · rw [ite_eq_right hcx, Set.indicator_of_notMem (by rw [hmem]; exact hcx)]; simp
  rw [ite_eq_left hcx, Set.indicator_of_mem (by rw [hmem]; exact hcx), one_mul, Fin.prod_univ_six]
  simp only [one_mul, add_zero, Matrix.cons_val, zero_mul]
  have hsv := fun (ξ : Phase) (j : Fin 3) (hj : q j ≠ .add) =>
    split_value ξ hj (hc j) hcx hx'.2.1
  have hone : ∀ z : ℤ, 0 < z → evenExt (phaseHom 1) z = 1 := by
    intro z hz
    unfold evenExt
    rw [phaseHom_pos _ (by omega)]; rfl
  have hadd : ∀ ξ : Phase, evenExt (phaseHom ξ) ((x.1 : ℤ) ^ 2 + (x.2 : ℤ) ^ 2) =
      ξ (pr (Quad.add.val x.1 x.2)) := by
    intro ξ
    unfold evenExt
    have e : ((x.1 : ℤ) ^ 2 + (x.2 : ℤ) ^ 2).natAbs = x.1 ^ 2 + x.2 ^ 2 := by
      have : ((x.1 : ℤ) ^ 2 + (x.2 : ℤ) ^ 2) = ((x.1 ^ 2 + x.2 ^ 2 : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.natAbs_natCast]
    rw [e, phaseHom_pos _ (by nlinarith [hx'.1.1])]; rfl
  have hpos1 : 0 < (x.1 : ℤ) := by exact_mod_cast hx'.1.1
  have hpos2 : 0 < (x.2 : ℤ) := by exact_mod_cast hx'.2.1
  have hpos : 0 < (1 : ℤ) * x.1 + 1 * x.2 := by omega
  have htriv : Quad.add.fst = (1, 1) ∧ Quad.add.snd = (1, 1) := ⟨rfl, rfl⟩
  have hval : (α (ratA q x) : ℂ) * ψ (ratB q x) = α (pr ((q 0).val x.1 x.2)) *
      ψ (pr ((q 1).val x.1 x.2)) * δ (pr ((q 2).val x.1 x.2)) := by
    have e1 : ∀ (ξ : Phase) (r s : PosRat), (ξ (r / s) : ℂ) = ξ r * conj (ξ s : ℂ) := by
      intro ξ r s
      rw [map_div, Circle.coe_div, div_eq_mul_inv, ← Circle.coe_inv, Circle.coe_inv_eq_conj]
    have e2 : ∀ r : PosRat, (δ r : ℂ) = conj (α r : ℂ) * conj (ψ r : ℂ) := by
      intro r
      have : δ r = (α r * ψ r)⁻¹ := rfl
      rw [this, Circle.coe_inv_eq_conj, Circle.coe_mul, map_mul]
    rw [ratA, ratB, e1, e1, e2]; ring
  rw [hval, hsv α 0 h0]
  by_cases h1 : q 1 = .add
  · have h2 : q 2 ≠ .add := fun h => absurd (hq (h1.trans h.symm)) (by decide)
    simp only [f1, f2, g, h1, h2, ite_true, ite_false, htriv, hone _ hpos, mul_one]
    rw [hadd ψ]
    have := hsv δ 2 h2
    linear_combination (α (pr ((q 0).val x.1 x.2)) : ℂ) *
      ψ (pr (Quad.add.val x.1 x.2)) * this
  · by_cases h2 : q 2 = .add
    · simp only [f1, f2, g, h1, h2, ite_true, ite_false, htriv, hone _ hpos, mul_one]
      rw [hadd δ]
      have := hsv ψ 1 h1
      linear_combination (α (pr ((q 0).val x.1 x.2)) : ℂ) *
        δ (pr (Quad.add.val x.1 x.2)) * this
    · simp only [f1, f2, g, h1, h2, ite_false]
      rw [hone _ (by positivity)]
      have e1 := hsv ψ 1 h1
      have e2 := hsv δ 2 h2
      rw [← e1, ← e2]; ring

end PythagoreanAverages

end
