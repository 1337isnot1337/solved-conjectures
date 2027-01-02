import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Elimination of a variable with a degree bound
-/

open Polynomial

namespace Erdos104UnitCircles

/-- The coefficient of `X ^ l` has total degree at most `w - l`. -/
def Weighted {σ R : Type*} [CommRing R] (G : (MvPolynomial σ R)[X]) (w : ℕ) : Prop :=
  ∀ l, G.coeff l ≠ 0 → (G.coeff l).totalDegree + l ≤ w

lemma Weighted.natDegree_le {σ R : Type*} [CommRing R] {G : (MvPolynomial σ R)[X]} {w : ℕ}
    (h : Weighted G w) : G.natDegree ≤ w := by
  by_contra hlt
  push Not at hlt
  have h0 : G ≠ 0 := by rintro rfl; simp at hlt
  have := h G.natDegree (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr h0)
  omega

/-- A weighted degree bound for determinants. -/
lemma totalDegree_det_le {σ R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) (c : Fin n → ℕ) (b : ℕ)
    (h : ∀ i j, M i j = 0 ∨ (M i j).totalDegree + i ≤ c j) (hb : ∑ j, c j ≤ b + ∑ i : Fin n, (i : ℕ)) :
    M.det.totalDegree ≤ b := by
  rw [Matrix.det_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun s _ => ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  by_cases h0 : ∃ i, M (s i) i = 0
  · obtain ⟨i, hi⟩ := h0
    have h1 : ∏ i, M (s i) i = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    exact (congrArg MvPolynomial.totalDegree h1).le.trans (by simp)
  · push Not at h0
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    have h1 : ∑ i, ((M (s i) i).totalDegree + (s i : ℕ)) ≤ ∑ j, c j :=
      Finset.sum_le_sum fun i _ => (h (s i) i).resolve_left (h0 i)
    rw [Finset.sum_add_distrib, Equiv.sum_comp s (fun i : Fin n => (i : ℕ))] at h1
    omega

/-- The weighted degree bound for resultants. -/
lemma totalDegree_resultant_le {σ R : Type*} [CommRing R] {F G : (MvPolynomial σ R)[X]} {d w : ℕ}
    (hF : Weighted F d) (hG : Weighted G w) : (resultant F G d w).totalDegree ≤ d * w := by
  refine totalDegree_det_le _ (fun j => Fin.addCases (fun j₁ : Fin d => w + j₁) (fun j₁ : Fin w => d + j₁) j)
    _ (fun i j => ?_) ?_
  · induction j using Fin.addCases with
    | left j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs with hi
      · by_cases h0 : G.coeff (i - j) = 0
        · exact Or.inl h0
        · right
          have := hG _ h0
          have := hi.1
          omega
      · exact Or.inl rfl
    | right j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs with hi
      · by_cases h0 : F.coeff (i - j) = 0
        · exact Or.inl h0
        · right
          have := hF _ h0
          have := hi.1
          omega
      · exact Or.inl rfl
  · rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith

/-- A resultant of exact degree in one of the polynomials detects common roots. -/
lemma resultant_eq_zero_iff_common_root {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {f g : Ω[X]} (hf : f ≠ 0)
    {w : ℕ} (hg : g.natDegree ≤ w) :
    resultant f g f.natDegree w = 0 ↔ ∃ x, f.eval x = 0 ∧ g.eval x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl, coeff_natDegree, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf)), resultant_eq_zero_iff]
  constructor
  · rintro ⟨-, h⟩
    by_contra hcon
    push Not at hcon
    apply h
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω f g).mpr fun x => ?_
    rw [coe_aeval_eq_eval]
    exact or_iff_not_imp_left.mpr fun h1 => hcon x (not_not.mp h1)
  · rintro ⟨x, h1, h2⟩
    refine ⟨Or.inl hf, fun ⟨u, v, h⟩ => ?_⟩
    have := congrArg (eval x) h
    simp [h1, h2] at this

/-- A monic polynomial in the second variable whose lower coefficients have bounded degree. -/
structure MonicCurve {𝕜 : Type*} [Field 𝕜] (h : 𝕜[X][X]) (d : ℕ) : Prop where
  monic : h.Monic
  deg : h.natDegree = d
  weight : ∀ l, h.coeff l ≠ 0 → (h.coeff l).natDegree + l ≤ d

variable {𝕜 : Type*} [Field 𝕜] {n : ℕ}

/-- Substitute the variable with index `j` for the first variable of a plane curve. -/
noncomputable def atVar (j : Fin n) : 𝕜[X] →+* MvPolynomial (Fin n) 𝕜 :=
  (Polynomial.aeval (MvPolynomial.X j) : 𝕜[X] →ₐ[𝕜] MvPolynomial (Fin n) 𝕜)

/-- Eliminate the first variable of `P` by the curve equation between it and the variable `j`. -/
noncomputable def elim (h : 𝕜[X][X]) (d : ℕ) (j : Fin n) (P : MvPolynomial (Fin (n + 1)) 𝕜) (w : ℕ) :
    MvPolynomial (Fin n) 𝕜 :=
  resultant (h.map (atVar j)) (MvPolynomial.finSuccEquiv 𝕜 n P) d w

lemma totalDegree_aeval_X_le (j : Fin n) (p : 𝕜[X]) :
    (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin n) 𝕜) p).totalDegree ≤ p.natDegree := by
  rw [aeval_eq_sum_range]
  refine MvPolynomial.totalDegree_finsetSum_le fun i hi => ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ((MvPolynomial.totalDegree_pow _ _).trans ?_)
  rw [MvPolynomial.totalDegree_X, mul_one]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

lemma MonicCurve.totalDegree_elim {h : 𝕜[X][X]} {d : ℕ} (hh : MonicCurve h d) (j : Fin n)
    {P : MvPolynomial (Fin (n + 1)) 𝕜} {w : ℕ} (hP : P.totalDegree ≤ w) :
    (elim h d j P w).totalDegree ≤ d * w := by
  refine totalDegree_resultant_le (fun l hl => ?_) (fun l hl => ?_)
  · rw [coeff_map] at hl ⊢
    have h1 : h.coeff l ≠ 0 := by rintro h0; rw [h0, map_zero] at hl; exact hl rfl
    exact (Nat.add_le_add_right (totalDegree_aeval_X_le j _) l).trans (hh.weight l h1)
  · exact (MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P l hl).trans hP

/-- The elimination polynomial vanishes exactly where the eliminated variable can be chosen. -/
lemma MonicCurve.elim_eq_zero_iff {h : 𝕜[X][X]} {d : ℕ} (hh : MonicCurve h d) (j : Fin n)
    {P : MvPolynomial (Fin (n + 1)) 𝕜} {w : ℕ} (hP : P.totalDegree ≤ w)
    {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra 𝕜 Ω] (v : Fin n → Ω) :
    MvPolynomial.aeval v (elim h d j P w) = 0 ↔
      ∃ s : Ω, eval₂ (eval₂RingHom (algebraMap 𝕜 Ω) (v j)) s h = 0 ∧
        MvPolynomial.aeval (Fin.cons s v : Fin (n + 1) → Ω) P = 0 := by
  let φ : MvPolynomial (Fin n) 𝕜 →+* Ω := (MvPolynomial.aeval v : _ →ₐ[𝕜] Ω)
  have h1 : φ.comp (atVar j) = eval₂RingHom (algebraMap 𝕜 Ω) (v j) := by
    ext r <;> simp [φ, atVar]
  have h2 : ∀ s, ((MvPolynomial.finSuccEquiv 𝕜 n P).map φ).eval s
      = MvPolynomial.aeval (Fin.cons s v : Fin (n + 1) → Ω) P := by
    intro s
    rw [eval_map]
    let g₁ : MvPolynomial (Fin (n + 1)) 𝕜 →ₐ[𝕜] Ω := MvPolynomial.aeval (Fin.cons s v : Fin (n + 1) → Ω)
    let g₂ : MvPolynomial (Fin (n + 1)) 𝕜 →ₐ[𝕜] (MvPolynomial (Fin n) 𝕜)[X] :=
      MvPolynomial.finSuccEquiv 𝕜 n
    have h3 : (eval₂RingHom φ s).comp 
        (g₂ : MvPolynomial (Fin (n + 1)) 𝕜 →+* (MvPolynomial (Fin n) 𝕜)[X])
        = (g₁ : MvPolynomial (Fin (n + 1)) 𝕜 →+* Ω) := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp [φ, g₁, g₂, MvPolynomial.finSuccEquiv_apply]
      · refine Fin.cases ?_ (fun i => ?_) i
        · change eval₂ φ s (MvPolynomial.finSuccEquiv 𝕜 n (MvPolynomial.X 0)) = g₁ (MvPolynomial.X 0)
          rw [MvPolynomial.finSuccEquiv_X_zero]; simp [g₁]
        · change eval₂ φ s (MvPolynomial.finSuccEquiv 𝕜 n (MvPolynomial.X i.succ))
            = g₁ (MvPolynomial.X i.succ)
          rw [MvPolynomial.finSuccEquiv_X_succ]; simp [φ, g₁]
    exact congrArg (fun g : MvPolynomial (Fin (n + 1)) 𝕜 →+* Ω => g P) h3
  change φ (elim h d j P w) = 0 ↔ _
  have hm : (h.map (eval₂RingHom (algebraMap 𝕜 Ω) (v j))).Monic := hh.monic.map _
  have hd : (h.map (eval₂RingHom (algebraMap 𝕜 Ω) (v j))).natDegree = d := by
    rw [hh.monic.natDegree_map, hh.deg]
  have hw : ((MvPolynomial.finSuccEquiv 𝕜 n P).map φ).natDegree ≤ w := by
    refine natDegree_map_le.trans (Weighted.natDegree_le (σ := Fin n) fun l hl => ?_)
    exact (MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P l hl).trans hP
  rw [elim, ← resultant_map_map, Polynomial.map_map, h1]
  conv_lhs => rw [← hd]
  rw [resultant_eq_zero_iff_common_root hm.ne_zero hw]
  simp only [h2, eval_map]

end Erdos104UnitCircles
