import Conjectures.Erdos104UnitCircles.Cover
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# From the real plane to the complex plane
-/

open MvPolynomial ComplexConjugate Finset

namespace Erdos104UnitCircles

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The unit circles that contain at least three points of `P`. -/
def unitCircles (P : Finset Plane) : Set (Set Plane) :=
  {C | (∃ c, C = Metric.sphere c 1) ∧ 3 ≤ ((P : Set Plane) ∩ C).ncard}

/-- The point `(x, y)` as the complex number `x + i y`. -/
def toC (v : Plane) : ℂ := ⟨v 0, v 1⟩

lemma toC_injective : Function.Injective toC := by
  intro v w h
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma norm_toC (c p : Plane) : ‖toC c - toC p‖ = dist p c := by
  rw [← dist_eq_norm, dist_comm, Complex.dist_eq_re_im, EuclideanSpace.dist_eq, Fin.sum_univ_two,
    Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  rfl

/-- A real polynomial in the isotropic coordinates. -/
noncomputable def iso : MvPolynomial (Fin 2) ℝ →+* MvPolynomial (Fin 2) ℂ :=
  eval₂Hom (C.comp Complex.ofRealHom) ![C (1 / 2) * (X 0 - C (-1) * X 1), C (-Complex.I / 2) * (X 0 - X 1)]

lemma totalDegree_iso (Q : MvPolynomial (Fin 2) ℝ) : (iso Q).totalDegree ≤ Q.totalDegree := by
  refine totalDegree_subst (fun i => ?_) Q
  have hX : ∀ i : Fin 2, (X i : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 := fun i => (totalDegree_X i).le
  have hC : ∀ (r : ℂ) (p : MvPolynomial (Fin 2) ℂ), p.totalDegree ≤ 1 → (C r * p).totalDegree ≤ 1 := by
    intro r p hp
    have := td_mul (totalDegree_C (σ := Fin 2) r).le hp
    omega
  fin_cases i
  · exact hC _ _ (td_sub (hX 0) (hC _ _ (hX 1)))
  · exact hC _ _ (td_sub (hX 0) (hX 1))

lemma aeval_iso (Q : MvPolynomial (Fin 2) ℝ) (v : Plane) :
    aeval ![toC v, conj (toC v)] (iso Q) = ((eval v Q : ℝ) : ℂ) := by
  have h : ((aeval ![toC v, conj (toC v)] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ) :
      MvPolynomial (Fin 2) ℂ →+* ℂ).comp iso = Complex.ofRealHom.comp (eval (v : Fin 2 → ℝ)) := by
    refine ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [iso]
    · fin_cases i
      · simp [iso, toC, Complex.ext_iff]; ring
      · simp [iso, toC, Complex.ext_iff]; ring
  exact congrArg (fun g : MvPolynomial (Fin 2) ℝ →+* ℂ => g Q) h

lemma iso_ne_zero {Q : MvPolynomial (Fin 2) ℝ} (hQ : Q ≠ 0) : iso Q ≠ 0 := by
  let back : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    aeval ![X 0 + C Complex.I * X 1, X 0 - C Complex.I * X 1]
  have hhalf : (C (1 / 2) : MvPolynomial (Fin 2) ℂ) * 2 = 1 := by
    rw [show (2 : MvPolynomial (Fin 2) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul, ← C_1]
    norm_num
  have hI : (C (-Complex.I / 2) : MvPolynomial (Fin 2) ℂ) * C Complex.I * 2 = 1 := by
    rw [show (2 : MvPolynomial (Fin 2) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul, ← C_mul, ← C_1]
    congr 1
    linear_combination -Complex.I_mul_I
  have h : (back : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ).comp iso
      = map Complex.ofRealHom := by
    refine ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp only [iso, back, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, map_C]
      exact aeval_C _ _
    · fin_cases i
      · simp only [iso, back, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, map_X, RingHom.coe_coe,
          Fin.zero_eta, Matrix.cons_val_zero, map_mul, map_sub, aeval_X, aeval_C, algebraMap_eq,
          Matrix.cons_val_one, map_neg, map_one]
        linear_combination X 0 * hhalf
      · simp only [iso, back, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, map_X, RingHom.coe_coe,
          Fin.mk_one, Matrix.cons_val_zero, map_mul, map_sub, aeval_X, aeval_C, algebraMap_eq,
          Matrix.cons_val_one]
        linear_combination X 1 * hI
  intro h0
  have h1 := congrArg (fun g : MvPolynomial (Fin 2) ℝ →+* MvPolynomial (Fin 2) ℂ => g Q) h
  simp only [RingHom.comp_apply, h0, map_zero] at h1
  exact hQ (map_injective _ Complex.ofRealHom.injective (by rw [← h1, map_zero]))

/-- A bound for finite sets of centers bounds the number of unit circles. -/
lemma circles_bound {𝒞 : Set (Set Plane)} {A : Fin 3 → Finset ℂ}
    (hA : ∀ C ∈ 𝒞, ∃ c, C = Metric.sphere c 1 ∧ Spans A (toC c)) {b : ℕ}
    (h : ∀ T : Finset ℂ, (∀ c ∈ T, Spans A c) → #T ≤ b) : 𝒞.Finite ∧ 𝒞.ncard ≤ b := by
  classical
  have key : ∀ S : Finset (Set Plane), ↑S ⊆ 𝒞 → #S ≤ b := by
    intro S hS
    choose! c hc hspan using fun C (hC : C ∈ S) => hA C (hS hC)
    have hinj : Set.InjOn (fun C => toC (c C)) S := fun C hC C' hC' he => by
      rw [hc C hC, hc C' hC', toC_injective he]
    rw [← Finset.card_image_of_injOn hinj]
    refine h _ fun z hz => ?_
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hz
    exact hspan C hC
  have hfin : 𝒞.Finite := by
    by_contra hinf
    obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (b + 1)
    have := key S hS
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact key _ (by simp)

lemma unitCircles_spans {P : Finset Plane} {C : Set Plane} (hC : C ∈ unitCircles P) :
    ∃ c, C = Metric.sphere c 1 ∧ Spans (fun _ => P.map ⟨toC, toC_injective⟩) (toC c) := by
  classical
  obtain ⟨⟨c, rfl⟩, h3⟩ := hC
  rw [Set.ncard_eq_toFinset_card'] at h3
  obtain ⟨x, hx, y, hy, w, hw, hxy, hxw, hyw⟩ := Finset.two_lt_card.mp h3
  rw [Set.mem_toFinset] at hx hy hw
  have hinj3 := injective_three hxy hxw hyw
  have hmem : ∀ i, ![x, y, w] i ∈ (P : Set Plane) ∩ Metric.sphere c 1 := by intro i; fin_cases i <;> assumption
  exact ⟨c, rfl, fun i => toC (![x, y, w] i), toC_injective.comp hinj3, fun i =>
    ⟨Finset.mem_map.mpr ⟨_, (hmem i).1, rfl⟩, (norm_toC _ _).trans (hmem i).2⟩⟩

/-- The same with a real bound. -/
lemma unitCircles_bound_real (P : Finset Plane) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ T : Finset ℂ, (∀ c ∈ T, Spans (fun _ => P.map ⟨toC, toC_injective⟩) c) → (#T : ℝ) ≤ b) :
    ((unitCircles P).ncard : ℝ) ≤ b :=
  (Nat.le_floor_iff hb).mp (circles_bound (fun _ => unitCircles_spans) fun T hT => Nat.le_floor (h T hT)).2

/-- There are finitely many unit circles through three points of a finite set. -/
theorem unitCircles_finite (P : Finset Plane) : (unitCircles P).Finite :=
  (circles_bound (fun _ => unitCircles_spans) (b := 2 * (#P * #P)) fun T hT => by
    have := card_le_of_pairs fun c hc => (hT c hc).exists_pair (show (0 : Fin 3) ≠ 1 by decide)
    rwa [Finset.card_map] at this).1

end Erdos104UnitCircles
