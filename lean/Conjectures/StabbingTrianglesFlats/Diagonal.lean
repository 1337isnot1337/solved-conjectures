import Conjectures.StabbingTrianglesFlats.Signs
import Mathlib.Analysis.Convex.Join
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# The stretched diagonal and planar projections along flats

This is Section 1 of `results/stabbing-triangles-flats/PROOF.md`. `pt A N n d j` is the point `j`
of the stretched diagonal; `affineIndependent_pt` is general position, by diagonal dominance of
a rescaled matrix instead of the expansion of the determinant. `exists_projection` writes a flat
of codimension two as the zero set of a surjective affine map to the plane.
-/

namespace StabbingTrianglesFlats

open Finset Module

/-- The point `j` of the stretched diagonal. -/
noncomputable def pt (A : ℝ) (N n d j : ℕ) : Fin d → ℝ := fun b => coord A N n (b + 1) j

lemma pt_injective {A : ℝ} (hA : 1 < A) {N n d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) :
    Function.Injective (pt A N n d) := by
  intro i j h
  have h1 := congrFun h ⟨0, hd⟩
  simp only [pt, coord, lev, rank, Real.exp_eq_exp] at h1
  have h2 := pow_right_injective₀ (by linarith) hA.ne' (by simpa using h1)
  have h3 := Nat.eq_of_mul_eq_mul_left hN h2
  omega

/-- Different points with indices below `n`, at most `d + 1` of them, are affinely independent. -/
lemma affineIndependent_pt {A : ℝ} (hA : 8 ≤ A) {N n d : ℕ} (hN : 1 ≤ N)
    (hAd : (d : ℝ) * Real.exp (-(A / 16)) < 1) {k : ℕ} (hk : k ≤ d) (i : Fin (k + 1) → ℕ)
    (hi : StrictMono i) (hin : ∀ l, i l < n) : AffineIndependent ℝ fun l => pt A N n d (i l) := by
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 ≤ A := by linarith
  let D : Fin (k + 1) → ℝ := fun a => lev A N n a (i a)
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun l a =>
    Real.exp (lev A N n a (i l) - D l / 4 + D a / 4 - D a)
  have hbig : ∀ a : Fin (k + 1), (a : ℕ) ≠ 0 →
      A * A ^ (N * rank n a (i a)) ≤ D a ∧ A ≤ D a := by
    intro a ha
    have e4 : D a = A ^ (N * (rank n a (i a) + 1)) := by
      simp only [D, lev]; rw [ite_eq_right_iff]; exact fun h => absurd h ha
    have e5 : A * A ^ (N * rank n a (i a)) ≤ D a := by
      rw [e4, ← pow_succ']
      exact pow_le_pow_right₀ hA1 (by rw [mul_add]; omega)
    have e6 : 1 ≤ A ^ (N * rank n a (i a)) := one_le_pow₀ hA1
    exact ⟨e5, by nlinarith⟩
  have hD0 : ∀ a, 0 ≤ D a := fun a => lev_nonneg hA0 _ _ _ _
  have hoff : ∀ l a : Fin (k + 1), a ≠ l →
      lev A N n a (i l) - D l / 4 + D a / 4 - D a ≤ -(A / 16) := by
    intro l a hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h' : (a : ℕ) < l := h
      obtain ⟨b1, b2⟩ := hbig l (by omega)
      have b3 := lev_le_of_lt (N := N) (j' := i l) hA1 h' (hin l)
      have b4 := hD0 a
      have b5 : 0 ≤ A ^ (N * rank n l (i l)) := by positivity
      nlinarith
    · have h' : (l : ℕ) < a := h
      obtain ⟨b1, b2⟩ := hbig a (by omega)
      have b3 : lev A N n a (i l) ≤ A ^ (N * rank n a (i a)) := by
        refine lev_le hA1 (Or.inr ?_)
        have := hi h
        unfold rank; omega
      have b4 := hD0 l
      have b5 : 0 ≤ A ^ (N * rank n a (i a)) := by positivity
      nlinarith
  have hdet : M.det ≠ 0 := by
    refine det_ne_zero_of_sum_row_lt_diag fun l => ?_
    have h1 : ‖M l l‖ = 1 := by
      simp only [M, D, Real.norm_eq_abs, Real.abs_exp]
      rw [← Real.exp_zero]; congr 1; ring
    rw [h1]
    refine lt_of_le_of_lt (sum_le_card_nsmul _ _ (Real.exp (-(A / 16))) fun a ha => ?_) ?_
    · simp only [M, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
      exact hoff l a (ne_of_mem_erase ha)
    · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel,
        nsmul_eq_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hk)
        (Real.exp_pos _).le) hAd
  rw [affineIndependent_iff_of_fintype]
  intro w hw hw0
  rw [weightedVSub_eq_linear_combination _ hw] at hw0
  have hcol : ∀ a : Fin (k + 1), ∑ l, w l * coord A N n a (i l) = 0 := by
    intro a
    rcases Nat.eq_zero_or_pos (a : ℕ) with ha | ha
    · simpa [ha, coord, lev] using hw
    · have := congrFun hw0 ⟨a - 1, by omega⟩
      simpa [Finset.sum_apply, pt, Nat.sub_add_cancel ha] using this
  have hv : Matrix.vecMul (fun l => w l * Real.exp (D l / 4)) M = 0 := by
    funext a
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, M]
    calc _ = ∑ l, Real.exp (D a / 4 - D a) * (w l * coord A N n a (i l)) := by
          refine sum_congr rfl fun l _ => ?_
          have : lev A N n a (i l) - D l / 4 + D a / 4 - D a =
            (D a / 4 - D a) + lev A N n a (i l) + -(D l / 4) := by ring
          rw [this, Real.exp_add, Real.exp_add, Real.exp_neg, coord]
          field_simp
      _ = 0 := by rw [← mul_sum, hcol, mul_zero]
  have := Matrix.eq_zero_of_vecMul_eq_zero hdet hv
  intro l
  have h := congrFun this l
  simpa using h

/-! ## Projections -/

/-- The affine map with the vectors `c 0, …, c d`. -/
def aff {d : ℕ} (c : ℕ → ℝ × ℝ) (x : Fin d → ℝ) : ℝ × ℝ := c 0 + ∑ b : Fin d, x b • c (b + 1)

lemma aff_pt (A : ℝ) (N n d : ℕ) (c : ℕ → ℝ × ℝ) (j : ℕ) :
    aff c (pt A N n d j) = proj A N n d c j := by
  unfold aff proj pt
  rw [sum_range_succ', Finset.sum_range, add_comm]
  simp [coord, lev]

/-- A flat of codimension two is mapped to the origin by an affine map to the plane with
surjective linear part. -/
lemma exists_projection {d : ℕ} (hd : 2 ≤ d) (F : AffineSubspace ℝ (Fin d → ℝ))
    (hF : (F : Set (Fin d → ℝ)).Nonempty) (hdim : finrank ℝ F.direction = d - 2) :
    ∃ (c : ℕ → ℝ × ℝ) (ψ : (Fin d → ℝ) →ₗ[ℝ] ℝ × ℝ), Function.Surjective ψ ∧
      (∀ x, aff c x = c 0 + ψ x) ∧ (∀ x ∈ F, aff c x = 0) ∧
      ∃ a b, a < b ∧ b ≤ d ∧ br (c a) (c b) ≠ 0 := by
  obtain ⟨p₀, hp₀⟩ := hF
  have hq : finrank ℝ ((Fin d → ℝ) ⧸ F.direction) = finrank ℝ (ℝ × ℝ) := by
    have := F.direction.finrank_quotient_add_finrank
    rw [hdim, finrank_fin_fun] at this
    rw [finrank_prod, finrank_self]
    omega
  let e := LinearEquiv.ofFinrankEq _ _ hq
  let ψ : (Fin d → ℝ) →ₗ[ℝ] ℝ × ℝ := e.toLinearMap ∘ₗ F.direction.mkQ
  have hψ : Function.Surjective ψ := e.surjective.comp F.direction.mkQ_surjective
  let c : ℕ → ℝ × ℝ := fun a =>
    if h : 1 ≤ a ∧ a ≤ d then ψ (Pi.single ⟨a - 1, by omega⟩ 1) else -ψ p₀
  have hc : ∀ b : Fin d, c (b + 1) = ψ (Pi.single b 1) := by
    intro b
    have : 1 ≤ (b : ℕ) + 1 ∧ (b : ℕ) + 1 ≤ d := by omega
    simp only [c, this, and_self, dite_true, Nat.add_sub_cancel]
  have hc0 : c 0 = -ψ p₀ := by simp [c]
  have hlin : ∀ x, ψ x = ∑ b : Fin d, x b • c (b + 1) := by
    intro x
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [map_sum, map_smul, hc]
  have haff : ∀ x, aff c x = c 0 + ψ x := fun x => by rw [hlin]; rfl
  refine ⟨c, ψ, hψ, haff, fun x hx => ?_, ?_⟩
  · rw [haff, hc0, neg_add_eq_sub, ← map_sub]
    have : x - p₀ ∈ F.direction := AffineSubspace.vsub_mem_direction hx hp₀
    simp only [ψ, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).2 this, map_zero]
  · by_contra! hcon
    have hall : ∀ a b : Fin d, br (c (a + 1)) (c (b + 1)) = 0 := by
      intro a b
      rcases lt_trichotomy (a : ℕ) b with h | h | h
      · exact hcon _ _ (by omega) (by omega)
      · rw [h, br_self]
      · rw [br_swap, hcon _ _ (by omega : (b : ℕ) + 1 < a + 1) (by omega), neg_zero]
    obtain ⟨x, hx⟩ := hψ (1, 0)
    obtain ⟨y, hy⟩ := hψ (0, 1)
    have h1 : br (ψ x) (ψ y) = 0 := by
      have : br (ψ x) (ψ y) =
          ∑ a : Fin d, ∑ b : Fin d, x a * y b * br (c (a + 1)) (c (b + 1)) := by
        rw [hlin x, hlin y]
        simp only [br, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          sum_mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
      rw [this]
      exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => by rw [hall, mul_zero]
    rw [hx, hy] at h1
    simp [br] at h1

/-- If a flat meets a triangle, the origin is a convex combination of the projected vertices. -/
lemma exists_weights {d : ℕ} {c : ℕ → ℝ × ℝ} {ψ : (Fin d → ℝ) →ₗ[ℝ] ℝ × ℝ}
    (hψ : ∀ x, aff c x = c 0 + ψ x) {u v w x : Fin d → ℝ}
    (hx : x ∈ convexHull ℝ ({u, v, w} : Set (Fin d → ℝ))) (hx0 : aff c x = 0) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      α • aff c u + β • aff c v + γ • aff c w = 0 := by
  rw [convexHull_insert (by simp), convexHull_pair] at hx
  simp only [convexJoin, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
    exists_eq_left] at hx
  obtain ⟨y, ⟨a, b, ha, hb, hab, rfl⟩, ⟨a', b', ha', hb', hab', rfl⟩⟩ := hx
  refine ⟨a', b' * a, b' * b, ha', by positivity, by positivity, ?_, ?_⟩
  · linear_combination hab' + b' * hab
  · rw [← hx0]
    simp only [hψ, map_add, map_smul, smul_add, smul_smul]
    have e : c 0 = a' • c 0 + (b' * a) • c 0 + (b' * b) • c 0 := by
      rw [← add_smul, ← add_smul]
      have : a' + b' * a + b' * b = 1 := by linear_combination hab' + b' * hab
      rw [this, one_smul]
    conv_rhs => rw [e]
    abel

/-- If the origin is a convex combination of three vectors with nonzero determinants, these
determinants have the same sign. -/
lemma same_sign {u v w : ℝ × ℝ} {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hs : α + β + γ = 1) (h : α • u + β • v + γ • w = 0) (huv : br u v ≠ 0) (hvw : br v w ≠ 0)
    (hwu : br w u ≠ 0) :
    (0 < br u v ∧ 0 < br v w ∧ 0 < br w u) ∨ (br u v < 0 ∧ br v w < 0 ∧ br w u < 0) := by
  have h1 : α * u.1 + β * v.1 + γ * w.1 = 0 := by simpa using congrArg Prod.fst h
  have h2 : α * u.2 + β * v.2 + γ * w.2 = 0 := by simpa using congrArg Prod.snd h
  have e1 : β * br u v = γ * br w u := by unfold br; linear_combination u.1 * h2 - u.2 * h1
  have e2 : α * br u v = γ * br v w := by unfold br; linear_combination v.2 * h1 - v.1 * h2
  have hγ' : 0 < γ := by
    rcases hγ.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at e1 e2
      have a1 := (mul_eq_zero.1 e1).resolve_right huv
      have a2 := (mul_eq_zero.1 e2).resolve_right huv
      linarith
    · exact h0
  rcases lt_or_gt_of_ne huv with h' | h'
  · right
    refine ⟨h', lt_of_le_of_ne ?_ hvw, lt_of_le_of_ne ?_ hwu⟩
    · nlinarith [mul_nonneg hα (neg_nonneg.2 h'.le)]
    · nlinarith [mul_nonneg hβ (neg_nonneg.2 h'.le)]
  · left
    refine ⟨h', lt_of_le_of_ne ?_ hvw.symm, lt_of_le_of_ne ?_ hwu.symm⟩
    · nlinarith [mul_nonneg hα h'.le]
    · nlinarith [mul_nonneg hβ h'.le]

end StabbingTrianglesFlats
