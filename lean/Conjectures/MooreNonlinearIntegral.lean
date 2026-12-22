import Conjectures.MooreFactorPoly

/-! The resultant with an integral linear polynomial controls a nonlinear factor. -/

namespace MooreGap.Nonlinear
open Finset Polynomial

variable {p : ℤ[X]} {S : Finset ℝ}

theorem irrational (h : Factor.Record p S) (hs : 2 ≤ S.card) {x : ℝ} (hx : x ∈ S)
    (r : ℚ) : x ≠ (r : ℝ) := by
  intro eq
  have hr : (p.map (Int.castRingHom ℝ)).IsRoot x :=
    (mem_roots (h.monic.map _).ne_zero).mp (by rw [h.roots]; exact hx)
  have rational := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    h.monic.isPrimitive).mp h.irreducible
  have root : (p.map (Int.castRingHom ℚ)).IsRoot r := by
    apply (isRoot_map_iff (f := Rat.castHom ℝ) (Rat.castHom ℝ).injective).mp
    rw [Polynomial.map_map, show (Rat.castHom ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ from
      Subsingleton.elim _ _]
    change (p.map (Int.castRingHom ℝ)).IsRoot (r:ℝ)
    rwa [← eq]
  have deg := natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root rational root)
  have size := h.splits.natDegree_eq_card_roots
  rw [h.monic.natDegree_map] at deg
  rw [h.roots,h.monic.natDegree_map,deg] at size
  change 1 = S.card at size
  omega

theorem linear_ne (h : Factor.Record p S) (hs : 2 ≤ S.card) {q : ℤ} (hq : q ≠ 0) (b : ℤ)
    {x : ℝ} (hx : x ∈ S) : (q:ℝ) * x - b ≠ 0 := by
  intro e
  apply irrational h hs hx ((b:ℚ) / q)
  push_cast
  exact (eq_div_iff (by exact_mod_cast hq : (q:ℝ) ≠ 0)).mpr
    ((mul_comm x _).trans (sub_eq_zero.mp e))

theorem linear_product (h : Factor.Record p S) (hs : 2 ≤ S.card) {q : ℤ}
    (hq : q ≠ 0) (b : ℤ) :
    1 ≤ ∏ x ∈ S, |(q:ℝ)*x-b| := by
  let f := p.map (Int.castRingHom ℝ)
  let g : ℤ[X] := C q * X - C b
  let r := g.map (Int.castRingHom ℝ)
  let z : ℤ := resultant p g f.natDegree r.natDegree
  have eq : (z:ℝ) = ∏ x ∈ S, ((q:ℝ)*x-b) := by
    change (Int.castRingHom ℝ) (resultant p g f.natDegree r.natDegree) = _
    rw [← resultant_map_map,resultant_eq_prod_eval _ _ _ le_rfl h.splits,
      (h.monic.map _).leadingCoeff,one_pow,one_mul,h.roots]
    change (∏ x ∈ S, eval x r) = _
    simp [r,g]
  have nz : z ≠ 0 := by
    have hn : (z:ℝ) ≠ 0 := eq.symm ▸ prod_ne_zero_iff.mpr
      (fun _ hx => linear_ne h hs hq b hx)
    exact_mod_cast hn
  have pos : (1:ℝ) ≤ |(z:ℝ)| := by
    rw [← Int.cast_abs,← Int.cast_one,Int.cast_le]
    exact Int.one_le_abs nz
  rwa [eq,abs_prod] at pos

end MooreGap.Nonlinear
