import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Reflection of a polynomial in the unit circle

Let `F` have degree at most `N`, let `F 0 = 1` and let `F` have no zero in the closed unit disc. For
`m > N` the polynomial `F(w) + w ^ m * conj (F (1 / conj w))` is monic of degree `m`, and all its
zeros lie on the unit circle.
-/

open Set Metric Filter Topology Polynomial
open scoped ComplexConjugate

namespace ErdosContinuumLemniscateArea

noncomputable section

/-- The reversed polynomial with conjugate coefficients. -/
def revConj (F : ℂ[X]) (N : ℕ) : ℂ[X] := ∑ k ∈ Finset.range (N + 1), C (conj (F.coeff k)) * X ^ (N - k)

/-- The polynomial with zeros on the circle. -/
def mirror (F : ℂ[X]) (N m : ℕ) : ℂ[X] := F + X ^ (m - N) * revConj F N

variable {F : ℂ[X]} {N m : ℕ}

lemma eval_revConj (hF : F.natDegree ≤ N) {w : ℂ} (hw : w ≠ 0) :
    (revConj F N).eval w = w ^ N * conj (F.eval (conj w)⁻¹) := by
  rw [revConj, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hF), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  simp only [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow, map_inv₀, Complex.conj_conj]
  rw [← Nat.sub_add_cancel hk', pow_add, Nat.add_sub_cancel, inv_pow]
  field_simp

lemma inv_conj_of_norm_one {w : ℂ} (hw : ‖w‖ = 1) : (conj w)⁻¹ = w := by
  have h0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero)
  rw [inv_eq_iff_eq_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, hw]
  simp

/-- In the disc the reversed polynomial is dominated. -/
lemma norm_revConj_le (hF : F.natDegree ≤ N) (hne : ∀ w, ‖w‖ ≤ 1 → F.eval w ≠ 0) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : ‖(revConj F N).eval w‖ ≤ ‖F.eval w‖ := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hd : DiffContOnCl ℂ (fun w => (revConj F N).eval w / F.eval w) (ball 0 1) := by
    refine DifferentiableOn.diffContOnCl (DifferentiableOn.div (revConj F N).differentiable.differentiableOn
      F.differentiable.differentiableOn fun w hw => hne w ?_)
    rwa [hcl, mem_closedBall_zero_iff] at hw
  have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (C := 1)
    (fun w hw => by
      rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hw
      have h0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero)
      rw [norm_div, eval_revConj hF h0, inv_conj_of_norm_one hw, norm_mul, norm_pow, hw, one_pow,
        one_mul, Complex.norm_conj]
      exact div_self_le_one _)
    (show w ∈ closure (ball (0 : ℂ) 1) by rw [hcl]; simpa using hw)
  rwa [norm_div, div_le_one (norm_pos_iff.2 (hne w hw))] at h1

/-- The lower bound in the disc. -/
lemma norm_mirror_ge (hF : F.natDegree ≤ N) (hne : ∀ w, ‖w‖ ≤ 1 → F.eval w ≠ 0) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : ‖F.eval w‖ * (1 - ‖w‖ ^ (m - N)) ≤ ‖(mirror F N m).eval w‖ := by
  have h1 := norm_revConj_le hF hne hw
  have h2 : (mirror F N m).eval w = F.eval w - -(w ^ (m - N) * (revConj F N).eval w) := by
    simp [mirror]
  have h3 := norm_sub_norm_le (F.eval w) (-(w ^ (m - N) * (revConj F N).eval w))
  rw [← h2, norm_neg, norm_mul, norm_pow] at h3
  have h4 : 0 ≤ ‖w‖ ^ (m - N) := by positivity
  nlinarith

/-- The symmetry in the circle. -/
lemma mirror_symm (hF : F.natDegree ≤ N) (hm : N ≤ m) {w : ℂ} (hw : w ≠ 0) :
    (mirror F N m).eval w = w ^ m * conj ((mirror F N m).eval (conj w)⁻¹) := by
  have hw' : (conj w)⁻¹ ≠ 0 := inv_ne_zero ((_root_.map_ne_zero _).2 hw)
  simp only [mirror, eval_add, eval_mul, eval_pow, eval_X]
  rw [eval_revConj hF hw, eval_revConj hF hw']
  simp only [map_add, map_mul, map_pow, map_inv₀, Complex.conj_conj, inv_inv]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left, pow_add, inv_pow, inv_pow]
  field_simp
  ring

lemma mirror_monic (hF : F.natDegree ≤ N) (h0 : F.coeff 0 = 1) (hm : N < m) :
    (mirror F N m).Monic ∧ (mirror F N m).natDegree = m := by
  set p : ℂ[X] := F + ∑ k ∈ Finset.range N, C (conj (F.coeff (k + 1))) * X ^ (m - (k + 1)) with hp
  have h1 : mirror F N m = X ^ m + p := by
    rw [mirror, revConj, Finset.sum_range_succ', h0, map_one, C_1, one_mul, Nat.sub_zero, mul_add,
      ← pow_add, Nat.sub_add_cancel hm.le, hp, Finset.mul_sum]
    have h2 : ∀ k ∈ Finset.range N, X ^ (m - N) * (C (conj (F.coeff (k + 1))) * X ^ (N - (k + 1))) =
        C (conj (F.coeff (k + 1))) * X ^ (m - (k + 1)) := fun k hk => by
      have := Finset.mem_range.1 hk
      rw [mul_left_comm, ← pow_add]
      congr 2; omega
    rw [Finset.sum_congr rfl h2]; ring
  have hdeg : p.degree < m := by
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact degree_le_natDegree.trans_lt (by exact_mod_cast hF.trans_lt hm)
    · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).2 fun k _ => ?_)
      exact (degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.2 (by omega))
  rw [h1]
  exact ⟨monic_X_pow_add hdeg, natDegree_eq_of_degree_eq_some (by
    rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow])⟩

/-- **The zeros lie on the circle.** -/
theorem exists_circle_zeros (hF : F.natDegree ≤ N) (h0 : F.coeff 0 = 1)
    (hne : ∀ w, ‖w‖ ≤ 1 → F.eval w ≠ 0) (hm : N < m) :
    ∃ ζ : Fin m → ℂ, (∀ i, ‖ζ i‖ = 1) ∧ ∀ w, (mirror F N m).eval w = ∏ i, (w - ζ i) := by
  obtain ⟨hmon, hdeg⟩ := mirror_monic hF h0 hm
  have hin : ∀ w : ℂ, ‖w‖ < 1 → (mirror F N m).eval w ≠ 0 := fun w hw h => by
    have h1 := norm_mirror_ge (m := m) hF hne hw.le
    rw [h, norm_zero] at h1
    have h2 : ‖w‖ ^ (m - N) < 1 := pow_lt_one₀ (norm_nonneg _) hw (by omega)
    have h3 := norm_pos_iff.2 (hne w hw.le)
    nlinarith
  have hroot : ∀ w, (mirror F N m).eval w = 0 → ‖w‖ = 1 := by
    intro w h
    rcases lt_trichotomy ‖w‖ 1 with h1 | h1 | h1
    · exact absurd h (hin w h1)
    · exact h1
    · have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
      rw [mirror_symm hF hm.le hw0] at h
      have h2 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hw0)
      refine absurd ((map_eq_zero _).1 h2) (hin _ ?_)
      rw [norm_inv, Complex.norm_conj]
      exact inv_lt_one_of_one_lt₀ h1
  have hsp := IsAlgClosed.splits (mirror F N m)
  have hcard : (mirror F N m).roots.toList.length = m := by
    rw [Multiset.length_toList, ← hsp.natDegree_eq_card_roots, hdeg]
  have hev : ∀ w, (mirror F N m).eval w =
      ((mirror F N m).roots.toList.map fun a => w - a).prod := fun w => by
    conv_lhs => rw [hsp.eq_prod_roots_of_monic hmon, eval_multiset_prod, Multiset.map_map]
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    simp
  generalize hl : (mirror F N m).roots.toList = l at hcard hev
  subst hcard
  refine ⟨fun i => l[i], fun i => hroot _ ?_, fun w => ?_⟩
  · have h1 : l[i] ∈ (mirror F N l.length).roots := by
      rw [← Multiset.mem_toList, hl]; exact List.getElem_mem _
    exact (mem_roots'.1 h1).2
  · rw [hev w]
    exact (Fin.prod_univ_fun_getElem l fun a => w - a).symm

end

end ErdosContinuumLemniscateArea
