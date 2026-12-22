import Conjectures.CageAllSpectrum
import Conjectures.CageAllBasic
import Conjectures.MooreBiEntry
import Conjectures.MooreBiBasic
import Conjectures.MooreSpectrumBasic

/-! The adjacency eigenvectors away from the two extreme values are eigenvectors of
the error matrix, with the same polynomial as in the four graph reductions. -/

namespace MooreGap.Cage.All
open Finset Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d h r s : ℕ} {M B b : ℝ} {a : ℝ → ℝ}
  {E : Matrix V V ℝ} {v : V → ℝ} {x : ℝ}

/-- The all-ones matrix and both bipartition matrices vanish on these vectors.
No simplicity hypothesis on the adjacency spectrum is needed. -/
theorem ErrorForm.mulVec (f : ErrorForm G d h s b a E) (reg : G.IsRegularOfDegree d)
    (ev : G.adjMatrix ℝ *ᵥ v = x • v) (hp : x ≠ (d : ℝ)) (hn : x ≠ -(d : ℝ)) :
    E *ᵥ v = (a x * (Roots.P ((d : ℝ) - 1) s x +
      b * Roots.P ((d : ℝ) - 1) (s - 1) x)) • v := by
  have herm : (G.adjMatrix ℝ).IsHermitian := isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  have hv : (1 : V → ℝ) ⬝ᵥ v = 0 := by
    by_contra ne
    exact hp (Bi.equal herm (Bi.positive reg) ev ne)
  have jv : allOnes V *ᵥ v = 0 := funext fun _ => hv
  cases f with
  | odd =>
    rw [E_odd, sub_mulVec, sub_mulVec, jv, Spectrum.mul_walk ev, Spectrum.mul_walk ev,
      one_mul, neg_one_mul, neg_smul, add_smul]
    abel
  | even =>
    rw [E_even, sub_mulVec, smul_mulVec, jv, smul_zero, Graph.Q, ← mulVec_mulVec,
      Spectrum.mul_walk ev, mulVec_smul, add_mulVec, smul_mulVec, one_mulVec, ev,
      ← add_smul, smul_smul, zero_mul, add_zero, zero_sub, neg_mul, neg_smul, mul_comm]
  | diam =>
    rw [E_diam, sub_mulVec, jv, sub_zero, add_mulVec, Spectrum.mul_walk ev,
      Spectrum.mul_walk ev, one_mul, one_mul, add_smul]
  | bip c =>
    have sv : Bi.signs c ⬝ᵥ v = 0 := by
      by_contra ne
      exact hn (Bi.equal herm (Bi.negative c reg) ev ne)
    rw [E_bip, EvenWalk.E, smul_mulVec, sub_mulVec, Bi.kill c _ hv sv, Spectrum.mul_walk ev,
      zero_sub, neg_one_smul ℝ, neg_neg, zero_mul, add_zero, one_mul]

/-- The row-sum bound controls every eigenvalue of the error matrix. -/
theorem ErrorData.eigenvalue_le [Nonempty V] (u : ErrorData G d h r M B)
    (ev : u.E *ᵥ v = x • v) (ne : v ≠ 0) : |x| ≤ M := by
  obtain ⟨i, _, top⟩ := exists_max_image univ (fun j => |v j|) univ_nonempty
  have pos : 0 < |v i| := by
    by_contra! bad
    exact ne (funext fun j => abs_nonpos_iff.mp ((top j (mem_univ _)).trans bad))
  have eq : x * v i = ∑ j, u.E i j * v j := (congrFun ev i).symm
  apply le_of_mul_le_mul_right _ pos
  rw [← abs_mul, eq]
  calc
    _ ≤ ∑ j, |u.E i j * v j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, u.E i j * |v i| := by
      refine sum_le_sum fun j hj => ?_
      rw [abs_mul, abs_of_nonneg (u.nonneg i j)]
      exact mul_le_mul_of_nonneg_left (top j hj) (u.nonneg i j)
    _ ≤ M * |v i| := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (u.row_sum_le i) pos.le

theorem ErrorData.poly_bound [Nonempty V] (u : ErrorData G d h r M B)
    (ev : G.adjMatrix ℝ *ᵥ v = x • v) (ne : v ≠ 0)
    (hp : x ≠ (d : ℝ)) (hn : x ≠ -(d : ℝ)) :
    |u.a x * (Roots.P ((d : ℝ) - 1) u.s x +
      u.b * Roots.P ((d : ℝ) - 1) (u.s - 1) x)| ≤ M :=
  u.eigenvalue_le (u.form.mulVec u.regular ev hp hn) ne

private theorem ErrorForm.alternatives (f : ErrorForm G d h s b a E) (x : ℝ) :
    (h - 1 ≤ s ∧ |a x| = 1 ∧ |b| ≤ 1) ∨
    (s = h - 1 ∧ a x = -((d : ℝ) + x) ∧ b = 0 ∧ E = E_even G d h) := by
  cases f <;> simp

open Filter in
/-- For large radii, only the even girth formula can have an outlier. Its distance
to minus the degree is at most the row bound divided by the growing walk polynomial. -/
theorem eventual_outlier {d : ℕ} (hd : 3 ≤ d) (M : ℝ) :
    ∀ᶠ h : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} {B : ℝ}
      (u : ErrorData G d h r M B) {v : V → ℝ} {x : ℝ},
      G.adjMatrix ℝ *ᵥ v = x • v → v ≠ 0 → x ≠ (d : ℝ) → x ≠ -(d : ℝ) →
      2 * Real.sqrt ((d : ℝ) - 1) ≤ |x| →
      u.E = E_even G d h ∧ u.s = h - 1 ∧
      |(d : ℝ) + x| ≤ M / (((u.s : ℝ) + 1) * Real.sqrt ((d : ℝ) - 1) ^ u.s) := by
  let t := Real.sqrt ((d : ℝ) - 1)
  have hz : 2 ≤ (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have ht : 1 < t := by
    have hs : t ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt (by linarith)
    nlinarith [show 0 ≤ t from Real.sqrt_nonneg _]
  have ht0 : 0 < t := by linarith
  have hc : 0 < 1 - 1 / t := sub_pos.mpr ((div_lt_iff₀ ht0).mpr (by linarith))
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt ht).eventually_gt_atTop (M / (1 - 1 / t)))
  filter_upwards [eventually_ge_atTop (n + 2)]
    with h hh V _ _ _ G _ r B u v x ev ne hp hm hx
  have poly := u.poly_bound ev ne hp hm
  rw [abs_mul] at poly
  rcases u.form.alternatives x with ⟨hs, ha, hb⟩ | ⟨hs, ha, hb, he⟩
  · rw [ha, one_mul] at poly
    have low := (outside_F_lower (b := u.b) hz hx (s := u.s) (by omega)).trans poly
    have big : M < (1 - 1 / t) * t ^ u.s :=
      (div_lt_iff₀' hc).mp (hn u.s (by omega))
    have cmp : 1 - 1 / t ≤ 1 - |u.b| / t :=
      sub_le_sub_left (div_le_div_of_nonneg_right hb ht0.le) _
    have scale : t ^ u.s ≤ ((u.s : ℝ) + 1) * t ^ u.s :=
      le_mul_of_one_le_left (pow_nonneg ht0.le _) (by simp)
    exact ((big.trans_le (mul_le_mul cmp scale (pow_nonneg ht0.le _) (hc.le.trans cmp))).not_ge
      low).elim
  · refine ⟨he, hs, ?_⟩
    rw [ha, hb, abs_neg, zero_mul, add_zero] at poly
    apply (le_div_iff₀ (show 0 < ((u.s : ℝ) + 1) * t ^ u.s by positivity)).mpr
    exact (mul_le_mul_of_nonneg_left (outside_P_lower (by linarith) hx u.s)
      (abs_nonneg _)).trans poly

end
end MooreGap.Cage.All
