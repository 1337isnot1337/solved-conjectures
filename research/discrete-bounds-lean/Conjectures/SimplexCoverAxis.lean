import Conjectures.SimplexCoverSigns

/-!
# The midpoint axis

If the signs agree only at i, the midpoint has absolute coordinate one at
i and one eighth elsewhere. The two full corners have the same projection
onto this axis.
-/
open Finset
open scoped RealInnerProductSpace
namespace SimplexSphereCover
noncomputable section

variable {s r : Fin 4 → Bool} {i : Fin 4}

def OppositeExcept (i : Fin 4) (s r : Fin 4 → Bool) : Prop :=
  s i = r i ∧ ∀ j, j ≠ i → s j ≠ r j

lemma OppositeExcept.symm (h : OppositeExcept i s r) : OppositeExcept i r s :=
  ⟨h.1.symm, fun j hj ↦ (h.2 j hj).symm⟩

lemma sign_opposite {a b : Bool} (h : a ≠ b) : signVal b = -signVal a := by
  cases a <;> cases b <;> simp_all [signVal]

lemma OppositeExcept.parity (h : OppositeExcept i s r) : signParity r = -signParity s := by
  have e (j) : signVal (r j) = if j = i then signVal (s j) else -signVal (s j) := by
    split
    · subst j; rw [h.1]
    · exact sign_opposite (h.2 j ‹_›)
  unfold signParity
  simp_rw [e]
  fin_cases i <;> norm_num

def axis (s r : Fin 4 → Bool) : Euc 4 := (1/2:ℝ) • (cubeCorner s + cubeCorner r)

lemma axis_swap (s r : Fin 4 → Bool) : axis s r = axis r s := by unfold axis; rw [add_comm]

lemma OppositeExcept.center (h : OppositeExcept i s r) : axis s r i = signVal (s i) := by
  simp only [axis, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, cubeCorner_apply, h.parity, ← h.1]
  ring

lemma OppositeExcept.off_center (h : OppositeExcept i s r) {j : Fin 4} (hj : j ≠ i) :
    axis s r j ^ 2 = 1/64 := by
  have val : axis s r j = signVal (s j) * cubeTau * signParity s * cubeEta j := by
    simp only [axis, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, cubeCorner_apply, h.parity,
      sign_opposite (h.2 j hj)]
    ring
  rw [val, mul_pow, mul_pow, mul_pow, signVal_sq, signParity_sq, cubeEta_sq, cubeTau]
  norm_num

lemma OppositeExcept.norm_sq (h : OppositeExcept i s r) : ‖axis s r‖^2 = 67/64 := by
  let v := axis s r
  have he : ‖axis s r‖^2 = ∑ j, v j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_fin4, Fin.sum_univ_four]
    unfold v
    ring
  have e : (∑ j ∈ univ.erase i, v j ^ 2) = ∑ _j ∈ univ.erase i, (1/64:ℝ) :=
    sum_congr rfl fun j hj ↦ h.off_center (mem_erase.mp hj).1
  rw [he, ← add_sum_erase univ _ (mem_univ i), e, sum_const,
    card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  unfold v
  rw [h.center, signVal_sq]
  norm_num

lemma OppositeExcept.nonzero (h : OppositeExcept i s r) : axis s r ≠ 0 := by
  intro e
  have eq := h.norm_sq
  rw [e, norm_zero] at eq
  norm_num at eq

lemma OppositeExcept.cross (h : OppositeExcept i s r) :
    ⟪cubeCorner s, cubeCorner r⟫ = -(63/32) := by
  have he := h.norm_sq
  rw [axis, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_add_sq_real,
    cubeCorner_norm_sq, cubeCorner_norm_sq, cubeTau] at he
  linarith

lemma OppositeExcept.proj_full (h : OppositeExcept i s r) :
    ⟪axis s r, cubeCorner s⟫ = 67/64 := by
  rw [axis, inner_smul_left, conj_trivial, inner_add_left, real_inner_self_eq_norm_sq,
    cubeCorner_norm_sq, cubeTau, h.symm.cross]
  norm_num

lemma OppositeExcept.proj_partial (h : OppositeExcept i s r)
    {M : Finset (Fin 4)} (hi : i ∈ M) (hp : M ≠ univ) :
    3/4 ≤ ⟪axis s r, partialCorner s M⟫ := by
  obtain ⟨j,hj,hv⟩ := partial_other s hi hp
  have off (k) (hk : k ≠ i) : |axis s r k| ≤ 1/8 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs, h.off_center hk]
    norm_num
  have b := inner_four_lower (axis s r) (partialCorner s M) hj (-(1/8*1))
    (fun k hk _ ↦ mul_lower_abs (off k hk) (partial_abs s M k))
  rw [h.center, partial_anchor s hi, hv, mul_zero] at b
  linarith

end
end SimplexSphereCover
