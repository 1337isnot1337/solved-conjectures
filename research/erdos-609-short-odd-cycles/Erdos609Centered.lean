import Conjectures.Erdos609ShortOddCycles.Dimension
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Subtracting the diagonal in each partial Gram matrix

We reuse the tensor expansion, partial trace and final rank count of the
published proof. For each nonempty set of removed colours, the Gram matrix
on the remaining colours is positive with norm at most C. Its off-diagonal
part costs C - 1 when C ≥ 2. Polarization gives this estimate directly.
-/

namespace Erdos609ShortOddCycles
open Matrix Finset

variable {ι I V : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  [Fintype V] [DecidableEq V]

section Centered

variable (P : ι → V → Matrix I I ℝ) (hPs : ∀ i x, (P i x)ᵀ = P i x)
  (hPi : ∀ i x, P i x * P i x = P i x)

include hPs hPi

private lemma centered_pair (S : Finset ι) {C : ℝ} (hC : 2 ≤ C)
    (hQ : ∀ v, ∑ x, v ⬝ᵥ (Qs P S x *ᵥ v) ≤ C * (v ⬝ᵥ v))
    (u v : V → (ι → I) → ℝ)
    (hu : ∀ x, Qs P S x *ᵥ u x = u x) (hv : ∀ x, Qs P S x *ᵥ v x = v x)
    {B : ℝ} (ha : ∑ x, u x ⬝ᵥ u x ≤ B) (hb : ∑ x, v x ⬝ᵥ v x ≤ B) :
    |(∑ x, u x) ⬝ᵥ (∑ x, v x) - ∑ x, u x ⬝ᵥ v x| ≤ (C - 1) * B := by
  have hsq (a : V → (ι → I) → ℝ) (hfix : ∀ x, Qs P S x *ᵥ a x = a x) :
      |(∑ x, a x) ⬝ᵥ (∑ x, a x) - ∑ x, a x ⬝ᵥ a x| ≤
        (C - 1) * ∑ x, a x ⬝ᵥ a x := by
    have h := sum_proj_bound P hPs hPi S (by linarith : 0 < C) hQ a
    simp only [hfix] at h
    have hn : 0 ≤ ∑ x, a x ⬝ᵥ a x := sum_nonneg fun _ _ => dot_self_nonneg _
    exact abs_le.mpr ⟨by nlinarith [dot_self_nonneg (∑ x, a x)], by linarith⟩
  have hp := hsq (fun x => u x + v x) (by simp only [mulVec_add, hu, hv, implies_true])
  have hm := hsq (fun x => u x - v x) (by simp only [mulVec_sub, hu, hv, implies_true])
  have hp' (x) := dotProduct_comm (v x) (u x)
  simp only [sum_add_distrib, sum_sub_distrib, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, hp', dotProduct_comm (∑ x, v x) (∑ x, u x)] at hp hm
  have h := mul_le_mul_of_nonneg_left (add_le_add ha hb) (by linarith : 0 ≤ C - 1)
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hp).1, (abs_le.mp hp).2,
    (abs_le.mp hm).1, (abs_le.mp hm).2, h]

/-- The error bound when c bounds the original frame. -/
private noncomputable def gap (c : ℝ) := c * (399 / 625) - 7 / 25

omit hPs hPi in
private lemma sum_centered_cost (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hs : ∑ i, r i ≤ 617 / 2500) {c : ℝ} (hc : 2 ≤ c) :
    ∑ S ∈ ({∅}ᶜ : Finset (Finset ι)), (2 ^ S.card * c - 1) * ∏ i ∈ S, r i ≤ gap c := by
  have h (S : Finset ι) :
      (2 ^ S.card * c - 1) * ∏ i ∈ S, r i = c * (∏ i ∈ S, 2 * r i) - ∏ i ∈ S, r i := by
    rw [Finset.prod_mul_distrib, prod_const]
    ring
  simp only [h, sum_sub_distrib, ← Finset.mul_sum, sum_ne_empty_prod]
  set A := ∏ i, (1 + r i)
  have hA : A ≤ 32 / 25 := by
    have he := Real.exp_bound' (x := 617 / 2500) (by norm_num) (by norm_num)
      (n := 5) (by decide)
    norm_num [sum_range_succ, Nat.factorial] at he
    refine le_trans ?_ ((Real.exp_le_exp.mpr hs).trans (by linarith : Real.exp _ ≤ 32 / 25))
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun i _ => by linarith [hr i])
      (fun i _ => by linarith [Real.add_one_le_exp (r i)])
  have h0 : 0 ≤ A := prod_nonneg (fun i _ => by linarith [hr i])
  have hB : ∏ i, (1 + 2 * r i) ≤ A ^ 2 := by
    rw [show A ^ 2 = ∏ i, (1 + r i) ^ 2 from (prod_pow _ _ _).symm]
    exact prod_le_prod₀ (fun i _ => by linarith [hr i])
      (fun i _ => by nlinarith [sq_nonneg (r i)])
  have hf : 0 ≤ c * (32 / 25 + A) - 1 := by nlinarith
  unfold gap
  linarith [mul_nonneg (sub_nonneg.mpr hA) hf, mul_le_mul_of_nonneg_left hB
    (by linarith : 0 ≤ c)]

private lemma centered_gram (α β : ι → V → Matrix I I ℝ) (r : ι → V → ℝ)
    (hα : ∀ i x, Bnd (α i x) (r i x)) (hβ : ∀ i x, Bnd (β i x) (r i x))
    (hr : ∀ i x, 0 ≤ r i x) (hs : ∀ x, ∑ i, r i x ≤ 617 / 2500)
    (Ωs : Finset I) (hΩ : 0 < Ωs.card)
    (htr : ∀ i x, ∑ a ∈ Ωs, P i x a a = (Ωs.card : ℝ) / 2)
    (hoff : ∀ x y, x ≠ y → Lf P α β x y = 0) {c : ℝ} (hc : 2 ≤ c) (hv : Valid P c)
    (w : V → (ι → I) → ℝ) (hw : ∀ x, Pk P x *ᵥ w x = w x) :
    |(∑ x, w x) ⬝ᵥ (∑ x, w x) - ∑ x, w x ⬝ᵥ w x| ≤ gap c * ∑ x, w x ⬝ᵥ w x := by
  let U (γ : ι → V → Matrix I I ℝ) (S : Finset ι) (x : V) :=
    Qs P S x *ᵥ (As γ S x *ᵥ w x)
  let E (S : Finset ι) := (∑ x, U α S x) ⬝ᵥ (∑ x, U β S x) - ∑ x, U α S x ⬝ᵥ U β S x
  have hzero : ∑ S, E S = 0 := by
    unfold E U
    rw [sum_sub_distrib, ← sum_expand P hPs hPi α β hoff w hw, Finset.sum_comm
      (s := (univ : Finset (Finset ι))) (t := (univ : Finset V))]
    simp only [pair_expand P hPs hPi α β _ _ _ _ (hw _) (hw _), sub_self]
  rw [Fintype.sum_eq_add_sum_compl (∅ : Finset ι)] at hzero
  have hid : (∑ x, w x) ⬝ᵥ (∑ x, w x) - ∑ x, w x ⬝ᵥ w x =
      -∑ S ∈ ({∅}ᶜ : Finset (Finset ι)), E S := by
    simpa only [E, U, Qs_empty P hPs hPi, As_empty, one_mulVec, hw] using
      eq_neg_of_add_eq_zero_left hzero
  rw [hid, abs_neg]
  have hbound (S : Finset ι) : |E S| ≤
      ∑ x, ((2 ^ S.card * c - 1) * ∏ i ∈ S, r i x) * (w x ⬝ᵥ w x) := by
    have hC : 2 ≤ 2 ^ S.card * c :=
      hc.trans (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num)))
    have hfix (γ : ι → V → Matrix I I ℝ) (x) : Qs P S x *ᵥ U γ S x = U γ S x := by
      unfold U
      rw [mulVec_mulVec, Qs_idem P hPs hPi]
    simp_rw [mul_assoc (2 ^ S.card * c - 1)]
    rw [← Finset.mul_sum]
    exact centered_pair P hPs hPi S hC (partial_trace P Ωs hΩ htr c hv S)
      (U α S) (U β S) (hfix α) (hfix β)
      (sum_le_sum fun x _ => QA_bnd P hPs hPi α r hα hr S x (w x))
      (sum_le_sum fun x _ => QA_bnd P hPs hPi β r hβ hr S x (w x))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun S _ => hbound S).trans ?_)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_centered_cost _ (fun i => hr i x) (hs x) hc)
    (dot_self_nonneg _)

omit hPs hPi in
/-- The centered estimate permits a total cost of 617/2500 per vertex. -/
theorem card_le_of_centered_factorization (adj : ι → V → V → Prop)
    (hcover : ∀ x y, x ≠ y → ∃ i, adj i x y) (Ωs : Finset I) (hΩ : 0 < Ωs.card)
    (P α β : ι → V → Matrix I I ℝ) (r : ι → V → ℝ)
    (hPs : ∀ i x, (P i x)ᵀ = P i x) (hPi : ∀ i x, P i x * P i x = P i x)
    (hPsupp : ∀ i x a b, a ∉ Ωs → P i x a b = 0)
    (htr : ∀ i x, ∑ a ∈ Ωs, P i x a a = (Ωs.card : ℝ) / 2)
    (hedge : ∀ i x y, adj i x y → P i x * (α i x)ᵀ * β i y * P i y = P i x * P i y)
    (hα : ∀ i x, Bnd (α i x) (r i x)) (hβ : ∀ i x, Bnd (β i x) (r i x))
    (hr0 : ∀ i x, 0 ≤ r i x) (hr : ∀ x, ∑ i, r i x ≤ 617 / 2500) :
    Fintype.card V ≤ 2 ^ Fintype.card ι := by
  classical
  set α' : ι → V → Matrix I I ℝ := fun i x => -α i x with hα'def
  have hα' : ∀ i x, Bnd (α' i x) (r i x) := fun i x => (hα i x).neg
  have hoff : ∀ x y, x ≠ y → Lf P α' β x y = 0 := by
    intro x y hxy
    obtain ⟨i, hi⟩ := hcover x y hxy
    refine kron_eq_zero i ?_
    simp only [hα'def, transpose_neg, Matrix.mul_neg, Matrix.neg_mul, hedge i x y hi,
      neg_add_cancel]
  -- an initial frame bound
  set K : ℝ := Fintype.card V + 1 with hK
  have hK0 : 0 < K := by positivity
  have hval0 : Valid P K := by
    intro v
    have : ∀ x, v ⬝ᵥ (Pk P x *ᵥ v) ≤ v ⬝ᵥ v := by
      intro x
      rw [← proj_dot (Pk_symm P hPs hPi x) (Pk_idem P hPs hPi x)]
      simpa using bnd_proj (Pk_symm P hPs hPi x) (Pk_idem P hPs hPi x) v
    refine (Finset.sum_le_sum fun x _ => this x).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hK]
    nlinarith [dot_self_nonneg v]
  have improve (c : ℝ) (hc : 2 ≤ c) (hv : Valid P c) : Valid P (1 + gap c) := by
    intro v
    let z (x : V) := Pk P x *ᵥ v
    have hz (x) : Pk P x *ᵥ z x = z x := by
      simp only [z, mulVec_mulVec, Pk_idem P hPs hPi]
    have h := centered_gram P hPs hPi α' β r hα' hβ hr0 hr Ωs hΩ htr hoff hc hv z hz
    set Z := ∑ x, z x ⬝ᵥ z x
    set u := ∑ x, z x
    have hZv : ∑ x, v ⬝ᵥ (Pk P x *ᵥ v) = Z := by
      simp only [Z, z, proj_dot (Pk_symm P hPs hPi _) (Pk_idem P hPs hPi _)]
    have hZu : Z = v ⬝ᵥ u := by rw [← hZv, show u = ∑ x, z x from rfl, dotProduct_sum]
    have hC : 0 < 1 + gap c := by unfold gap; linarith
    have hd : u ⬝ᵥ u / (1 + gap c) ≤ Z := by
      rw [div_le_iff₀ hC]
      linarith [(abs_le.mp h).2]
    rw [hZv]
    linarith [two_mul_dot_le v u hC]
  have hiter : ∀ m : ℕ, Valid P (2 + K / (3 / 2) ^ m) := by
    intro m
    induction m with
    | zero => exact hval0.mono (by norm_num)
    | succ m ih =>
      have hpos : 0 < K / (3 / 2) ^ m := by positivity
      refine (improve _ (by linarith) ih).mono ?_
      unfold gap
      rw [pow_succ, show K / ((3 / 2) ^ m * (3 / 2)) = K / (3 / 2) ^ m * (2 / 3) by ring]
      linarith
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (500 * K) (by norm_num : (1 : ℝ) < 3 / 2)
  have hsmall : K / (3 / 2) ^ m < 1 / 500 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  set c := 2 + K / (3 / 2) ^ m
  have hc : 2 ≤ c := le_add_of_nonneg_right (by positivity)
  have hlt : gap c < 1 := by unfold gap c; linarith
  apply card_le_of_kernel Ωs hΩ P hPs hPi hPsupp htr
  intro w hw hsum
  have h := centered_gram P hPs hPi α' β r hα' hβ hr0 hr Ωs hΩ htr hoff hc (hiter m) w hw
  have hn : 0 ≤ ∑ x, w x ⬝ᵥ w x := sum_nonneg fun _ _ => dot_self_nonneg _
  rw [hsum, zero_dotProduct, zero_sub, abs_neg, abs_of_nonneg hn] at h
  have hz : ∑ x, w x ⬝ᵥ w x = 0 := by nlinarith
  exact fun x => dotProduct_self_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg fun y _ => dot_self_nonneg (w y)).mp hz x (mem_univ x))

end Centered
end Erdos609ShortOddCycles
