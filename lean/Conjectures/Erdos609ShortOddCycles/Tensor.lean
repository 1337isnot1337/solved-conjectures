import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Projection
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Erdős 609: finite tensor products of coordinate matrices

This file contains the linear algebra of Section 1 of
`results/erdos-609-short-odd-cycles/PROOF.md`, written for matrices over coordinate index
types.  Tensor products of `k` operators are Kronecker products `kron M` acting on functions
`(ι → I) → ℝ`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Erdos609ShortOddCycles

open Matrix Finset

section Basic

variable {n : Type*} [Fintype n]

/-- Squared-operator-norm bound: `‖A v‖² ≤ r ‖v‖²` for every vector `v`. -/
def Bnd (A : Matrix n n ℝ) (r : ℝ) : Prop :=
  ∀ v : n → ℝ, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ r * (v ⬝ᵥ v)

theorem dot_self_nonneg (v : n → ℝ) : 0 ≤ v ⬝ᵥ v := by
  unfold dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- Weighted arithmetic-geometric mean inequality for dot products. -/
theorem two_mul_dot_le (u v : n → ℝ) {t : ℝ} (ht : 0 < t) :
    2 * (u ⬝ᵥ v) ≤ t * (u ⬝ᵥ u) + (v ⬝ᵥ v) / t := by
  unfold dotProduct
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := sq_nonneg (t * u i - v i)
  have : 2 * (u i * v i) * t ≤ t * (u i * u i) * t + v i * v i := by nlinarith
  calc 2 * (u i * v i) = (2 * (u i * v i) * t) / t := by field_simp
    _ ≤ (t * (u i * u i) * t + v i * v i) / t := by gcongr
    _ = t * (u i * u i) + v i * v i / t := by field_simp

theorem abs_dot_le (u v : n → ℝ) {t : ℝ} (ht : 0 < t) :
    |u ⬝ᵥ v| ≤ (t * (u ⬝ᵥ u) + (v ⬝ᵥ v) / t) / 2 := by
  rw [abs_le]
  constructor
  · have := two_mul_dot_le u (-v) ht
    simp only [dotProduct_neg, neg_dotProduct, neg_neg] at this
    linarith
  · have := two_mul_dot_le u v ht
    linarith

theorem abs_dot_le_one (u v : n → ℝ) : |u ⬝ᵥ v| ≤ ((u ⬝ᵥ u) + (v ⬝ᵥ v)) / 2 := by
  have := abs_dot_le u v one_pos
  simpa using this

theorem Bnd.mul {A B : Matrix n n ℝ} {r s : ℝ} (hA : Bnd A r) (hB : Bnd B s) (hr : 0 ≤ r) :
    Bnd (A * B) (r * s) := by
  intro v
  rw [← mulVec_mulVec]
  calc (A *ᵥ (B *ᵥ v)) ⬝ᵥ (A *ᵥ (B *ᵥ v)) ≤ r * ((B *ᵥ v) ⬝ᵥ (B *ᵥ v)) := hA _
    _ ≤ r * (s * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left (hB v) hr
    _ = r * s * (v ⬝ᵥ v) := by ring

theorem Bnd.mono {A : Matrix n n ℝ} {r s : ℝ} (hA : Bnd A r) (h : r ≤ s) : Bnd A s :=
  fun v => (hA v).trans (mul_le_mul_of_nonneg_right h (dot_self_nonneg v))

theorem Bnd.neg {A : Matrix n n ℝ} {r : ℝ} (hA : Bnd A r) : Bnd (-A) r := by
  intro v
  simpa [neg_mulVec] using hA v

variable [DecidableEq n]

theorem bnd_one : Bnd (1 : Matrix n n ℝ) 1 := by
  intro v; simp

/-- For a symmetric idempotent `P`, `‖P v‖² = v ⬝ P v`. -/
theorem proj_dot {P : Matrix n n ℝ} (hs : Pᵀ = P) (hi : P * P = P) (v : n → ℝ) :
    (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
  rw [dotProduct_mulVec, ← hs, vecMul_transpose, mulVec_mulVec, hs, hi, dotProduct_comm]

theorem bnd_proj {P : Matrix n n ℝ} (hs : Pᵀ = P) (hi : P * P = P) : Bnd P 1 := by
  intro v
  have h1 := proj_dot hs hi v
  have h2 := two_mul_dot_le v (P *ᵥ v) one_pos
  rw [← h1] at h2
  linarith

end Basic

/-! ## Kronecker products over a coordinate set -/

section Kron

variable {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]

/-- Tensor product of the matrices `M i`, acting on `(ι → I) → ℝ`. -/
def kron (M : ι → Matrix I I ℝ) : Matrix (ι → I) (ι → I) ℝ :=
  fun f g => ∏ i, M i (f i) (g i)

theorem kron_mul (M N : ι → Matrix I I ℝ) : kron M * kron N = kron (fun i => M i * N i) := by
  ext f h
  simp only [kron, mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.prod_mul_distrib]

theorem kron_transpose (M : ι → Matrix I I ℝ) : (kron M)ᵀ = kron (fun i => (M i)ᵀ) := by
  ext f g
  simp [kron, transpose_apply]

theorem kron_one : kron (fun _ : ι => (1 : Matrix I I ℝ)) = 1 := by
  ext f g
  simp only [kron, one_apply]
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, forall_const, Finset.prod_const_one]
  by_cases h : f = g
  · simp [h]
  · have h' : ¬ ∀ i, f i = g i := fun h' => h (funext h')
    simp [h, h']

theorem kron_eq_zero {M : ι → Matrix I I ℝ} (j : ι) (h : M j = 0) : kron M = 0 := by
  ext f g
  simp only [kron, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h])

theorem kron_congr {M N : ι → Matrix I I ℝ} (h : ∀ i, M i = N i) : kron M = kron N := by
  rw [funext h]

/-- Splitting of coordinates at `j`. -/
abbrev splitE (j : ι) : (ι → I) ≃ I × ({i // i ≠ j} → I) := Equiv.funSplitAt j I

theorem splitE_symm_apply_self (j : ι) (c : I) (g : {i // i ≠ j} → I) :
    (splitE j).symm (c, g) j = c := by
  simp [splitE, Equiv.funSplitAt, Equiv.piSplitAt]

theorem splitE_symm_apply_ne (j : ι) (c : I) (g : {i // i ≠ j} → I) (i : {i // i ≠ j}) :
    (splitE j).symm (c, g) i = g i := by
  simp [splitE, Equiv.funSplitAt, Equiv.piSplitAt, i.2]

theorem sum_split {β : Type*} [AddCommMonoid β] (j : ι) (F : (ι → I) → β) :
    ∑ f, F f = ∑ c : I, ∑ g : {i // i ≠ j} → I, F ((splitE j).symm (c, g)) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (splitE j) F _ (fun f => by
    rw [Equiv.symm_apply_apply])).trans rfl

theorem kron_split (M : ι → Matrix I I ℝ) (j : ι) (c c' : I) (g g' : {i // i ≠ j} → I) :
    kron M ((splitE j).symm (c, g)) ((splitE j).symm (c', g')) =
      M j c c' * ∏ i : {i // i ≠ j}, M i (g i) (g' i) := by
  simp only [kron]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ j]
  simp only [splitE_symm_apply_self, splitE_symm_apply_ne]

theorem kron_one_apply_sub (j : ι) (g g' : {i // i ≠ j} → I) :
    (∏ i : {i // i ≠ j}, (1 : Matrix I I ℝ) (g i) (g' i)) = if g = g' then 1 else 0 := by
  have := congrFun (congrFun (kron_one (ι := {i // i ≠ j}) (I := I)) g) g'
  simpa [kron, one_apply] using this

theorem kron_update_one_mulVec (A : Matrix I I ℝ) (j : ι) (v : (ι → I) → ℝ) (c : I)
    (g : {i // i ≠ j} → I) :
    (kron (Function.update (fun _ => (1 : Matrix I I ℝ)) j A) *ᵥ v) ((splitE j).symm (c, g)) =
      ∑ c', A c c' * v ((splitE j).symm (c', g)) := by
  simp only [mulVec, dotProduct]
  rw [sum_split j]
  refine Finset.sum_congr rfl fun c' _ => ?_
  simp only [kron_split, Function.update_self]
  have hne : ∀ (i : {i // i ≠ j}) (b b' : I),
      Function.update (fun _ => (1 : Matrix I I ℝ)) j A i b b' = (1 : Matrix I I ℝ) b b' := by
    intro i b b'
    rw [Function.update_of_ne i.2]
  simp only [hne, kron_one_apply_sub]
  simp [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

theorem bnd_kron_update_one {A : Matrix I I ℝ} {r : ℝ} (hA : Bnd A r) (j : ι) :
    Bnd (kron (Function.update (fun _ => (1 : Matrix I I ℝ)) j A)) r := by
  intro v
  have h1 : (kron (Function.update (fun _ => (1 : Matrix I I ℝ)) j A) *ᵥ v) ⬝ᵥ
      (kron (Function.update (fun _ => (1 : Matrix I I ℝ)) j A) *ᵥ v) =
      ∑ g : {i // i ≠ j} → I, (A *ᵥ fun c => v ((splitE j).symm (c, g))) ⬝ᵥ
        (A *ᵥ fun c => v ((splitE j).symm (c, g))) := by
    conv_lhs => rw [dotProduct, sum_split j]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [kron_update_one_mulVec]
    rfl
  have h2 : v ⬝ᵥ v = ∑ g : {i // i ≠ j} → I, (fun c => v ((splitE j).symm (c, g))) ⬝ᵥ
      (fun c => v ((splitE j).symm (c, g))) := by
    conv_lhs => rw [dotProduct, sum_split j]
    rw [Finset.sum_comm]
    rfl
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun g _ => hA _

theorem kron_factor (M : ι → Matrix I I ℝ) (j : ι) :
    kron M = kron (Function.update (fun _ => (1 : Matrix I I ℝ)) j (M j)) *
      kron (Function.update M j 1) := by
  rw [kron_mul]
  refine kron_congr fun i => ?_
  by_cases h : i = j
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem bnd_kron (S : Finset ι) : ∀ (M : ι → Matrix I I ℝ) (r : ι → ℝ), (∀ i ∉ S, M i = 1) →
    (∀ i ∈ S, Bnd (M i) (r i)) → (∀ i ∈ S, 0 ≤ r i) → Bnd (kron M) (∏ i ∈ S, r i) := by
  induction S using Finset.induction_on with
  | empty =>
    intro M r h1 _ _
    have : M = fun _ => 1 := funext fun i => h1 i (Finset.notMem_empty i)
    subst this
    rw [kron_one, Finset.prod_empty]
    exact bnd_one
  | insert j S hj ih =>
    intro M r h1 h2 h3
    rw [kron_factor M j, Finset.prod_insert hj]
    refine Bnd.mul (bnd_kron_update_one (h2 j (Finset.mem_insert_self j S)) j) ?_
      (h3 j (Finset.mem_insert_self j S))
    refine ih _ r ?_ ?_ ?_
    · intro i hi
      by_cases h : i = j
      · subst h; simp
      · rw [Function.update_of_ne h]
        exact h1 i (by simp [h, hi])
    · intro i hi
      have : i ≠ j := fun h => hj (h ▸ hi)
      rw [Function.update_of_ne this]
      exact h2 i (Finset.mem_insert_of_mem hi)
    · intro i hi
      exact h3 i (Finset.mem_insert_of_mem hi)

/-- Quadratic form of a Kronecker product after splitting at `j`. -/
theorem quad_split (M : ι → Matrix I I ℝ) (j : ι) (v : (ι → I) → ℝ) :
    v ⬝ᵥ (kron M *ᵥ v) = ∑ c, ∑ g : {i // i ≠ j} → I, ∑ c', ∑ g' : {i // i ≠ j} → I,
      v ((splitE j).symm (c, g)) * (M j c c' * ∏ i : {i // i ≠ j}, M i (g i) (g' i)) *
        v ((splitE j).symm (c', g')) := by
  simp only [dotProduct, mulVec]
  rw [sum_split j]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun g _ => ?_
  rw [sum_split j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g' _ => ?_
  rw [kron_split]
  ring

/-- One step of the normalized partial trace estimate. -/
theorem partial_trace_step {V : Type*} [Fintype V] (R : V → ι → Matrix I I ℝ) (j : ι)
    (Ωs : Finset I) (hΩ : 0 < Ωs.card)
    (htr : ∀ x, ∑ a ∈ Ωs, R x j a a = (Ωs.card : ℝ) / 2) (c : ℝ)
    (hc : ∀ v, ∑ x, v ⬝ᵥ (kron (R x) *ᵥ v) ≤ c * (v ⬝ᵥ v)) (v : (ι → I) → ℝ) :
    ∑ x, v ⬝ᵥ (kron (Function.update (R x) j 1) *ᵥ v) ≤ 2 * c * (v ⬝ᵥ v) := by
  classical
  -- coordinates of `v`
  set vv : I → ({i // i ≠ j} → I) → ℝ := fun a g => v ((splitE j).symm (a, g)) with hvv
  set K : V → ({i // i ≠ j} → I) → ({i // i ≠ j} → I) → ℝ :=
    fun x g g' => ∏ i : {i // i ≠ j}, R x i (g i) (g' i) with hK
  set q : V → I → ℝ := fun x a => ∑ g, ∑ g', vv a g * K x g g' * vv a g' with hq
  -- test vectors
  let w : I → I → (ι → I) → ℝ := fun a b f =>
    if (splitE j f).1 = b then vv a (splitE j f).2 else 0
  have hw : ∀ a b c g, w a b ((splitE j).symm (c, g)) = if c = b then vv a g else 0 := by
    intro a b c g
    simp only [w, Equiv.apply_symm_apply]
  have hQw : ∀ x a b, w a b ⬝ᵥ (kron (R x) *ᵥ w a b) = R x j b b * q x a := by
    intro x a b
    rw [quad_split _ j]
    simp only [hw]
    simp only [ite_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
    simp only [ite_true]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
    simp only [ite_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g' _ => ?_
    simp only [hK]
    ring
  have hww : ∀ a b, w a b ⬝ᵥ w a b = ∑ g, vv a g * vv a g := by
    intro a b
    rw [dotProduct, sum_split j]
    simp only [hw]
    rw [Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
    simp
  have hvsq : v ⬝ᵥ v = ∑ a, ∑ g, vv a g * vv a g := by
    rw [dotProduct, sum_split j]
  have hQ' : ∀ x, v ⬝ᵥ (kron (Function.update (R x) j 1) *ᵥ v) = ∑ a, q x a := by
    intro x
    rw [quad_split _ j]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Function.update_self]
    have hne : ∀ (i : {i // i ≠ j}) (b b' : I),
        Function.update (R x) j 1 i b b' = R x i b b' := by
      intro i b b'
      rw [Function.update_of_ne i.2]
    simp only [hne, one_apply]
    simp only [hq]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    simp [hK, hvv]
  -- apply the hypothesis to every test vector and sum
  have key : ∀ a b, ∑ x, R x j b b * q x a ≤ c * ∑ g, vv a g * vv a g := by
    intro a b
    have := hc (w a b)
    simp only [hQw, hww] at this
    exact this
  have key2 : ∀ a, ((Ωs.card : ℝ) / 2) * ∑ x, q x a ≤ (Ωs.card : ℝ) * (c * ∑ g, vv a g * vv a g) := by
    intro a
    have hsum := Finset.sum_le_sum (s := Ωs) fun b _ => key a b
    rw [Finset.sum_comm] at hsum
    simp only [← Finset.sum_mul, htr, Finset.sum_const, nsmul_eq_mul] at hsum
    rw [Finset.mul_sum]
    simpa [Finset.mul_sum, mul_assoc] using hsum
  have hsumA := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset I)) => key2 a
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsumA
  have hpos : (0 : ℝ) < Ωs.card := by exact_mod_cast hΩ
  simp only [hQ']
  rw [Finset.sum_comm, hvsq]
  have : (Ωs.card : ℝ) / 2 * (∑ a, ∑ x, q x a) ≤ (Ωs.card : ℝ) * (c * ∑ a, ∑ g, vv a g * vv a g) := by
    rw [Finset.mul_sum] at hsumA ⊢
    simpa [Finset.mul_sum] using hsumA
  nlinarith

/-- The normalized partial trace estimate over a set `S` of coordinates. -/
theorem partial_trace {V : Type*} [Fintype V] (P : ι → V → Matrix I I ℝ)
    (Ωs : Finset I) (hΩ : 0 < Ωs.card)
    (htr : ∀ i x, ∑ a ∈ Ωs, P i x a a = (Ωs.card : ℝ) / 2) (c : ℝ)
    (hc : ∀ v, ∑ x, v ⬝ᵥ (kron (fun i => P i x) *ᵥ v) ≤ c * (v ⬝ᵥ v)) (S : Finset ι) :
    ∀ v, ∑ x, v ⬝ᵥ (kron (fun i => if i ∈ S then 1 else P i x) *ᵥ v) ≤
      2 ^ S.card * c * (v ⬝ᵥ v) := by
  induction S using Finset.induction_on with
  | empty => intro v; simpa using hc v
  | insert j S hj ih =>
    intro v
    have h := partial_trace_step (fun x i => if i ∈ S then 1 else P i x) j Ωs hΩ
      (fun x => by simpa [hj] using htr j x) _ ih v
    have heq : ∀ x, Function.update (fun i => if i ∈ S then (1 : Matrix I I ℝ) else P i x) j 1 =
        fun i => if i ∈ insert j S then 1 else P i x := by
      intro x
      funext i
      by_cases hij : i = j
      · subst hij; simp
      · rw [Function.update_of_ne hij]; simp [hij]
    simp only [heq] at h
    rw [Finset.card_insert_of_notMem hj, pow_succ]
    linarith

theorem prod_ite_mem_split {β : Type*} [CommMonoid β] (S : Finset ι) (a b : ι → β) :
    (∏ i, if i ∈ S then a i else b i) = (∏ i ∈ S, a i) * ∏ i ∈ Sᶜ, b i := by
  rw [← Finset.prod_mul_prod_compl S]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by simp [hi]
  · exact Finset.prod_congr rfl fun i hi => by simp [Finset.mem_compl.mp hi]

/-- Expansion of a tensor product of sums. -/
theorem kron_add (X Y : ι → Matrix I I ℝ) :
    kron (fun i => X i + Y i) = ∑ S : Finset ι, kron (fun i => if i ∈ S then X i else Y i) := by
  ext f g
  simp only [kron, Matrix.add_apply, Matrix.sum_apply]
  rw [Fintype.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  have := prod_ite_mem_split S (fun i => X i (f i) (g i)) (fun i => Y i (f i) (g i))
  rw [← this]
  exact Finset.prod_congr rfl fun i _ => by split_ifs <;> rfl

theorem kron_symm {M : ι → Matrix I I ℝ} (h : ∀ i, (M i)ᵀ = M i) : (kron M)ᵀ = kron M := by
  rw [kron_transpose]; exact kron_congr h

theorem kron_idem {M : ι → Matrix I I ℝ} (h : ∀ i, M i * M i = M i) : kron M * kron M = kron M := by
  rw [kron_mul]; exact kron_congr h

theorem trace_kron (M : ι → Matrix I I ℝ) : (kron M).trace = ∏ i, (M i).trace := by
  simp only [trace, Matrix.diag, kron]
  rw [Fintype.prod_sum]

end Kron

section Rank

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem finrank_range_eq_trace (M : Matrix n n ℝ) (h : M * M = M) :
    (Module.finrank ℝ (LinearMap.range (Matrix.toLin' M)) : ℝ) = M.trace := by
  have hi : IsIdempotentElem (Matrix.toLin' M) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  rw [← Matrix.trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ hi).trace]

end Rank

end Erdos609ShortOddCycles
