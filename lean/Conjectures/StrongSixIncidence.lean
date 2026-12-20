import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Matrix incidences for the strong six-cycle construction

For each nonzero frequency, summing a product of two phases over the
entire matrix space detects equality of the projected slopes. The
projection fiber bounds then control the discrepancy uniformly over
both label functions.
-/

namespace StrongSixShift
open Finset Matrix
open scoped Classical ComplexConjugate
noncomputable section

variable {K I J F : Type} [Field F] [Fintype K] [Fintype I] [Fintype J]

def pairing (X Y : Matrix K J F) := ∑ i, ∑ j, X i j * Y i j

private theorem pairing_add (X Y Z : Matrix K J F) :
    pairing (X+Y) Z = pairing X Z + pairing Y Z := by
  simp [pairing,add_mul,sum_add_distrib]

private theorem pairing_sub (X Y Z : Matrix K J F) :
    pairing (X-Y) Z = pairing X Z - pairing Y Z := by
  simp [pairing,sub_mul,sum_sub_distrib]

private theorem pairing_mul (X : Matrix K I F) (S : Matrix I J F) (H : Matrix K J F) :
    pairing (X*S) H = pairing X (H*Sᵀ) := by
  unfold pairing
  refine sum_congr rfl (fun k _ => ?_)
  simp only [mul_apply,transpose_apply,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

variable [Fintype F] {χ : AddChar F ℂ}

/-- Orthogonality in all entries of a matrix over a finite field. -/
theorem matrix_orthogonal (hχ : χ ≠ 1) (D : Matrix K J F) :
    ∑ H : Matrix K J F, χ (pairing D H) =
      if D = 0 then (Fintype.card (Matrix K J F) : ℂ) else 0 := by
  by_cases hd : D = 0
  · simp [hd,pairing]
  rw [ite_eq_right hd]
  obtain ⟨i,j,hij⟩ : ∃ i j, D i j ≠ 0 := by
    by_contra! h
    exact hd (Matrix.ext fun i j => h i j)
  obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp hχ
  let V : Matrix K J F := Matrix.of fun k l =>
    if k = i then (if l = j then a / D i j else 0) else 0
  have hv : pairing D V = a := by
    simp [pairing,V,mul_ite]
    exact mul_div_cancel₀ _ hij
  apply eq_zero_of_mul_eq_self_left ha
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft V) _ _ (fun H => ?_)
  change χ a * χ (pairing D H) = χ (pairing D (V+H))
  rw [← AddChar.map_add_eq_mul,← hv]
  simp [pairing,mul_add,sum_add_distrib]

variable (f : Matrix K I F → Matrix K J F) (g : Matrix I J F → Matrix K J F)

private def phase (χ : AddChar F ℂ) (H : Matrix K J F) (X : Matrix K I F)
    (S : Matrix I J F) := χ (pairing (X*S + g S - f X) H)

private theorem product_phase (H : Matrix K J F) (X : Matrix K I F) (S T : Matrix I J F) :
    phase f g χ H X S * conj (phase f g χ H X T) =
      χ (pairing X (H*Sᵀ - H*Tᵀ)) * χ (pairing (g S - g T) H) := by
  unfold phase
  rw [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
  simp only [pairing_sub,pairing_add,pairing_mul]
  have hs : pairing X (H*Sᵀ - H*Tᵀ) = pairing X (H*Sᵀ) - pairing X (H*Tᵀ) := by
    simp [pairing,mul_sub,sum_sub_distrib]
  rw [hs]
  congr 1
  ring

private theorem cancel_phase (hχ : χ ≠ 1) (H : Matrix K J F) (S T : Matrix I J F) :
    ‖∑ X : Matrix K I F, phase f g χ H X S * conj (phase f g χ H X T)‖ =
      if H*Sᵀ = H*Tᵀ then (Fintype.card (Matrix K I F) : ℝ) else 0 := by
  simp_rw [product_phase]
  have symm (X D : Matrix K I F) : pairing X D = pairing D X := by
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _
  rw [← sum_mul,norm_mul,AddChar.norm_apply,mul_one]
  simp_rw [fun X => symm X (H*Sᵀ - H*Tᵀ)]
  simp only [matrix_orthogonal hχ,sub_eq_zero]
  split <;> simp

private theorem moment (hχ : χ ≠ 1) (H : Matrix K J F) (B : Finset (Matrix I J F))
    {R : ℝ} (hR : ∀ Z, ((B.filter fun S => H*Sᵀ = Z).card : ℝ) ≤ R) :
    ∑ X : Matrix K I F, ‖∑ S ∈ B, phase f g χ H X S‖^2 ≤
      B.card * (R * Fintype.card (Matrix K I F)) := by
  let P := phase f g χ H
  have real_sq (z : ℂ) : ‖z‖^2 = (z*conj z).re := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  have expand : ∑ X, ‖∑ S ∈ B, P X S‖^2 =
      ∑ S ∈ B, ∑ T ∈ B, (∑ X, P X S * conj (P X T)).re := by
    simp_rw [real_sq,map_sum,sum_mul,mul_sum,Complex.re_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  refine expand.trans_le ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum (fun S _ => ?_)
  calc
    _ ≤ ∑ T ∈ B, ‖∑ X, P X S * conj (P X T)‖ := sum_le_sum fun _ _ => Complex.re_le_norm _
    _ = ((B.filter fun T => H*Tᵀ = H*Sᵀ).card : ℝ) * Fintype.card (Matrix K I F) := by
      simp_rw [P,cancel_phase f g hχ,eq_comm (a := H*Sᵀ)]
      rw [← sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hR _) (Nat.cast_nonneg _)

private def frequency (χ : AddChar F ℂ) (H : Matrix K J F)
    (A : Finset (Matrix K I F)) (B : Finset (Matrix I J F)) :=
  ∑ X ∈ A, ∑ S ∈ B, phase f g χ H X S

private theorem frequency_bound (hχ : χ ≠ 1) (H : Matrix K J F)
    (A : Finset (Matrix K I F)) (B : Finset (Matrix I J F))
    (hB : B.card ≤ Fintype.card (Matrix K I F)) {μ : ℝ} (hμ : 0 ≤ μ)
    (hR : ∀ Z, ((B.filter fun S => H*Sᵀ = Z).card : ℝ) ≤ Fintype.card (Matrix K I F) * μ) :
    ‖frequency f g χ H A B‖ ≤ (Fintype.card (Matrix K I F) : ℝ)^2 * Real.sqrt μ := by
  let N := (Fintype.card (Matrix K I F) : ℝ)
  let v (X : Matrix K I F) := ∑ S ∈ B, phase f g χ H X S
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hs : ∑ X ∈ A, ‖v X‖^2 ≤ B.card * (N*μ*N) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => sq_nonneg _)).trans
      (moment f g hχ H B hR)
  have cs : (∑ X ∈ A, ‖v X‖)^2 ≤ (A.card : ℝ)*∑ X ∈ A, ‖v X‖^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) (fun X => ‖v X‖)
  apply le_of_sq_le_sq _ (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
  calc
    ‖frequency f g χ H A B‖^2 ≤ (∑ X ∈ A, ‖v X‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le A v) _
    _ ≤ (A.card : ℝ)*∑ X ∈ A, ‖v X‖^2 := cs
    _ ≤ N*(N*(N*μ*N)) := by
      refine mul_le_mul (Nat.cast_le.mpr A.card_le_univ) (hs.trans ?_)
        (sum_nonneg fun _ _ => sq_nonneg _) hn
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB)
        (mul_nonneg (mul_nonneg hn hμ) hn)
    _ = (N^2 * Real.sqrt μ)^2 := by rw [mul_pow,Real.sq_sqrt hμ]; ring

/-- Pairs of indices forming an edge before the extra cyclic shifts. -/
def incidences (A : Finset (Matrix K I F)) (B : Finset (Matrix I J F)) :=
  ((A ×ˢ B).filter fun t => f t.1 = t.1 * t.2 + g t.2).card

private theorem total (hχ : χ ≠ 1) (A : Finset (Matrix K I F)) (B : Finset (Matrix I J F)) :
    ∑ H ∈ (univ.erase 0 : Finset (Matrix K J F)), frequency f g χ H A B =
      (incidences f g A B : ℂ) * Fintype.card (Matrix K J F) - (A.card : ℂ)*B.card := by
  have hz : frequency f g χ 0 A B = (A.card : ℂ)*B.card := by
    simp [frequency,phase,pairing]
  apply eq_sub_of_add_eq
  rw [← hz,sum_erase_add _ _ (mem_univ 0),incidences,← nsmul_eq_mul,← sum_const,sum_filter]
  unfold frequency
  rw [sum_comm,sum_product]
  refine sum_congr rfl (fun X _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun S _ => ?_)
  simp only [phase,matrix_orthogonal hχ,sub_eq_zero,eq_comm (a := X*S + g S)]

set_option maxHeartbeats 500000 in
/-- Section 3 with the two slope estimates as explicit hypotheses.
The frequency sum uses the square roots of the normalized fiber bounds. -/
theorem incidence_bound (hχ : χ ≠ 1) (A : Finset (Matrix K I F)) (B C : Finset (Matrix I J F))
    (hB : B ⊆ C) (hC : C.card ≤ Fintype.card (Matrix K I F)) (μ : Matrix K J F → ℝ)
    (hμ : ∀ H ≠ 0, 0 ≤ μ H)
    (fiber : ∀ H : Matrix K J F, H ≠ 0 → ∀ Z : Matrix K I F,
      ((C.filter fun S => H*Sᵀ = Z).card : ℝ) ≤ C.card * μ H)
    (small : ∑ H ∈ univ.erase 0, Real.sqrt (μ H) ≤ 1 / (Fintype.card F : ℝ)) :
    |(incidences f g A B : ℝ) - (A.card : ℝ)*B.card / Fintype.card (Matrix K J F)| ≤
      (Fintype.card (Matrix K I F) : ℝ)^2 /
        (Fintype.card F * (Fintype.card (Matrix K J F) : ℝ)) := by
  let N := (Fintype.card (Matrix K I F) : ℝ)
  let Q := (Fintype.card (Matrix K J F) : ℝ)
  have hQ : 0 < Q := Nat.cast_pos.mpr Fintype.card_pos
  have bound (H) (hh : H ≠ 0) : ‖frequency f g χ H A B‖ ≤ N^2 * Real.sqrt (μ H) := by
    apply frequency_bound f g hχ H A B ((card_le_card hB).trans hC) (hμ H hh)
    intro Z
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hB))).trans
      ((fiber H hh Z).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hC) (hμ H hh)))
  have he : |(incidences f g A B : ℝ)*Q - (A.card : ℝ)*B.card| =
      ‖∑ H ∈ univ.erase 0, frequency f g χ H A B‖ := by
    rw [total f g hχ,← Real.norm_eq_abs,← Complex.norm_real]
    unfold Q
    push_cast
    rfl
  have est : ‖∑ H ∈ univ.erase 0, frequency f g χ H A B‖ ≤ N^2 / (Fintype.card F : ℝ) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun H h => bound H (mem_erase.mp h).1)).trans ?_)
    rw [← mul_sum]
    simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left small (sq_nonneg N)
  calc
    _ = |(incidences f g A B : ℝ)*Q - (A.card : ℝ)*B.card| / Q := by
      have eq : (incidences f g A B : ℝ) - (A.card : ℝ)*B.card / Q =
          ((incidences f g A B : ℝ)*Q - (A.card : ℝ)*B.card) / Q := by
        rw [sub_div,mul_div_cancel_right₀ _ hQ.ne']
      exact (congrArg abs eq).trans (by rw [abs_div,abs_of_pos hQ])
    _ ≤ N^2 / (Fintype.card F : ℝ) / Q := by
      rw [he]
      exact div_le_div_of_nonneg_right est hQ.le
    _ = _ := by rw [div_div]

/-- A nontrivial additive character for a field whose characteristic
equals its order. We lift elements to integers in [0,p). -/
theorem prime_character {p : ℕ} [CharP F p] (hp : Fintype.card F = p) :
    ∃ χ : AddChar F ℂ, χ ≠ 1 := by
  have hp0 : p ≠ 0 := by rw [← hp]; exact Fintype.card_ne_zero
  let e (n : ℕ) := Complex.exp (2 * Real.pi * Complex.I * n / p)
  have plus (x y : ℕ) : e (x+y) = e x * e y := by
    unfold e
    rw [Nat.cast_add,mul_add,add_div,Complex.exp_add]
  have ordered (x y : ℕ) (he : (x : F) = y) (hle : x ≤ y) : e x = e y := by
    have hd := (Nat.modEq_iff_dvd' hle).mp ((CharP.natCast_eq_natCast F p).mp he)
    have h : e (y-x) = 1 := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hp0).mpr hd
    simpa only [Nat.add_sub_of_le hle,h,mul_one] using (plus x (y-x)).symm
  have agree (x y : ℕ) (he : (x : F) = y) : e x = e y := by
    rcases le_total x y with h | h
    · exact ordered x y he h
    exact (ordered y x he.symm h).symm
  have bij : Function.Bijective (fun i : Fin p => (i.val : F)) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by rw [Fintype.card_fin,hp]⟩
    intro i j eq
    exact Fin.ext ((CharP.natCast_injOn_Iio F p) i.isLt j.isLt eq)
  choose r hr using bij.2
  have lift (x : F) : ((r x).val : F) = x := hr x
  let χ : AddChar F ℂ := {
    toFun := fun x => e (r x).val
    map_zero_eq_one' := (agree (r 0).val 0 (by rw [lift,Nat.cast_zero])).trans (by simp [e])
    map_add_eq_mul' := fun x y => (agree (r (x+y)).val ((r x).val + (r y).val) (by
      rw [lift,Nat.cast_add,lift,lift])).trans (plus (r x).val (r y).val) }
  refine ⟨χ,AddChar.ne_one_iff.mpr ⟨1,?_⟩⟩
  change e (r 1).val ≠ 1
  rw [agree _ 1 (by rw [lift,Nat.cast_one])]
  intro he
  have hd := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hp0).mp he
  exact one_ne_zero (α := F) (by simpa only [Nat.cast_one] using
    (CharP.cast_eq_zero_iff F p 1).mpr hd)

/-- The matrix incidence estimate of Section 3 over a prime field.
Only the size and projection bounds of the slope family remain as inputs. -/
theorem prime_incidence {p : ℕ} [CharP F p] (hp : Fintype.card F = p)
    (A : Finset (Matrix K I F)) (B C : Finset (Matrix I J F))
    (hB : B ⊆ C) (hC : C.card ≤ Fintype.card (Matrix K I F)) (μ : Matrix K J F → ℝ)
    (hμ : ∀ H ≠ 0, 0 ≤ μ H)
    (fiber : ∀ H : Matrix K J F, H ≠ 0 → ∀ Z : Matrix K I F,
      ((C.filter fun S => H*Sᵀ = Z).card : ℝ) ≤ C.card * μ H)
    (small : ∑ H ∈ univ.erase 0, Real.sqrt (μ H) ≤ 1 / (p : ℝ)) :
    |(incidences f g A B : ℝ) - (A.card : ℝ)*B.card / Fintype.card (Matrix K J F)| ≤
      (Fintype.card (Matrix K I F) : ℝ)^2 /
        (p * (Fintype.card (Matrix K J F) : ℝ)) := by
  obtain ⟨χ,hχ⟩ := prime_character hp
  rw [← hp] at small ⊢
  exact incidence_bound f g hχ A B C hB hC μ hμ fiber small

end
end StrongSixShift
