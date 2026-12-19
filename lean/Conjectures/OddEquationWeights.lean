import Conjectures.OddEquationProbabilities

namespace OddEquation
open Finset
noncomputable section

variable {r n : ℕ}

abbrev Paint (r n : ℕ) := Fin r → Fin n → ℝ

def indicate (χ : Fin n → Fin r) : Paint r n :=
  fun c j => if c = χ j then 1 else 0

theorem indicate_dist (χ : Fin n → Fin r) : Distribution (indicate χ) := by
  exact ⟨fun _ _ => by unfold indicate;split <;> simp,fun _ => by simp [indicate]⟩

def pin (p : Paint r n) (j : Fin n) (d : Fin r) : Paint r n :=
  fun c i => if i = j then (if c = d then 1 else 0) else p c i

variable {p q : Paint r n}

def Off (j : Fin n) (p q : Paint r n) := ∀ c i, i ≠ j → p c i = q c i

theorem pin_off (p : Paint r n) (j : Fin n) (d : Fin r) : Off j (pin p j d) p :=
  fun _ _ h => ite_eq_right h

theorem Distribution.pin (hp : Distribution p) (j : Fin n) (d : Fin r) :
    Distribution (OddEquation.pin p j d) := by
  constructor
  · intro c i;unfold OddEquation.pin
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact hp.positive c i
  · intro i
    by_cases h : i = j
    · simp [OddEquation.pin,h]
    · simpa [OddEquation.pin,h] using hp.total i

theorem Distribution.diff (hp : Distribution p) (hq : Distribution q)
    (c : Fin r) (j : Fin n) : |p c j - q c j| ≤ 1 := by
  exact abs_le.mpr ⟨by linarith [hp.positive c j,hq.le c j],
    by linarith [hp.le c j,hq.positive c j]⟩

theorem Distribution.average_const (hp : Distribution p) (j : Fin n) (x : ℝ) :
    ∑ d, p d j * x = x := by rw [← sum_mul,hp.total,one_mul]

theorem Distribution.average_pin (hp : Distribution p) (j i : Fin n) (c : Fin r) :
    ∑ d, p d j * OddEquation.pin p j d c i = p c i := by
  by_cases hi : i = j
  · simp [OddEquation.pin,hi]
  · simp only [OddEquation.pin,ite_eq_right hi,hp.average_const]

def amount (c : Fin r) (p : Paint r n) := ∑ j, p c j

theorem amount_pin (hp : Distribution p) (j : Fin n) (c : Fin r) :
    ∑ d, p d j * amount c (pin p j d) = amount c p := by
  unfold amount
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => hp.average_pin j i c

theorem amount_le (hp : Distribution p) (hq : Distribution q) {j : Fin n} (ho : Off j p q)
    (c : Fin r) : |amount c p - amount c q| ≤ 1 := by
  rw [amount,amount,← sum_sub_distrib,sum_eq_single_of_mem j (mem_univ _)]
  · exact hp.diff hq _ _
  · intro i _ hi;rw [ho c i hi,sub_self]

end
end OddEquation
