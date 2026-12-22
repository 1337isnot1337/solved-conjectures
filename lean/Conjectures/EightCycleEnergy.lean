import Conjectures.EightCycleLift

namespace EightCycle.Copies
open Finset
noncomputable section

open scoped Classical
open Function
variable {u p b n k l : ℕ} {I J F : Type*}


theorem amgm (x y : ℕ) : 2*(x*y) ≤ x^2 + y^2 := by
  zify
  nlinarith only [sq_nonneg ((x:ℤ)-y)]

theorem amgm_eq {x y : ℕ} (h : 2*(x*y) = x^2 + y^2) : x = y := by
  have he : ((x:ℤ)-y)^2 = 0 := by
    zify at h
    linarith only [h]
  exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp he)

variable [Fintype J] {X Y : J → Vector k u}

def mixed (X Y : J → Vector k u) (j : J) := ∑ i, (X j i).val * (Y j i).val

omit [Fintype J] in
theorem mixed_up (X Y : J → Vector k u) (j : J) :
    2 * mixed X Y j ≤ energy (X j) + energy (Y j) := by
  rw [mixed,mul_sum,energy,energy,← sum_add_distrib]
  exact sum_le_sum fun _ _ => amgm _ _

theorem energy_equal (he : ∑ j, energy (Y j) = ∑ j, energy (X j))
    (hd : ∀ i, ∑ j, (X j i).val * (Y j i).val = ∑ j, (X j i).val * (X j i).val) :
    Y = X := by
  have hm : ∑ j, mixed X Y j = ∑ j, energy (X j) := by
    unfold mixed energy
    rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun j (i:Fin k) => (X j i).val ^ 2)]
    exact sum_congr rfl fun i _ => by simpa only [sq] using hd i
  have hs : ∑ j, 2 * mixed X Y j = ∑ j, (energy (X j) + energy (Y j)) := by
    rw [← mul_sum,hm,sum_add_distrib,he,two_mul]
  ext j i
  have hj := (sum_eq_sum_iff_of_le (s:=univ) (fun j _ => mixed_up X Y j)).mp hs j (mem_univ _)
  rw [mixed,mul_sum,energy,energy,← sum_add_distrib] at hj
  exact (amgm_eq ((sum_eq_sum_iff_of_le (s:=univ)
    (fun l _ => amgm (X j l).val (Y j l).val)).mp hj i (mem_univ _))).symm

theorem separate [Fact p.Prime] (hu : 0 < u) (hk : k < u)
    (hp : Fintype.card J * u^(k+1) < p)
    (h : act (probe p X) (encode p Y) = act (probe p X) (encode p X)) : Y = X := by
  apply energy_equal
  · have he := unpack hu (fun j => energy_lt hu hk (Y j)) (fun j => energy_lt hu hk (X j))
      (fun _ => 1) (fun i => lift_probe hu hp h none (.inr i))
    simpa only [one_mul] using he
  · intro i
    exact unpack hu (fun j => (Y j i).isLt) (fun j => (X j i).isLt)
      (fun j => (X j i).val) (fun l => lift_probe hu hp h (some i) (.inl (i,l)))

end
end EightCycle.Copies
