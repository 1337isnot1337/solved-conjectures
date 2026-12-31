import WildFourthMass

/-!
# Charging the 21 marked pairs

Use the pairs ab, ac, ..., ex, fx in lexicographic order. Five more
positions record exceptional mates in A or B. Their teams are A,B
for b and A,A,B for e. They carry zero weight in the two-team case.
Each position has one owner, which is allowed to change at each marking.
-/

namespace WildExchange.Teams.Fourth
open Finset

abbrev Sheet := Fin 6
abbrev Ticket := Fin 26

/-- Sheet 0 is for two teams. Sheets 1 through 5 are for three teams. -/
def rates (t : Sheet) : List ℤ :=
  match t.val with
  | 0 => [-4469,20408,-3634,20408,-3634,-11650,-3634,20408,-3634,20408,-11650,
          0,20408,-3634,0,-3634,20408,0,-4469,-11650,-11650,0,0,0,0,0]
  | 1 => [-5277,21202,-2182,21545,-2497,-11223,-2182,21202,-2497,21545,-11223,
          0,21202,-2182,0,-2182,21202,0,-5277,-11223,-11223,0,0,0,0,0]
  | 2 => [-5777,21202,-2182,22445,-2497,-11223,-2882,16702,-1597,22445,-9223,
          0,20402,-2182,0,-1282,21202,0,-3777,-10923,-11223,1300,-11300,24500,24500,16200]
  | 3 => [-3777,21202,-2182,22445,-2497,-11223,-1282,20402,-1597,22445,-10923,
          0,16702,-2182,0,-2882,21202,0,-5777,-9223,-11223,-24500,-8200,71200,71200,59800]
  | 4 => [-4477,21202,-2182,20445,-2497,-11223,-3182,20902,-3597,20445,-11623,
          0,20402,-2182,0,-3682,21202,0,-4477,-11623,-11223,10900,0,-5700,-5700,-5700]
  | _ => [-4477,21202,-2182,20445,-2497,-11223,-3682,20402,-3597,20445,-11623,
          0,20902,-2182,0,-3182,21202,0,-3477,-10623,-11223,-3600,6600,-2100,-2100,3800]

def price (t : Sheet) (j : Ticket) := (rates t)[j.val]?.getD 0

def debit (t : Sheet) : ℕ := [45106,58730,114830,229130,46430,57230][t.val]?.getD 0

set_option maxHeartbeats 3000000 in
theorem checked : ∀ t : Sheet, (rates t).length = 26 ∧
    (∑ j, price t j) = (debit t : ℤ) ∧ (∑ j, max (price t j) 0) ≤ (shift : ℤ) := by
  intro t
  fin_cases t <;> simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] <;> decide +kernel

variable (t : Sheet) (owner : Ticket → Colour)

def paid (i : Colour) : ℤ := ∑ j, if owner j = i then price t j else 0

def charge (i : Colour) := ((shift : ℤ) - paid t owner i).toNat

theorem balanced : debit t + (∑ i, charge t owner i) = 33*shift := by
  have bound (i) : paid t owner i ≤ (shift : ℤ) := by
    refine le_trans (sum_le_sum fun j _ => ?_) (checked t).2.2
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  have eq (i) : (charge t owner i : ℤ) = shift - paid t owner i :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (bound i))
  have tot : ∑ i, paid t owner i = (debit t : ℤ) := by
    unfold paid
    rw [sum_comm]
    simpa using (checked t).2.1
  have h : (debit t : ℤ) + (∑ i, (charge t owner i : ℤ)) = 33*(shift : ℤ) := by
    simp_rw [eq]
    rw [sum_sub_distrib,tot,sum_const,card_univ,Fintype.card_fin]
    simp
  exact_mod_cast h

end WildExchange.Teams.Fourth
