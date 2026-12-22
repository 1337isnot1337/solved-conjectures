import Conjectures.GrekosGrowthDefs

/-! Two elementary lifts. A full set of modular sums remains full at a
multiple of the period. Above the cutoff, modular coverage by h−1
terms yields an exact representation by h terms. -/

namespace GrekosOrderGrowth
open Finset
noncomputable section

namespace Block
variable {P : Set ℕ} {h m n R X M L i j a b V : ℕ} {B : Finset ℕ}

theorem sum_congruent {I : Type} [Fintype I] {x y : I → ℕ}
    (e : ∀ i, x i ≡ y i [MOD m]) : (∑ i, x i) ≡ (∑ i, y i) [MOD m] := by
  classical
  suffices ∀ S : Finset I, (∑ i ∈ S, x i) ≡ (∑ i ∈ S, y i) [MOD m] from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (e i).add ih

theorem adjust (hx : 0 < X) (hd : m ∣ X) (ha : a ≡ n [MOD m]) :
    ∃ t, a + m*t ≡ n [MOD X] := by
  have h : a ≤ n+X*a := Nat.le_add_left_of_le (Nat.le_mul_of_pos_left _ hx)
  have e : n+X*a ≡ n [MOD X] := Nat.add_modulus_mul_modEq_iff.mpr .rfl
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_exists_eq_add h).mp (ha.trans (e.of_dvd hd).symm)
  exact ⟨t,ht ▸ e⟩

theorem multiple (op : Ordinary P h m) (hh : 2 ≤ h) (hx : 0 < X) (hd : m ∣ X) :
    Ordinary P h X := by
  refine ⟨hx,op.zero,fun x y e => op.periodic x y (e.of_dvd hd),?_⟩
  intro n
  obtain ⟨x,he,hs⟩ := op.full n
  obtain ⟨t,ht⟩ := adjust hx hd hs
  let j : Fin (h-1) := ⟨0,by omega⟩
  refine ⟨fun i => x i + if i = j then m*t else 0,?_,?_⟩
  · intro i
    apply (op.periodic _ (x i) _).mpr (he i)
    dsimp only
    split
    · exact Nat.add_modulus_mul_modEq_iff.mpr .rfl
    simp [Nat.ModEq]
  simpa only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] using ht

theorem high_rep (hm : 0 < m) (R x : ℕ) :
    ∃ y, R < y ∧ y ≤ R+m ∧ y ≡ x [MOD m] := by
  let u := R+1
  have h : u ≤ x+m*u := Nat.le_add_left_of_le (Nat.le_mul_of_pos_left _ hm)
  let t := x+m*u-u
  refine ⟨u+t%m,by unfold u; omega,?_,?_⟩
  · have ht := Nat.mod_lt t hm
    unfold u
    omega
  have e : u+t = x+m*u := Nat.add_sub_of_le h
  exact ((Nat.mod_modEq t m).add_left u).trans
    (by rw [e]; exact Nat.add_modulus_mul_modEq_iff.mpr .rfl)

theorem tail_succ (op : Ordinary P (h+1) m) (R : ℕ) (hn : (h+1)*(R+m) ≤ n) :
    Rep {x | R < x ∧ x ∈ P} (h+1) n := by
  obtain ⟨x,hx,hs⟩ := op.full n
  choose y hy hu he using high_rep op.pos R
  let v (j : Fin h) := y (x j)
  let z := y 0 + ∑ j, v j
  have hz : z ≡ n [MOD m] := by
    have e : (∑ j, v j) ≡ (∑ j, x j) [MOD m] := sum_congruent fun j => he (x j)
    simpa only [zero_add,z] using (he 0).add (e.trans hs)
  have hl : z ≤ n := by
    have hc : (∑ j, v j) ≤ h*(R+m) := by
      simpa using sum_le_sum (s:=univ) (fun j _ => hu (x j))
    have hy0 := hu 0
    unfold z
    rw [Nat.succ_mul] at hn
    omega
  let w := y 0 + (n-z)
  have hw : w ≡ 0 [MOD m] := by
    have hd := (Nat.modEq_iff_dvd' hl).mp hz
    simpa only [add_zero,w] using (he 0).add (Nat.modEq_zero_iff_dvd.mpr hd)
  refine ⟨Fin.cons w v,?_,?_⟩
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [Fin.cons_zero]
      exact ⟨(hy 0).trans_le (Nat.le_add_right _ _),(op.periodic _ 0 hw).mpr op.zero⟩
    rw [Fin.cons_succ]
    exact ⟨hy _,(op.periodic _ _ (he (x i))).mpr (hx i)⟩
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  unfold w
  unfold z at *
  omega

end Block

theorem Ordinary.tail {P : Set ℕ} {h m n : ℕ} (op : Ordinary P h m)
    (hh : 1 ≤ h) (R : ℕ) (hn : h*(R+m) ≤ n) :
    Rep {x | R < x ∧ x ∈ P} h n := by
  cases h with
  | zero => omega
  | succ h => exact Block.tail_succ op R hn

end
end GrekosOrderGrowth
