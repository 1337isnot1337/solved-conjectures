module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraIndexCarry.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraWords
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Fin

/-!
Section 4.2. A prescribed packed index sum fixes the second index word.
With the lower digits fixed, the carry into the next position is fixed as
well. This follows by reduction modulo the product through that position.
-/

@[expose] public section

namespace Erdos66.Plane.WordTree

open Finset

variable {m : Fin 16 → ℕ} {t n : ℕ}

def place (m : Fin 16 → ℕ) (i : Fin 16) : ℕ := ∏ j ∈ Iio i, m j

theorem idx_val (x : Idx m) :
    (idxCode m x).val = ∑ i, place m i * (x i).val := by
  rw [idxCode, finPiFinEquiv_apply]
  apply sum_congr rfl
  intro i _
  rw [mul_comm]
  congr 1
  unfold place
  apply prod_bij (fun j _ ↦ Fin.castLE i.isLt.le j)
  · exact fun j _ ↦ mem_Iio.mpr j.isLt
  · exact fun _ _ _ _ he ↦ Fin.ext (congrArg (fun j : Fin 16 ↦ j.val) he)
  · intro j hj
    exact ⟨⟨j.val, (show j < i from mem_Iio.mp hj)⟩, mem_univ _, rfl⟩
  · exact fun _ _ ↦ rfl

theorem place_next (m : Fin 16 → ℕ) (i : Fin 16) :
    place m i * m i = ∏ j ∈ Iic i, m j := by
  rw [mul_comm, ← Iio_insert, prod_insert (by simp)]
  rfl

theorem place_pos (x : Idx m) (i : Fin 16) : 0 < place m i :=
  Finset.prod_pos (fun j _ ↦ Nat.zero_lt_of_lt (x j).isLt)

theorem cut (i : Fin 16) (x y : Idx m) :
    (idxCode m x).val + (idxCode m y).val ≡
      place m i * ((x i).val + (y i).val) +
        ∑ j ∈ Iio i, place m j * ((x j).val + (y j).val) [MOD place m i * m i] := by
  let f := fun j ↦ place m j * ((x j).val + (y j).val)
  have he : (idxCode m x).val + (idxCode m y).val = ∑ j, f j := by
    rw [idx_val, idx_val, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ (mul_add _ _ _).symm
  have hdiv : place m i * m i ∣ ∑ j ∈ univ \ Iic i, f j := by
    apply dvd_sum
    intro j hj
    have hij := lt_of_not_ge (fun h ↦ (mem_sdiff.mp hj).2 (mem_Iic.mpr h))
    apply dvd_mul_of_dvd_left
    rw [place_next]
    exact prod_dvd_prod_of_subset _ _ m
      (fun b hb ↦ mem_Iio.mpr ((mem_Iic.mp hb).trans_lt hij))
  rw [he, ← sum_sdiff (Iic i).subset_univ]
  have h := (Nat.modEq_zero_iff_dvd.mpr hdiv).add_right (∑ j ∈ Iic i, f j)
  rw [zero_add] at h
  refine h.trans ?_
  rw [← Iio_insert, sum_insert (by simp)]

theorem step {i : Fin 16} {x y a b : Idx m}
    (hs : (idxCode m x).val + (idxCode m y).val ≡
      (idxCode m a).val + (idxCode m b).val [MOD ∏ j, m j])
    (hx : ∀ j : Fin 16, j < i → x j = a j)
    (hy : ∀ j : Fin 16, j < i → y j = b j) :
    (x i).val + (y i).val ≡ (a i).val + (b i).val [MOD m i] := by
  have hd : place m i * m i ∣ ∏ j, m j := by
    rw [place_next]
    exact prod_dvd_prod_of_subset _ _ _ (subset_univ _)
  have h := (cut i x y).symm.trans ((hs.of_dvd hd).trans (cut i a b))
  apply Nat.ModEq.mul_left_cancel' (place_pos x i).ne'
  refine Nat.ModEq.add_right_cancel ?_ h
  apply congrArg (fun b ↦ b % (place m i * m i))
  apply sum_congr rfl
  intro j hj
  rw [hx j (mem_Iio.mp hj), hy j (mem_Iio.mp hj)]

def complement (t : ℕ) (x : Idx m) : Idx m :=
  let z := idxCode m x
  let I := ∏ i, m i
  (idxCode m).symm ⟨(t + I - z.val) % I, Nat.mod_lt _ (Nat.zero_lt_of_lt z.isLt)⟩

theorem complement_sum (ht : t < ∏ i, m i) (x : Idx m) :
    ((idxCode m x).val + (idxCode m (complement t x)).val) % (∏ i, m i) = t := by
  unfold complement
  simp only [Equiv.apply_symm_apply]
  have hx := (idxCode m x).isLt
  rw [Nat.add_mod_mod, Nat.add_sub_cancel' (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt ht]

theorem fin_eq {m : ℕ} {a b : Fin m} (h : a.val ≡ b.val [MOD m]) : a = b := by
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h
  exact Fin.ext h

theorem complement_unique (ht : t < ∏ i, m i) {x y : Idx m}
    (he : ((idxCode m x).val + (idxCode m y).val) % (∏ i, m i) = t) :
    y = complement t x := by
  apply (idxCode m).injective
  apply fin_eq
  exact Nat.ModEq.add_left_cancel' (idxCode m x).val (he.trans (complement_sum ht x).symm)

theorem complement_congr (ht : t < ∏ i, m i) (x y : Idx m) :
    (idxCode m x).val + (idxCode m (complement t x)).val ≡
      (idxCode m y).val + (idxCode m (complement t y)).val [MOD ∏ i, m i] :=
  (complement_sum ht x).trans (complement_sum ht y).symm

theorem complement_prefix (ht : t < ∏ i, m i) {x y : Idx m}
    (hx : ∀ j : Fin 16, j.val < n → x j = y j) :
    ∀ j : Fin 16, j.val < n → complement t x j = complement t y j := by
  induction n with
  | zero => exact fun _ h ↦ (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    have h := ih (fun j hj ↦ hx j (by omega))
    intro i hi
    have he := step (i := i) (complement_congr ht x y)
      (fun j hj ↦ hx j (by omega)) (fun j hj ↦ h j (by omega))
    rw [hx i hi] at he
    exact fin_eq (Nat.ModEq.add_left_cancel' _ he)

theorem next_residue (ht : t < ∏ i, m i) {x y : Idx m} {i : Fin 16}
    (hx : ∀ j : Fin 16, j.val < i.val → x j = y j) :
    ((x i).val + (complement t x i).val) % m i =
      ((y i).val + (complement t y i).val) % m i :=
  step (complement_congr ht x y) hx (complement_prefix ht hx)

end Erdos66.Plane.WordTree
