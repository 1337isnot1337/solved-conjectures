import Conjectures.YanPengBalancePoly

namespace YanPengSparsePerfection.Turan
open Finset

variable {q : ℕ} {x y : Fin q → ℕ} {i j : Fin q}

def moveOne (x : Fin q → ℕ) (i j l : Fin q) : ℕ :=
  if l = i then x i - 1 else if l = j then x j + 1 else x l

private theorem restore (h : i ≠ j) :
    univ = insert i (insert j ((univ.erase i).erase j)) := by
  rw [insert_erase (mem_erase.mpr ⟨h.symm,mem_univ j⟩),insert_erase (mem_univ i)]

theorem moveOne_eq (x : Fin q → ℕ) (i j : Fin q) :
    ∀ l ∈ (univ.erase i).erase j, moveOne x i j l = x l := by
  intro l hl
  simp [moveOne,(mem_erase.mp hl).1,(mem_erase.mp (mem_erase.mp hl).2).1]

theorem moveOne_sum (h : x j < x i) :
    ∑ l, moveOne x i j l = ∑ l, x l := by
  have hij : i ≠ j := fun e => by rw [e] at h; omega
  rw [restore hij,sum_insert (by simp [hij]),sum_insert (by simp),
    sum_insert (by simp [hij]),sum_insert (by simp),sum_congr rfl (moveOne_eq x i j)]
  simp only [moveOne, ite_true, ite_eq_right hij.symm]
  have ha (n : ℕ) : x i - 1 + (x j + 1 + n) = x i + (x j + n) := by omega
  exact ha _

theorem moveOne_distance (hi : y i < x i) (hj : x j < y j) :
    ∑ l, (moveOne x i j l - y l) < ∑ l, (x l - y l) := by
  have hij : i ≠ j := fun e => by rw [e] at hi; omega
  have he : ∑ l ∈ (univ.erase i).erase j, (moveOne x i j l - y l) =
      ∑ l ∈ (univ.erase i).erase j, (x l - y l) :=
    sum_congr rfl fun l hl => by rw [moveOne_eq x i j l hl]
  rw [restore hij,sum_insert (by simp [hij]),sum_insert (by simp),
    sum_insert (by simp [hij]),sum_insert (by simp),he]
  simp only [moveOne, ite_true, ite_eq_right hij.symm]
  omega

theorem moveOne_difference (m : ℕ) (h : x j < x i) :
    profileCount (m+2) (moveOne x i j) - profileCount (m+2) x =
      ((x i : ℝ) - x j - 1) * esym m ((univ.erase i).erase j) (fun k => x k) := by
  have hij : i ≠ j := fun e => by rw [e] at h; omega
  let U := (univ.erase i).erase j
  have hi : i ∉ U := by simp [U]
  have hj : j ∉ U := by simp [U]
  have he (k : ℕ) : esym k U (fun l => moveOne x i j l) = esym k U (fun l => x l) :=
    esym_congr _ _ fun l hl => by rw [moveOne_eq x i j l hl]
  unfold profileCount
  conv_lhs => rw [restore hij,esym_two m hij hi hj,esym_two m hij hi hj,
    he m,he (m+1),he (m+2)]
  simp only [moveOne,ite_true,ite_eq_right hij.symm,Nat.cast_sub (by omega : 1 ≤ x i),
    Nat.cast_add,Nat.cast_one]
  ring

end YanPengSparsePerfection.Turan
