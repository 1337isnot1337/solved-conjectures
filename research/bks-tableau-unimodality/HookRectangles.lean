import HookAudit
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The first missing major index in every nontrivial rectangle

Number both cells and entries from zero. A descent between the entries
j-1 and j contributes j. A cell in row r has at least h-1-r later
descents by following its column. Any strict excess propagates to the
northwest corner, then to the second entry, giving at least two in all.
-/

namespace HookAudit.Rect
open Finset

abbrev Cell (h w : ℕ) := Fin h × Fin w
abbrev Filling (h w : ℕ) := Cell h w ≃ Fin (h*w)

variable {h w : ℕ} (T : Filling h w)

def Standard := (∀ r, StrictMono fun j => T (r,j)) ∧ (∀ j, StrictMono fun r => T (r,j))

private def row (i : ℕ) := if hi : i < h*w then (T.symm ⟨i,hi⟩).1.val else 0

private theorem at_cell (c : Cell h w) : row T (T c).val = c.1.val := by
  simp [row, (T c).isLt]

private def down (j : Fin (h*w)) : Prop := row T (j.val-1) < row T j.val
private instance (j : Fin (h*w)) : Decidable (down T j) := by unfold down; infer_instance

def major := ∑ j, if down T j then j.val else 0

private def later (i : ℕ) : ℕ :=
  ∑ j : Fin (h*w), if i < j.val ∧ down T j then 1 else 0

private theorem double_count : major T = ∑ c, later T (T c).val := by
  have he := Equiv.sum_comp T (fun i => later T i.val)
  rw [he, major]
  unfold later
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hd : down T j
  · have e : (univ.filter fun i : Fin (h*w) => i.val < j.val) = Iio j := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_Iio]
      rfl
    simp only [hd, and_true, ite_true, ← sum_filter, sum_const, e, Fin.card_Iio,
      Nat.nsmul_eq_mul, mul_one]
  · simp [hd]

private theorem step (i : ℕ) (hi : i+1 < h*w) :
    later T i = later T (i+1) + if row T i < row T (i+1) then 1 else 0 := by
  let k : Fin (h*w) := ⟨i+1,hi⟩
  let a := if row T i < row T (i+1) then 1 else 0
  have e : a = ∑ j : Fin (h*w), if k = j then a else 0 := by simp
  change later T i = later T (i+1) + a
  rw [e, later, later, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases eq : k = j
  · subst j
    simp [k, a, down]
  · have ne : j.val ≠ i+1 := fun h => eq (Fin.ext h.symm)
    have iff : i < j.val ↔ i+1 < j.val := by omega
    simp [eq, iff]

private theorem follow {i j : ℕ} (le : i ≤ j) (hj : j < h*w) :
    later T j ≤ later T i ∧
      (row T i < row T j → later T j < later T i) := by
  induction j, le using Nat.le_induction with
  | base => simp
  | succ j le ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have e := step T j hj
    split at e <;> constructor <;> intros <;> omega

private def weight (c : Cell h w) := h-1-c.1.val
private def floorIndex (h w : ℕ) := ∑ c : Cell h w, weight c

private theorem descend (ok : Standard T) (r s : Fin h) (j : Fin w) (le : r ≤ s) :
    later T (T (s,j)).val + s.val ≤ later T (T (r,j)).val + r.val := by
  suffices ∀ k, r.val ≤ k → ∀ hk : k < h,
      later T (T (⟨k,hk⟩,j)).val + k ≤ later T (T (r,j)).val + r.val from this _ le s.isLt
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro; exact le_rfl
  | succ k hl ih =>
    intro hs
    let a : Fin h := ⟨k, by omega⟩
    let b : Fin h := ⟨k+1, hs⟩
    have lt := ok.2 j (show a < b from Nat.lt_succ_self k)
    have step := (follow T (show (T (a,j)).val ≤ (T (b,j)).val from lt.le)
      (T (b,j)).isLt).2 (by rw [at_cell, at_cell]; exact Nat.lt_succ_self _)
    have prev := ih a.isLt
    change later T (T (b,j)).val + (k+1) ≤ _
    change later T (T (a,j)).val + k ≤ _ at prev
    omega

private theorem lower (ok : Standard T) (c : Cell h w) :
    weight c ≤ later T (T c).val := by
  have pos := c.1.isLt
  let bot : Fin h := ⟨h-1,by omega⟩
  have e := descend T ok c.1 bot c.2 (show c.1.val ≤ h-1 by omega)
  change later T (T (bot,c.2)).val + (h-1) ≤ later T (T c).val + c.1.val at e
  unfold weight
  omega

private theorem excess (ok : Standard T) (big : floorIndex h w < major T) :
    h ≤ later T 0 := by
  by_contra low
  apply (not_le_of_gt big)
  rw [double_count, floorIndex]
  apply sum_le_sum
  intro c _
  let r : Fin h := ⟨0,by have := c.1.isLt; omega⟩
  have hz := descend T ok r c.1 c.2 (Nat.zero_le _)
  have hf := (follow T (Nat.zero_le _) (T (r,c.2)).isLt).1
  change later T (T c).val + c.1.val ≤ later T (T (r,c.2)).val + 0 at hz
  unfold weight
  omega

private theorem gap (ok : Standard T) (size : 1 < h*w) (big : h ≤ later T 0) :
    floorIndex h w + 2 ≤ major T := by
  let a : Fin (h*w) := ⟨0,by omega⟩
  let b : Fin (h*w) := ⟨1,size⟩
  have step := step T 0 size
  simp only [Nat.zero_add] at step
  have second : h ≤ later T 1 + (T.symm b).1.val := by
    have e : row T 1 = (T.symm b).1.val := by simp [row, size, b]
    rw [e] at step
    split at step <;> omega
  have est (c : Cell h w) : weight c + (if c = T.symm a then 1 else 0) +
      (if c = T.symm b then 1 else 0) ≤ later T (T c).val := by
    have ne : T.symm a ≠ T.symm b := T.symm.injective.ne (by unfold a b; simp)
    have h0 := lower T ok c
    by_cases e : c = T.symm a
    · rw [e, ite_eq_left rfl, ite_eq_right ne, T.apply_symm_apply]
      change weight (T.symm a) + 1 + 0 ≤ later T 0
      unfold weight
      have := (T.symm a).1.isLt
      omega
    by_cases f : c = T.symm b
    · rw [ite_eq_right e, f, ite_eq_left rfl, T.apply_symm_apply]
      change weight (T.symm b) + 0 + 1 ≤ later T 1
      unfold weight
      have := (T.symm b).1.isLt
      omega
    simp [e, f, h0]
  have hsum := sum_le_sum (s := univ) fun c _ => est c
  rw [double_count, floorIndex]
  simpa [sum_add_distrib, Nat.add_assoc] using hsum

private def horizontal (h w : ℕ) : Filling h w := finProdFinEquiv

private def vertical (h w : ℕ) : Filling h w :=
  ((Equiv.prodComm _ _).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm w h))

private theorem goodH (hw : 2 ≤ w) : Standard (horizontal h w) := by
  constructor
  · intro r i j lt
    change i.val + w*r.val < j.val + w*r.val
    exact Nat.add_lt_add_right lt _
  · intro j a b lt
    change j.val + w*a.val < j.val + w*b.val
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left lt (by omega)) _

private theorem goodV (hh : 2 ≤ h) : Standard (vertical h w) := by
  constructor
  · intro r i j lt
    change r.val + h*i.val < r.val + h*j.val
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left lt (by omega)) _
  · intro j a b lt
    change a.val + h*j.val < b.val + h*j.val
    exact Nat.add_lt_add_right lt _

private theorem upper (mono : ∀ i : ℕ, i+1 < h*w → row T i ≤ row T (i+1))
    (i : ℕ) (hi : i < h*w) : later T i + row T i < h := by
  suffices ∀ n i, h*w-i = n → i < h*w → later T i + row T i < h from this _ i rfl hi
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro i hn hi
    by_cases next : i+1 < h*w
    · have b := ih (i+1) (by omega) next
      have m := mono i next
      rw [step T i next]
      split <;> omega
    · have zero : later T i = 0 := by
        apply sum_eq_zero
        intro j _
        simp [show ¬i < j.val by omega]
      rw [zero, zero_add, row, dite_eq_left hi]
      exact Fin.isLt _

private theorem minimum (hw : 2 ≤ w) : major (horizontal h w) = floorIndex h w := by
  let A := horizontal h w
  have e (i : ℕ) (hi : i < h*w) : row A i = i/w := by
    rw [row, dite_eq_left hi]
    rfl
  have mono : ∀ i, i+1 < h*w → row A i ≤ row A (i+1) := by
    intro i hi
    rw [e i (by omega), e (i+1) hi]
    exact Nat.div_le_div_right (by omega)
  rw [double_count, floorIndex]
  refine sum_congr rfl fun c _ => ?_
  have lo := lower A (goodH hw) c
  have up := upper A mono (A c).val (A c).isLt
  rw [at_cell] at up
  change later A (A c).val = weight c
  unfold weight at *
  omega

private theorem higher (hh : 2 ≤ h) (hw : 2 ≤ w) :
    floorIndex h w + 2 ≤ major (vertical h w) := by
  have size : 1 < h*w := lt_of_lt_of_le (show 1 < 2*2 by decide) (Nat.mul_le_mul hh hw)
  let A := vertical h w
  let t : Fin h := ⟨0,by omega⟩
  let b : Fin h := ⟨h-1,by omega⟩
  let x : Fin w := ⟨0, by omega⟩
  let y : Fin w := ⟨1, hw⟩
  have g := goodV (w := w) hh
  have e := descend A g t b x (show 0 ≤ h-1 from Nat.zero_le _)
  have left : (A (t,x)).val = 0 := by change 0+h*0 = 0; simp
  rw [left] at e
  have le : (A (b,x)).val ≤ (A (t,y)).val := by
    change h-1+h*0 ≤ 0+h*1
    simp
  have hz : 0 < later A (A (t,y)).val := by
    have z := lower A g (t,y)
    change h-1-0 ≤ _ at z
    omega
  have u := (follow A le (A (t,y)).isLt).1
  apply gap A g size
  change later A (A (b,x)).val + (h-1) ≤ later A 0 + 0 at e
  omega

noncomputable def distribution (h w : ℕ) : Seq := by
  classical
  exact fun k => ((univ.filter fun U : Filling h w => Standard U ∧ major U = k).card : ℤ)

private theorem positive (ok : Standard T) : 0 < distribution h w (major T) := by
  classical
  unfold distribution
  rw [Nat.cast_pos]
  exact card_pos.mpr ⟨T, mem_filter.mpr ⟨mem_univ _, ok, rfl⟩⟩

private theorem absent (size : 1 < h*w) : distribution h w (floorIndex h w+1) = 0 := by
  classical
  unfold distribution
  suffices (univ.filter fun U : Filling h w =>
      Standard U ∧ major U = floorIndex h w + 1) = ∅ by simp [this]
  apply eq_empty_of_forall_notMem
  intro U hu
  obtain ⟨_,ok,eq⟩ := mem_filter.mp hu
  have e := gap U ok size (excess U ok (by omega))
  omega

/-- Since entries are indexed from zero, the major index is bounded by
the sum of 0 through hw-1. Both dimensions must be at least two. -/
theorem nonunimodal (hh : 2 ≤ h) (hw : 2 ≤ w) :
    ¬Unimodal (∑ j : Fin (h*w), j.val) (distribution h w) := by
  have size : 1 < h*w := lt_of_lt_of_le (show 1 < 2*2 by decide) (Nat.mul_le_mul hh hw)
  have hp := positive (horizontal h w) (goodH hw)
  rw [minimum hw] at hp
  have zero := absent size
  have hq := positive (vertical h w) (goodV hh)
  have above := higher hh hw
  have valid : major (vertical h w) ≤ ∑ j : Fin (h*w), j.val :=
    sum_le_sum fun j _ => by split <;> omega
  rintro ⟨t,_,inc,dec⟩
  by_cases h₀ : floorIndex h w+1 ≤ t
  · have b := inc _ (show 1 ≤ floorIndex h w+1 by omega) h₀
    rw [Nat.add_sub_cancel] at b
    omega
  · have bound (k : ℕ) (le : floorIndex h w+1 ≤ k) (u : k ≤ major (vertical h w)) :
        distribution h w k ≤ 0 := by
      induction k, le using Nat.le_induction with
      | base => exact zero.le
      | succ n hn ih =>
        have e := dec (n+1) (by omega) (by omega)
        rw [Nat.add_sub_cancel] at e
        exact e.trans (ih (by omega))
    exact (not_le_of_gt hq) (bound _ (by omega) le_rfl)

end HookAudit.Rect
