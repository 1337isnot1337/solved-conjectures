import HookWindow

/-!
# Counting multiples on each level of a parabola

For every interval the number of multiples of h is at least its
cardinality divided by h minus one. The successive differences of
j(i-j) write it as a positive combination of interval indicators.
-/

namespace HookAudit.Forms.Window
open Finset

variable {h i : ℕ}

theorem multiple_count (pos : 0 < h) (l r : ℕ) :
    (Icc l r).card ≤ h * ((Icc l r).filter (fun j => h ∣ j)).card + h := by
  have inc : (Icc ((l+h-1)/h) (r/h)).card ≤ ((Icc l r).filter (fun j => h ∣ j)).card := by
    apply card_le_card_of_injOn (fun t => t*h)
    · intro t ht
      obtain ⟨a,b⟩ := mem_Icc.mp ht
      have low := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_iff.mpr a)
      rw [Nat.succ_mul] at low
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨show l ≤ t*h by omega,(Nat.le_div_iff_mul_le pos).mp b⟩,
        dvd_mul_left _ _⟩
    intro x _ y _ e
    exact Nat.eq_of_mul_eq_mul_right pos e
  refine le_trans ?_ (Nat.add_le_add_right (Nat.mul_le_mul_left _ inc) _)
  rw [Nat.card_Icc,Nat.card_Icc,Nat.mul_sub,Nat.mul_add,Nat.mul_one]
  have e := Nat.div_add_mod r h
  have f := Nat.mod_lt r pos
  have g := Nat.mul_div_le (l+h-1) h
  omega

def level (i l : ℕ) : ℤ := (i:ℤ)-2*l-1

theorem level_sum (i k : ℕ) :
    ∑ l ∈ range k, level i l = (k:ℤ)*(i-k:ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,level]
    push_cast
    ring

theorem layer {j : ℕ} (le : j ≤ i) :
    (∑ l ∈ range (i/2), if l < j ∧ l < i-j then level i l else 0) = parabola i j := by
  have s : (range (i/2)).filter (fun l => l < j ∧ l < i-j) = range (min j (i-j)) := by
    ext l
    simp only [mem_filter,mem_range]
    omega
  rw [← sum_filter,s,level_sum,parabola]
  rcases le_total j (i-j) with b|b
  · rw [min_eq_left b]
  rw [min_eq_right b,Nat.cast_sub le]
  ring

/-- A one-sided discrepancy estimate, with both ends of the sum truncated. -/
theorem sparse_window (pos : 0 < h) (i a b : ℕ) :
    let S := (range (i+1)).filter (fun j => j ≤ a ∧ i-j ≤ b)
    4*(∑ j ∈ S, parabola i j) ≤
      4*h*(∑ j ∈ S.filter (fun j => h ∣ j), parabola i j) + (h:ℤ)*i^2 := by
  intro S
  let T := fun l => S.filter (fun j => l < j ∧ l < i-j)
  have row (l) (ml : l ∈ range (i/2)) :
      ((T l).card:ℤ)*level i l ≤ (h:ℤ)*(((T l).filter (fun j => h ∣ j)).card*level i l)
        + h*level i l := by
    have high := mem_range.mp ml
    have e : T l = Icc (max (l+1) (i-b)) (min (i-(l+1)) a) := by
      ext j
      simp only [T,S,mem_filter,mem_Icc,mem_range]
      omega
    have c : (T l).card ≤ h * ((T l).filter (fun j => h ∣ j)).card + h := by
      rw [e]
      exact multiple_count pos _ _
    have cp : ((T l).card:ℤ) ≤ (h:ℤ)*((T l).filter (fun j => h ∣ j)).card + h :=
      by exact_mod_cast c
    rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right cp (by rw [level]; omega)
  have intsum (A : Finset ℕ) (sub : A ⊆ range (i+1)) :
      (∑ l ∈ range (i/2), ((A.filter (fun j => l < j ∧ l < i-j)).card:ℤ)*level i l) =
        ∑ j ∈ A, parabola i j := by
    trans ∑ l ∈ range (i/2), ∑ j ∈ A, if l < j ∧ l < i-j then level i l else 0
    · apply sum_congr rfl
      intro l _
      rw [← sum_filter,sum_const,nsmul_eq_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j hj => layer (Nat.lt_succ_iff.mp (mem_range.mp (sub hj)))
  have erase (l) : (T l).filter (fun j => h ∣ j) =
      (S.filter (fun j => h ∣ j)).filter (fun j => l < j ∧ l < i-j) := by
    ext j
    simp only [T,mem_filter]
    tauto
  have sub : S ⊆ range (i+1) := filter_subset _ _
  have e := sum_le_sum row
  simp_rw [erase] at e
  rw [sum_add_distrib,← mul_sum,← mul_sum,level_sum,intsum S sub,
    intsum _ ((filter_subset _ S).trans sub)] at e
  nlinarith only [e,mul_nonneg (Int.natCast_nonneg h)
    (sq_nonneg ((i:ℤ)-2*(↑(i/2:ℕ):ℤ)))]

end HookAudit.Forms.Window
