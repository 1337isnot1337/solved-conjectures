import HookCells
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Integer sizes for the four finite ranges

An elementary bound suffices in the small range. The number of
corners of any shape of size n has square at most 2n. In the other
ranges, count the choices in the first one or two rows and bound the
cost of deleting cells off these rows separately.
-/

namespace HookAudit.Limits
open Finset Sporadic Cells Rows

variable {a : Shape} {n i b : ℕ}

/-- The small range and both long-row ranges use 256 bits.
The range with a long second row uses 384 bits. -/
inductive Range (a : Shape) : ℕ → Prop where
  | small (size : a.sum ≤ 80) : Range a 255
  | longRow (size : a.sum ≤ 599) (tail : (a.drop 1).sum ≤ 26) : Range a 255
  | twoRows (size : a.sum ≤ 339) (tail : (a.drop 2).sum ≤ 4) : Range a 383

private def choices (a : Shape) :=
  (List.range a.length).filter fun i => a[i+1]?.getD 0 < a[i]?.getD 0

private def picks (a : Shape) := (choices a).toFinset

private theorem mem_picks : i ∈ picks a ↔ corner a i := by
  simp only [picks, choices, List.mem_toFinset, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨valid h, h⟩⟩

private theorem count :
    (tableaux (n+1) a).length = ∑ i ∈ picks a, (tableaux n (remove a i)).length := by
  have nd : (choices a).Nodup := (List.nodup_range).filter _
  rw [picks, List.sum_toFinset _ nd]
  simp only [tableaux, children, List.length_flatMap, List.map_map, Function.comp_def,
    List.length_map, remove, choices]

private theorem width_sum (a : Shape) :
    ∑ i ∈ range a.length, width a i = a.sum := by
  induction a with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, sum_range_succ', List.sum_cons]
    change (∑ i ∈ range l.length, width l i) + x = _
    rw [ih, add_comm]

private theorem tail_width (a : Shape) (b : ℕ) : width a b ≤ (a.drop b).sum := by
  induction a generalizing b with
  | nil => simp [width]
  | cons x l ih =>
    cases b with
    | zero => simp [width]
    | succ j => exact ih j

private theorem few (h : Antitone (width a)) (S : Finset ℕ)
    (sub : S ⊆ picks a) (lo : ∀ i ∈ S, b ≤ i) :
    S.card ≤ width a b := by
  have strict {i j : ℕ} (hi : i ∈ S) (lt : i < j) : width a j < width a i :=
    (h (show i + 1 ≤ j from lt)).trans_lt (mem_picks.mp (sub hi))
  have inj : Set.InjOn (width a) (S : Set ℕ) := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with lt | e | gt
    · exact ((strict hi lt).ne eq.symm).elim
    · exact e
    · exact ((strict hj gt).ne eq).elim
  have img : S.image (width a) ⊆ Icc 1 (width a b) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_Icc.mpr ⟨Nat.zero_lt_of_lt (mem_picks.mp (sub hi)), h (lo i hi)⟩
  have card := card_le_card img
  rwa [card_image_of_injOn inj, Nat.card_Icc, Nat.add_sub_cancel] at card

private theorem triangle (h : Antitone (width a)) (S : Finset ℕ) (sub : S ⊆ picks a) :
    S.card * (S.card + 1) ≤ 2 * ∑ i ∈ S, width a i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e | live
    · simp [e]
    let i := S.min' live
    have mem : i ∈ S := S.min'_mem live
    have w : S.card ≤ width a i := few h S sub fun j hj => S.min'_le j hj
    have smaller := ih (S.erase i) (erase_ssubset mem) ((erase_subset _ _).trans sub)
    have eq : S.card = (S.erase i).card + 1 := (card_erase_add_one mem).symm
    rw [← sum_erase_add _ _ mem, eq]
    rw [eq] at w
    rw [show ∀ x : ℕ, (x+1)*(x+1+1)=x*(x+1)+2*(x+1) from fun x => by ring]
    omega

private theorem small_branch (h : Antitone (width a)) :
    (picks a).card ^ 2 ≤ 2 * a.sum := by
  have sub : picks a ⊆ range a.length :=
    fun _ hi => mem_range.mpr (valid (mem_picks.mp hi))
  have bound : ∑ i ∈ picks a, width a i ≤ ∑ i ∈ range a.length, width a i :=
    sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _
  rw [width_sum] at bound
  have t := triangle h (picks a) Subset.rfl
  rw [Nat.mul_succ] at t
  rw [pow_two]
  omega

/-- The number of standard tableaux squared is at most 2^n n!.
This weaker bound avoids using a general correspondence. -/
theorem square_count (h : Antitone (width a)) (size : a.sum = n) :
    (tableaux n a).length ^ 2 ≤ 2 ^ n * n.factorial := by
  induction n generalizing a with
  | zero => simp [tableaux, size]
  | succ n ih =>
    have cap : ∀ i ∈ picks a, (tableaux n (remove a i)).length ^ 2 ≤
        2^n * n.factorial := by
      intro i hi
      have c := mem_picks.mp hi
      exact ih (dec_remove h c) (by have := size_remove c; omega)
    rw [count]
    rcases (picks a).eq_empty_or_nonempty with e | live
    · simp [e]
    obtain ⟨i,hi,big⟩ := exists_max_image _ (fun j => (tableaux n (remove a j)).length) live
    have bnd : (∑ j ∈ picks a, (tableaux n (remove a j)).length) ≤
        ∑ _ ∈ picks a, (tableaux n (remove a i)).length := sum_le_sum big
    rw [sum_const, Nat.nsmul_eq_mul] at bnd
    apply (Nat.pow_le_pow_left bnd 2).trans
    rw [mul_pow]
    apply (Nat.mul_le_mul (small_branch h) (cap i hi)).trans
    rw [size, pow_succ, Nat.factorial_succ]
    exact le_of_eq (by ring)

private theorem delete_tail (hc : corner a i) (b : ℕ) :
    ((remove a i).drop b).sum =
      if i < b then (a.drop b).sum else (a.drop b).sum - 1 := by
  induction b generalizing a i with
  | zero => simpa using (Nat.eq_sub_of_add_eq (size_remove hc))
  | succ b ih =>
    cases a with
    | nil => simp [corner,width] at hc
    | cons x l =>
      cases i with
      | zero => simp [remove]
      | succ i =>
        have h : corner l i := hc
        simpa [remove] using ih h

/-- Keep b leading rows. A corner in these rows costs one of b choices.
The remaining corners consume a cell of the tail. -/
theorem tail_count (h : Antitone (width a)) (size : a.sum = n) (b : ℕ) (pos : 1 ≤ b) :
    (tableaux n a).length ≤ b^n * n^(a.drop b).sum := by
  induction n generalizing a with
  | zero =>
    have z : (a.drop b).sum = 0 := by
      have := List.sum_take_add_sum_drop a b
      omega
    simp [tableaux,size,z]
  | succ n ih =>
    let m := (a.drop b).sum
    let L := (picks a).filter fun i => i < b
    let U := (picks a).filter fun i => ¬i < b
    let v i := (tableaux n (remove a i)).length
    have low : L.card ≤ b := by
      have sub : L ⊆ range b := fun _ hi => mem_range.mpr (mem_filter.mp hi).2
      exact (card_le_card sub).trans (by simp)
    have high : U.card ≤ m := (few h U (filter_subset _ _)
      (fun _ hi => Nat.le_of_not_gt (mem_filter.mp hi).2)).trans (tail_width _ _)
    have one (i) (hi : i ∈ picks a) :
        v i ≤ b^n * n^(if i < b then m else m-1) := by
      have hc := mem_picks.mp hi
      have step := ih (dec_remove h hc) (by have := size_remove hc; omega)
      rw [delete_tail hc b] at step
      exact step
    have left : ∑ i ∈ L, v i ≤ b * (b^n * n^m) := by
      apply le_trans (b := ∑ _ ∈ L, b^n * n^m)
      · apply sum_le_sum
        intro i hi
        obtain ⟨c,lt⟩ := mem_filter.mp hi
        simpa only [ite_eq_left lt] using one i c
      · rw [sum_const, Nat.nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ low
    have right : ∑ i ∈ U, v i ≤ m * (b^n * n^(m-1)) := by
      apply le_trans (b := ∑ _ ∈ U, b^n * n^(m-1))
      · apply sum_le_sum
        intro i hi
        obtain ⟨c,ge⟩ := mem_filter.mp hi
        simpa only [ite_eq_right ge] using one i c
      · rw [sum_const, Nat.nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ high
    have sum : ∑ i ∈ picks a, v i ≤ b * (b^n * n^m) + m * (b^n * n^(m-1)) := by
      rw [← sum_filter_add_sum_filter_not (p := fun i => i < b)]
      exact Nat.add_le_add left right
    have bin : n^m + m*n^(m-1) ≤ (n+1)^m := by
      simpa only [Nat.cast_id,mul_one] using
        (pow_add_mul_le_add_pow (a := n) (b := 1) (Nat.zero_le _) (Nat.zero_le _) m)
    rw [count]
    apply sum.trans
    apply le_trans _ (Nat.mul_le_mul_left (b^(n+1)) bin)
    calc
      _ ≤ b * (b^n * n^m) + b * (m * (b^n * n^(m-1))) :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_left _ pos) _
      _ = _ := by ring

theorem size_bound (p : a.Pairwise (· ≥ ·)) {e : ℕ} (kind : Range a e) :
    (tableaux a.sum a).length < 2^e := by
  have h := decreasing p
  cases kind with
  | small size =>
    have t := (square_count h rfl).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) size)
        (Nat.factorial_le size))
    by_contra! bad
    have z := (Nat.pow_le_pow_left bad 2).trans t
    exact (by decide +kernel : ¬(2^255)^2 ≤ 2^80 * Nat.factorial 80) z
  | longRow size tail =>
    have k := tail_count h rfl 1 le_rfl
    rw [one_pow, one_mul] at k
    exact (k.trans ((Nat.pow_le_pow_left size _).trans
      (Nat.pow_le_pow_right (by decide : 0 < 599) tail))).trans_lt (by decide +kernel)
  | twoRows size tail =>
    have k := tail_count h rfl 2 (by decide)
    exact (k.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) size)
      ((Nat.pow_le_pow_left size _).trans
        (Nat.pow_le_pow_right (by decide : 0 < 339) tail)))).trans_lt (by decide +kernel)

private theorem count_list (u : List ℕ) (d s : ℕ) :
    ∑ i ∈ range d, (u.count (i+s) : ℤ) ≤ (u.length : ℤ) := by
  induction u with
  | nil => simp
  | cons x l ih =>
    have extra : (∑ i ∈ range d, (if x = i+s then (1:ℤ) else 0)) ≤ 1 := by
      have sub : ((range d).filter fun i => x = i+s) ⊆ {x-s} := by
        intro i hi
        exact mem_singleton.mpr (by have := (mem_filter.mp hi).2; omega)
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have := card_le_card sub
      rw [card_singleton] at this
      omega
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, sum_add_distrib, List.length_cons]
    omega

theorem coefficients_bound (p : a.Pairwise (· ≥ ·)) {e : ℕ}
    (kind : Range a e) (D s : ℕ) :
    ∑ i ∈ range (D+1), shifted a s i < (2:ℤ)^e := by
  have h := count_list (indices a) (D+1) s
  rw [indices, List.length_map] at h
  apply h.trans_lt
  exact_mod_cast size_bound p kind

/-- Cancel first, then process remaining powers in increasing order.
At degree j+1 at most one of the two lists of passes is nonempty. -/
def schedule (N H : List ℕ) : ℕ → List Step
  | 0 => []
  | j+1 =>
    let u := (1 :: N).count (j+1)
    let v := H.count (j+1)
    schedule N H j ++ (List.replicate (v-u) (.divide j) ++
      List.replicate (u-v) (.multiply (j+1)))

private theorem append (l r : List Step) :
    numerator (l ++ r) = numerator l ++ numerator r ∧
    denominator (l ++ r) = denominator l ++ denominator r := by
  induction l with
  | nil => simp [numerator,denominator]
  | cons t l ih => cases t <;> simp [numerator,denominator,ih.1,ih.2]

private theorem divides (n j : ℕ) :
    numerator (List.replicate n (.divide j)) = [] ∧
    denominator (List.replicate n (.divide j)) = List.replicate n (j+1) := by
  induction n <;> simp_all [List.replicate_succ,numerator,denominator]

private theorem multiplies (n j : ℕ) :
    numerator (List.replicate n (.multiply j)) = List.replicate n j ∧
    denominator (List.replicate n (.multiply j)) = [] := by
  induction n <;> simp_all [List.replicate_succ,numerator,denominator]

private theorem passes_at (N H : List ℕ) (K i : ℕ) :
    (numerator (schedule N H K)).count i =
      (if 0 < i ∧ i ≤ K then (1 :: N).count i - H.count i else 0) ∧
    (denominator (schedule N H K)).count i =
      (if 0 < i ∧ i ≤ K then H.count i - (1 :: N).count i else 0) := by
  induction K with
  | zero =>
    simp only [schedule,numerator,denominator,List.count_nil]
    split_ifs <;> omega
  | succ K ih =>
    simp only [schedule, (append _ _).1, (append _ _).2, (divides _ _).1,
      (divides _ _).2, (multiplies _ _).1, (multiplies _ _).2, List.count_append,
      List.count_nil, List.count_replicate, beq_iff_eq, ih.1, ih.2]
    by_cases atK : K+1 = i
    · subst i
      simp
    · rw [ite_eq_right atK, ite_eq_right atK]
      split_ifs <;> omega

theorem schedule_matches {N H : List ℕ} (hn : ∀ i ∈ N, 0 < i)
    (hh : ∀ i ∈ H, 0 < i) (K : ℕ) : Matches K N H (schedule N H K) := by
  intro i hi
  obtain ⟨num,den⟩ := passes_at N H K i
  rw [num,den]
  by_cases zero : i = 0
  · subst i
    have n0 : 0 ∉ (1 :: N) := by
      simp only [List.mem_cons]
      exact fun h => Nat.lt_irrefl 0 (hn 0 (h.resolve_left (by decide)))
    have h0 : 0 ∉ H := fun h => Nat.lt_irrefl 0 (hh 0 h)
    simp [List.count_eq_zero_of_not_mem n0,List.count_eq_zero_of_not_mem h0]
  · rw [ite_eq_left (show 0 < i ∧ i ≤ K by omega), ite_eq_left (show 0 < i ∧ i ≤ K by omega)]
    omega

/-- Starting with a normalized product identity for the tableau counts,
derive symmetry, the size bound and the schedule automatically. -/
theorem audit (p : a.Pairwise (· ≥ ·)) {e : ℕ} (kind : Range a e)
    (H N : List ℕ) (D s : ℕ)
    (formula : factors H (shifted a s) = factors N start)
    (hn : ∀ i ∈ N, 0 < i) (hh : ∀ i ∈ H, 0 < i)
    (len : H.length = N.length) (deg : N.sum = D + H.sum) :
    Unimodal D (shifted a s) ↔ dips (2^e) D (schedule N H (D/2)) = [] := by
  have fin : Families.Polynomial (shifted a s) :=
    ⟨limit a, fun i hi => beyond a (i+s) (by omega)⟩
  exact dips_empty _ formula hh (schedule_matches hn hh _)
    (Families.symmetric formula hh len deg fin)
    (fun _ _ => Int.natCast_nonneg _) (coefficients_bound p kind D s)

/-- The loop for the four-by-two example, starting from the hook lengths. -/
theorem sample :
    dips (2^255) 12 (schedule [1,2,3,4,5,6,7,8] [5,4,3,2,4,3,2,1] 6) = [1,5] := by
  decide +kernel

end HookAudit.Limits
