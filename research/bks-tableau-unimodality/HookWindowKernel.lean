import HookSlices

/-!
# Divisors with the two weights

The kernel takes all divisors except the unit and the one possible
deletion. Its contribution below the cutoff costs nothing. Above the
cutoff we use the complementary-divisor bound.
-/

namespace HookAudit.Forms.Window
open Finset Formula

variable {n p i d : ℕ}

def rich (p d : ℕ) : Seq := fun i => w p i * logSum (second i d) i

theorem rich_nonneg (p d : ℕ) : 0 ≤ rich p d := by
  intro i
  exact mul_nonneg (by have := weight p i; omega : 0 ≤ w p i) (logSum_nonneg _ _)

private theorem lower_list (i d : ℕ) : (second i d).Nodup :=
  ((number_nodup i).erase d).erase 1

private theorem mem_list (d : ℕ) {j : ℕ} :
    j ∈ second i d ↔ j ≠ 1 ∧ j ≠ d ∧ 1 ≤ j ∧ j ≤ i := by
  rw [second,((number_nodup i).erase d).mem_erase_iff,
    (number_nodup i).mem_erase_iff,number_mem]

theorem rich_low (n d : ℕ) (low : i ≤ p) :
    2*rich p d i - 4*kernelLog n p d i ≤ 0 := by
  rw [kernelLog,Pi.sub_apply,logSum_small (above_cut n p) low,rich,w,ite_eq_left low]
  by_cases hi : 0 < i
  · have e : logSum (second i d) i ≤ logSum (second p d) i := by
      rw [logSum_set (lower_list _ _) hi,logSum_set (lower_list _ _) hi]
      apply sum_le_sum_of_subset_of_nonneg
      intro j hj
      simp only [mem_filter,List.mem_toFinset,mem_list] at hj ⊢
      exact ⟨⟨hj.1.1,hj.1.2.1,hj.1.2.2.1,hj.1.2.2.2.trans low⟩,hj.2⟩
      exact fun _ _ _ => Int.natCast_nonneg _
    omega
  rw [show i = 0 by omega,logSum_zero,logSum_zero]
  decide

private theorem split_divisors (d : ℕ) (pos : 0 < i) (le : p ≤ i) :
    logSum (second i d) i ≤ logSum (second p d) i + logSum ((numbers i).drop p) i := by
  rw [logSum_set (lower_list _ _) pos,logSum_set (lower_list _ _) pos,
    logSum_set (number_nodup i).drop pos]
  let L := (second p d).toFinset.filter (fun j => j ∣ i)
  let R := ((numbers i).drop p).toFinset.filter (fun j => j ∣ i)
  have sub : (second i d).toFinset.filter (fun j => j ∣ i) ⊆ L ∪ R := by
    intro j hj
    obtain ⟨h,v⟩ := mem_filter.mp hj
    have g := List.mem_toFinset.mp h
    obtain ⟨u,z,b⟩ := (mem_list d).mp g
    have e := number_mem.mpr b
    rw [number_split le,List.mem_append] at e
    rcases e with e|e
    · exact mem_union_left _ (mem_filter.mpr ⟨List.mem_toFinset.mpr
        ((mem_list d).mpr ⟨u,z,number_mem.mp e⟩),v⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨List.mem_toFinset.mpr e,v⟩)
  refine (sum_le_sum_of_subset_of_nonneg (f := fun j : ℕ => (j:ℤ)) sub
    (fun _ _ _ => Int.natCast_nonneg _)).trans ?_
  have b : 0 ≤ ∑ j ∈ L ∩ R, (j:ℤ) := sum_nonneg fun _ _ => by positivity
  exact (le_add_of_nonneg_right b).trans_eq sum_union_inter

theorem rich_high (n d : ℕ) (pos : 0 < p) (high : p < i) :
    (p:ℤ)*(2*rich p d i - 4*kernelLog n p d i) ≤ 6*(i:ℤ)^2 := by
  have b := logSum_large (number_nodup n).drop (above_cut n p) pos (pos.trans high)
  have c := logSum_large (number_nodup i).drop (above_cut i p) pos (pos.trans high)
  have e := split_divisors d (pos.trans high) high.le
  have u := logSum_nonneg (second p d) i
  rw [kernelLog,Pi.sub_apply,rich,w,ite_eq_right (not_le.mpr high),one_mul]
  nlinarith only [b,c,mul_le_mul_of_nonneg_left e (Int.natCast_nonneg p),
    mul_nonneg (Int.natCast_nonneg p) u]

def firstFive (p d : ℕ) : Seq := fun i => ∑ h ∈ Icc 1 5, slice p d h i

theorem five_le (p d : ℕ) : firstFive p d ≤ rich p d := by
  intro i
  by_cases hi : 0 < i
  · let S := (Icc 1 5).filter (fun h => h ∣ i ∧ i/h ≠ 1 ∧ i/h ≠ d)
    have sub : ∑ h ∈ S, ((i/h:ℕ):ℤ) ≤ logSum (second i d) i := by
      rw [logSum_set (lower_list _ _) hi]
      apply sum_le_sum_of_injOn (fun h => i/h)
      · intro a ha b hb eq
        obtain ⟨ma,da,_⟩ := mem_filter.mp ha
        obtain ⟨mb,db,_⟩ := mem_filter.mp hb
        change i/a = i/b at eq
        apply Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd hi da) (mem_Icc.mp ma).1)
        rw [Nat.div_mul_cancel da,eq,Nat.div_mul_cancel db]
      · intro j hj
        obtain ⟨h,m,rfl⟩ := mem_image.mp hj
        obtain ⟨mh,dv,x,y⟩ := mem_filter.mp m
        exact mem_filter.mpr ⟨List.mem_toFinset.mpr ((mem_list d).mpr
          ⟨x,y,Nat.div_pos (Nat.le_of_dvd hi dv) (mem_Icc.mp mh).1,Nat.div_le_self i h⟩),
          ⟨h,(Nat.div_mul_cancel dv).symm⟩⟩
      · intro j _
        exact le_rfl
      intro j _ _
      exact Int.natCast_nonneg _
    rw [rich,firstFive]
    simp only [slice,← sum_filter]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left sub (by have := weight p i; omega)
  simp [firstFive,rich,slice,show i = 0 by omega,logSum_zero]

end HookAudit.Forms.Window
