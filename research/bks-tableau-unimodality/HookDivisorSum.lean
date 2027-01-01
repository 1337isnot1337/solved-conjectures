import HookLogarithm
import HookPairTransfer

/-!
# Divisor estimates for the comparison product

A divisor above p has a complementary divisor at most i/p.
Only the second denominator copy can have a degree deleted.
-/

namespace HookAudit.Forms
open Finset Formula

variable {p n d i : ℕ} {ds : List ℕ}

theorem logSum_nonneg (ds : List ℕ) (i : ℕ) : 0 ≤ logSum ds i := by
  induction ds with
  | nil => exact le_refl _
  | cons d ds ih =>
    rw [logSum,Pi.add_apply,logTerm]
    split <;> omega

theorem logSum_zero (ds : List ℕ) : logSum ds 0 = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [logSum,logTerm,ih]

theorem logSum_set (nd : ds.Nodup) (hi : 0 < i) :
    logSum ds i = ∑ j ∈ ds.toFinset.filter (fun j => j ∣ i), (j:ℤ) := by
  rw [sum_filter]
  induction ds with
  | nil => simp [logSum]
  | cons d ds ih =>
    obtain ⟨no,nd'⟩ := List.nodup_cons.mp nd
    rw [logSum,Pi.add_apply,ih nd',List.toFinset_cons,sum_insert (by simpa using no)]
    simp [logTerm,hi]

theorem logSum_small (large : ∀ j ∈ ds, p < j) (le : i ≤ p) :
    logSum ds i = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have no : ¬ (0 < i ∧ d ∣ i) := by
      intro h
      have := Nat.le_of_dvd h.1 h.2
      have x := large d List.mem_cons_self
      omega
    rw [logSum,Pi.add_apply,logTerm,ite_eq_right no,zero_add]
    exact ih (fun j m => large _ (List.mem_cons_of_mem _ m))

theorem logSum_large (nd : ds.Nodup) (large : ∀ j ∈ ds, p < j)
    (pos : 0 < p) (hi : 0 < i) : (p:ℤ)*logSum ds i ≤ (i:ℤ)^2 := by
  let T := ds.toFinset.filter (fun j => j ∣ i)
  have spec (j) (m : j ∈ T) :
      p < j ∧ 0 < i/j ∧ j*(i/j) = i ∧ j ≤ i := by
    obtain ⟨h,v⟩ := mem_filter.mp m
    have b := large _ (List.mem_toFinset.mp h)
    have u := Nat.le_of_dvd hi v
    exact ⟨b,Nat.div_pos u (by omega),Nat.mul_div_cancel' v,u⟩
  have count : T.card ≤ (Icc 1 (i/p)).card := by
    apply card_le_card_of_injOn (fun j => i/j)
    · intro j m
      obtain ⟨l,z,eq,_⟩ := spec j m
      refine mem_Icc.mpr ⟨z,(Nat.le_div_iff_mul_le pos).mpr ?_⟩
      rw [mul_comm]
      exact (Nat.mul_le_mul_right _ l.le).trans_eq eq
    intro j hj k hk e
    have u := spec j hj
    have v := spec k hk
    change i/j = i/k at e
    apply Nat.eq_of_mul_eq_mul_right u.2.1
    rw [u.2.2.1,e,v.2.2.1]
  rw [Nat.card_Icc,Nat.add_sub_cancel] at count
  have bound : p*T.card ≤ i := by
    exact (Nat.mul_le_mul_left _ count).trans (Nat.mul_div_le _ _)
  have upper : logSum ds i ≤ (T.card:ℤ)*i := by
    rw [logSum_set nd hi]
    have v := sum_le_sum (s := T) (f := fun j : ℕ => (j:ℤ)) (g := fun _ => (i:ℤ))
      (fun j m => Int.ofNat_le.mpr (spec _ m).2.2.2)
    simpa only [sum_const,nsmul_eq_mul] using v
  have b : (p:ℤ)*T.card ≤ i := by exact_mod_cast bound
  refine (mul_le_mul_of_nonneg_left upper (by omega : 0 ≤ (p:ℤ))).trans ?_
  rw [← mul_assoc,sq]
  exact mul_le_mul_of_nonneg_right b (by omega)

theorem above_cut (n p : ℕ) : ∀ j ∈ (numbers n).drop p, p < j := by
  intro j h
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem h
  simp [numbers]

theorem number_nodup (n : ℕ) : (numbers n).Nodup :=
  List.nodup_range.map (show Function.Injective (fun i : ℕ => i+1) from
    fun _ _ h => Nat.add_right_cancel h)

theorem conv_mono {a b c : Seq} (pos : 0 ≤ a) (h : b ≤ c) :
    conv a b ≤ conv a c := by
  intro n
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (pos i)

def kernelLog (n p d : ℕ) := logSum (second p d) - logSum ((numbers n).drop p)

end HookAudit.Forms
