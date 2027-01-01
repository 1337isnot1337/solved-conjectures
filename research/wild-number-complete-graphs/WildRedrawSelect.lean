import WildRedrawTen

/-!
# Selecting colours before redrawing

The ordinary square count weighted by retained endpoints is a sum
over retained colours. This gives a choice of colours for which the
estimate holds uniformly over all redraws.
-/

namespace WildFour.Factorization.Rooted.Design.Redraw
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  (F : Factorization V C) (z : V)

/-- Each ordinary square using colour d contributes once. -/
def degree (d : C) := ∑ Q ∈ quads z,
  if d ∈ F.doubles Q then (F.doubles Q).card - 1 else 0

private theorem incidences (o u : ℕ) :
    u * (o + u - 1) = 2 * u.choose 2 + o * u := by
  cases u with
  | zero => simp
  | succ n =>
    have eq : (n+1) * n = 2 * (n+1).choose 2 := by
      simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq n 1
    rw [← eq,← Nat.add_assoc,Nat.add_sub_cancel,Nat.mul_add,Nat.mul_comm (n+1) o,Nat.add_comm]

theorem cost (S : Finset C) :
    (∑ d ∈ univ \ S, degree F z d) = 2 * nonroot F z S + cross F z S := by
  rw [nonroot_count,cross_count,mul_sum,← sum_add_distrib]
  unfold degree
  rw [sum_comm]
  refine sum_congr rfl fun Q _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,sum_const,Nat.nsmul_eq_mul,
    ← onSet_split F S Q]
  exact incidences _ _

/-- Use r colours of degree at least k when possible, or include
all such colours otherwise. -/
theorem select (nv : Fintype.card V = 34) (r limit k : ℕ) (hr : r ≤ 33)
    (budget : 2 * nonroot F z ∅ ≤ limit + r * k)
    (small : (33-r) * (k-1) ≤ limit) :
    ∃ S : Finset C, S.card = r ∧ 2 * nonroot F z S + cross F z S ≤ limit := by
  let H := univ.filter fun d => k ≤ degree F z d
  have n : (univ : Finset C).card = 33 := card_univ.trans (colour_count F z nv)
  by_cases many : r ≤ H.card
  · obtain ⟨S,sub,sz⟩ := exists_subset_card_eq many
    refine ⟨S,sz,?_⟩
    have lower := sum_le_sum (s := S) fun d hd =>
      (show k ≤ degree F z d from (mem_filter.mp (sub hd)).2)
    rw [sum_const_nat (fun _ _ => rfl),sz] at lower
    have all := cost F z ∅
    rw [sdiff_empty,cross,sum_empty,add_zero,← sum_sdiff (subset_univ S),cost F z S] at all
    omega
  obtain ⟨S,sub,_,sz⟩ := exists_subsuperset_card_eq (subset_univ H)
    (show H.card ≤ r by omega) (show r ≤ (univ : Finset C).card by omega)
  refine ⟨S,sz,?_⟩
  rw [← cost F z S]
  have low (d) (hd : d ∈ univ \ S) : degree F z d ≤ k-1 := by
    have out : k > degree F z d := lt_of_not_ge
      (fun ge => (mem_sdiff.mp hd).2 (sub (mem_filter.mpr ⟨mem_univ _,ge⟩)))
    omega
  refine (sum_le_sum low).trans ?_
  rw [sum_const_nat (fun _ _ => rfl),card_sdiff_of_subset (subset_univ _),n,sz]
  exact small

/-- A pair of retained colours occurs for exactly C(31,r) choices
of r colours to redraw. -/
theorem nonroot_sum (nv : Fintype.card V = 34) (r : ℕ) :
    (∑ S ∈ (univ : Finset C).powersetCard r, nonroot F z S) =
      Nat.choose 31 r * nonroot F z ∅ := by
  let w := fun P => ((pieces F P).filter (z ∉ ·)).card
  have row (S : Finset C) : nonroot F z S =
      ∑ P ∈ (univ : Finset C).powersetCard 2, if S ⊆ univ \ P then w P else 0 := by
    have eq : (univ \ S).powersetCard 2 =
        ((univ : Finset C).powersetCard 2).filter (fun P => S ⊆ univ \ P) := by
      ext P
      simp [mem_powersetCard,subset_sdiff,disjoint_comm,and_comm]
    rw [nonroot,eq,sum_filter]
  rw [sum_congr rfl (fun S _ => row S),sum_comm,nonroot,sdiff_empty,mul_sum]
  refine sum_congr rfl fun P hp => ?_
  have eq : ((univ : Finset C).powersetCard r).filter (fun S => S ⊆ univ \ P) =
      (univ \ P).powersetCard r := by
    ext S
    simp [mem_powersetCard,and_comm]
  rw [← sum_filter,eq,sum_const,Nat.nsmul_eq_mul,card_powersetCard,
    card_sdiff_of_subset (subset_univ _),card_univ,colour_count F z nv,(mem_powersetCard.mp hp).2]

private theorem scale (r : ℕ) :
    Nat.choose 31 r * 1056 = Nat.choose 33 r * ((33-r)*(32-r)) := by
  calc
    _ = (Nat.choose 31 r * 32) * 33 := by rw [Nat.mul_assoc]
    _ = (Nat.choose 32 r * (32-r)) * 33 := by rw [Nat.choose_mul_succ_eq 31 r]
    _ = (Nat.choose 32 r * 33) * (32-r) := by rw [Nat.mul_right_comm]
    _ = _ := by rw [Nat.choose_mul_succ_eq 32 r,Nat.mul_assoc]

/-- An unweighted alternative, taking an average over all r-subsets. -/
theorem select_nonroot (nv : Fintype.card V = 34) (r limit : ℕ) (hr : r ≤ 33)
    (budget : (33-r)*(32-r)*nonroot F z ∅ < 1056*(limit+1)) :
    ∃ S : Finset C, S.card = r ∧ nonroot F z S ≤ limit := by
  by_contra no
  have lower (S) (hS : S ∈ (univ : Finset C).powersetCard r) :
      limit + 1 ≤ nonroot F z S :=
    lt_of_not_ge fun le => no ⟨S,(mem_powersetCard.mp hS).2,le⟩
  have h := sum_le_sum lower
  rw [sum_const_nat (fun _ _ => rfl),card_powersetCard,card_univ,colour_count F z nv,
    nonroot_sum F z nv r] at h
  have big := Nat.mul_le_mul_right 1056 h
  rw [Nat.mul_right_comm (Nat.choose 31 r),scale,Nat.mul_assoc,
    Nat.mul_comm (limit+1),Nat.mul_assoc] at big
  exact (Nat.mul_lt_mul_of_pos_left budget (Nat.choose_pos hr)).not_ge big

end WildFour.Factorization.Rooted.Design.Redraw
