module

public import Conjectures.MajorityTournament.Transfer
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Summing the adjustments and identifying the two types of triple

Each pair contributes its weight once. A tie at a position has length
at least two, so both immediate predecessors have degree at most that
of the tied position. Each of the two discounts is therefore covered by
the corresponding credit.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament.Charge
open Finset
open scoped Classical

theorem previous_win {n x : ℕ} {G : ℕ → ℕ → Prop} (ho : Ordered n G)
    (hx : x + 1 < n) : G (x+1) x := by
  have h := ho.left _ hx x (by omega)
  by_contra hn
  rw [interval,Nat.Ico_succ_singleton,card_filter] at h
  simp [-sum_boole,hn] at h

private theorem triple_count (G : ℕ → ℕ → Prop) (x i : ℕ) :
    (slots G x i).card =
      (if G x (3*i) then 1 else 0) + (if G x (3*i+1) then 1 else 0) +
      (if G x (3*i+2) then 1 else 0) := by
  rw [slots,card_filter,Fin.sum_univ_three]
  rfl

theorem ordered_block {m i : ℕ} {G : ℕ → ℕ → Prop} (ho : Ordered (3*m) G)
    (hi : i < m) :
    let c := fun r : ℕ => (slots G (3*i+r) i).card
    (c 0 = 0 ∧ c 1 = 1 ∧ c 2 = 2) ∨
    (c 0 = 1 ∧ c 1 = 1 ∧ c 2 = 1 ∧ isTie G (3*i+2) = true) := by
  have ha : 3*i ∈ range (3*m) := mem_range.mpr (by omega)
  have hb : 3*i+1 ∈ range (3*m) := mem_range.mpr (by omega)
  have hc : 3*i+2 ∈ range (3*m) := mem_range.mpr (by omega)
  have hab := previous_win ho (mem_range.mp hb)
  have hbc : G (3*i+2) (3*i+1) := previous_win ho (x := 3*i+1) (mem_range.mp hc)
  have hab' := (ho.pair _ hb _ ha (by omega)).mp hab
  have hbc' := (ho.pair _ hc _ hb (by omega)).mp hbc
  have hca := ho.pair _ hc _ ha (by omega)
  simp only [Nat.add_zero,triple_count,ho.loopless _ ha,ho.loopless _ hb,
    ho.loopless _ hc,hab,hab',hbc,hbc',ite_true,ite_false]
  by_cases h : G (3*i+2) (3*i)
  · left
    simp [h,hca.mp h]
  have hr : G (3*i) (3*i+2) := (ho.pair _ ha _ hc (by omega)).mpr h
  right
  simp only [h,hr,ite_false,ite_true,isTie,decide_eq_true_eq]
  refine ⟨trivial,trivial,trivial,3*i,by omega,?_⟩
  have e : Ico (3*i) (3*i+2) = {3*i,3*i+1} := by
    ext y
    simp only [mem_Ico,mem_insert,mem_singleton]
    omega
  rw [interval,e,card_filter]
  simp [-sum_boole,h,hbc]

variable {m : ℕ} {G : ℕ → ℕ → Prop} {W : ℕ → ℕ → ℕ} {T : ℕ → ℕ → ℕ → ℕ}

private theorem prizes (ho : Ordered (3*m) G) (hm : 160 ≤ m) (hw : WeightsOK W T) :
    (∑ x ∈ range 84, ∑ y ∈ range 84, W x y) / 2 =
      ∑ x ∈ range 84, prize W G x := by
  let p x y := if G x y then W x y else 0
  have pair (x) (hx : x ∈ range 84) (y) (hy : y ∈ range 84) :
      W x y = p x y + p y x := by
    rw [mem_range] at hx hy
    by_cases e : x = y
    · subst y
      simp [p,hw.within x hx x hx rfl]
    have g := ho.pair x (mem_range.mpr (by omega)) y (mem_range.mpr (by omega)) e
    by_cases h : G y x <;> simp [p,g,h,hw.symm x hx y hy]
  have h := sum_congr (s₁ := range 84) rfl (fun x hx =>
    sum_congr (s₁ := range 84) rfl (pair x hx))
  simp only [sum_add_distrib] at h
  rw [sum_comm (f := fun x y => p y x)] at h
  rw [h]
  change (_ + _) / 2 = ∑ x ∈ range 84, ∑ y ∈ range 84, p x y
  omega

private theorem tie_le {n x k : ℕ} (ho : Ordered n G) (hx : x+k < n)
    (hk : k ∈ ({1,2} : Finset ℕ)) (ht : isTie G (x+k) = true) :
    deg (range n) G x ≤ deg (range n) G (x+k) := by
  obtain ⟨a,ha,he⟩ := (of_decide_eq_true ht : Tied G (x+k))
  simp only [mem_insert,mem_singleton] at hk
  exact ho.tie _ hx a ha.le he x (by omega) (by omega)

private theorem shift_sum (ho : Ordered (3*m) G) (hm : 160 ≤ m) (hw : WeightsOK W T)
    {k : ℕ} (hk : k ∈ ({1,2} : Finset ℕ)) :
    (∑ x ∈ range 84, if isTie G x then T x k (min (deg (range (3*m)) G x) 43) else 0) ≤
      ∑ x ∈ range 84, T (x+k) k (min (deg (range (3*m)) G x) 43) := by
  have hkl : k ≤ 84 := by simp at hk; omega
  conv_lhs => rw [← Nat.add_sub_of_le hkl,sum_range_add]
  have hz : (∑ x ∈ range k, if isTie G x then
      T x k (min (deg (range (3*m)) G x) 43) else 0) = 0 := by
    apply sum_eq_zero
    intro x hx
    have h := mem_range.mp hx
    rw [hw.previous x (by omega) k hk _ (min_le_right _ _) h]
    simp
  rw [hz,zero_add]
  refine le_trans ?_ (sum_le_sum_of_subset (range_mono (Nat.sub_le 84 k)))
  apply sum_le_sum
  intro x hx
  have hl := mem_range.mp hx
  rw [Nat.add_comm k x]
  split
  · rename_i ht
    exact hw.mono _ (by omega) _ hk _ (min_le_right _ _) _
      (min_le_min (tie_le ho (by omega) hk ht) le_rfl)
  exact Nat.zero_le _

private theorem offsets (ho : Ordered (3*m) G) (hm : 160 ≤ m) (hw : WeightsOK W T) :
    84000000 ≤ ∑ x ∈ range 84, offsetCharge T x (deg (range (3*m)) G x) (isTie G x) := by
  let d (x : ℕ) := deg (range (3*m)) G x
  have hdebit : (∑ x ∈ range 84, debits T x (d x) (isTie G x)) ≤
      ∑ x ∈ range 84, credits T x (d x) := by
    have he (x) : debits T x (d x) (isTie G x) =
        (if isTie G x then T x 1 (min (d x) 43) else 0) +
        (if isTie G x then T x 2 (min (d x) 43) else 0) := by
      unfold debits
      split <;> simp
    simp only [he,credits,sum_add_distrib]
    exact Nat.add_le_add (shift_sum ho hm hw (by simp)) (shift_sum ho hm hw (by simp))
  have each (x) (_ : x ∈ range 84) :
      1000000 + credits T x (d x) ≤
        offsetCharge T x (d x) (isTie G x) + debits T x (d x) (isTie G x) := by
    unfold offsetCharge
    omega
  have h := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul] at h
  change 84000000 ≤ ∑ x ∈ range 84, offsetCharge T x (d x) (isTie G x)
  omega

theorem adjustments (ho : Ordered (3*m) G) (hm : 160 ≤ m) (hw : WeightsOK W T) :
    (∑ x ∈ range 84, ∑ y ∈ range 84, W x y) / 2 + 84000000 ≤
      ∑ x ∈ range 84, (prize W G x + offsetCharge T x (deg (range (3*m)) G x) (isTie G x)) := by
  rw [prizes ho hm hw,sum_add_distrib]
  exact Nat.add_le_add_left (offsets ho hm hw) _

end MajorityTournament.Charge
