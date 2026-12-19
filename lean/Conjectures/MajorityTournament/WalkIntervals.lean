module

public import Conjectures.MajorityTournament.Walk
public import Conjectures.MajorityTournament.Budget
public import Conjectures.MajorityTournament.TransferSum
public import Conjectures.MajorityTournament.TailPrefix

/-!
# Relating walk states to intervals in the ordered tournament

The visited blocks form an interval on either side of the row's own
triple. The initial wins on each side come from the two other positions
of that triple. Without a tie the left prefix inequalities are strict.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament.Charge.WalkRow
open Finset
open scoped Classical

variable {G : ℕ → ℕ → Prop} {m x t : ℕ}

def read (G : ℕ → ℕ → Prop) (x i : ℕ) : Pattern :=
  ⟨decide (G x (3*i)),decide (G x (3*i+1)),decide (G x (3*i+2))⟩

def visited (x : ℕ) (left : Bool) (t : ℕ) : Finset ℕ :=
  if left then Ico (x/3-t) (x/3) else Ico (x/3+1) (x/3+1+t)

def collected (G : ℕ → ℕ → Prop) (x : ℕ) (left : Bool) (t : ℕ) :=
  ∑ j ∈ visited x left t, (read G x j).k

theorem visited_step {left : Bool} (h : t < steps x left) :
    visited x left (t+1) = insert (block x left t) (visited x left t) ∧
    block x left t ∉ visited x left t := by
  constructor
  · ext i
    cases left <;> simp [visited,block,steps] at * <;> omega
  cases left <;> simp [visited,block,steps] at *
  omega

theorem sum_step {left : Bool} (h : t < steps x left) (f : ℕ → ℕ) :
    (∑ i ∈ visited x left (t+1), f i) =
      (∑ i ∈ visited x left t, f i) + f (block x left t) := by
  obtain ⟨he,hn⟩ := visited_step h
  rw [he,sum_insert hn,Nat.add_comm]

theorem bit (P : Prop) [Decidable P] :
    (decide P).toNat = if P then 1 else 0 := by
  by_cases h : P <;> simp [h]

theorem read_k (G : ℕ → ℕ → Prop) (x i : ℕ) :
    (read G x i).k = (slots G x i).card := by
  rw [slots,card_filter,Fin.sum_univ_three]
  simp only [read,Pattern.k,bit]
  rfl

theorem visited_wins (G : ℕ → ℕ → Prop) (x : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (∑ j ∈ Ico a b, (read G x j).k) = interval G x (3*a) (3*b) := by
  have h := Tail.interval_join G x (Nat.zero_le (3*a)) (Nat.mul_le_mul_left 3 hab)
  rw [Tail.interval_zero,Tail.interval_zero,slot_size_sum,slot_size_sum,
    Fin.sum_univ_eq_sum_range (fun i => (slots G x i).card),
    Fin.sum_univ_eq_sum_range (fun i => (slots G x i).card)] at h
  have he : range b = range a ∪ Ico a b := by
    ext i
    simp only [mem_range,mem_union,mem_Ico]
    omega
  have hd : Disjoint (range a) (Ico a b) := by
    rw [disjoint_left]
    intro i hi hi'
    exact (Nat.not_le_of_lt (mem_range.mp hi)) (mem_Ico.mp hi').1
  rw [he,sum_union hd] at h
  simp_rw [read_k]
  exact Nat.add_left_cancel h

theorem one (G : ℕ → ℕ → Prop) (x a : ℕ) :
    interval G x a (a+1) = (decide (G x a)).toNat := by
  rw [interval,Nat.Ico_succ_singleton,card_filter,sum_singleton,bit]

theorem own (ho : Ordered (3*m) G) (hx : x < 3*m) :
    interval G x (3*(x/3)) x = (if x%3 = 2 then internal G x else x%3) ∧
    interval G x (x+1) (3*(x/3+1)) = (if x%3 = 0 then internal G x else 0) := by
  have ht : internal G x = interval G x (3*(x/3)) x + interval G x (x+1) (3*(x/3+1)) := by
    rw [internal,← Tail.interval_triple,Nat.mul_succ,
      Tail.interval_join G x (show 3*(x/3) ≤ x by omega) (by omega),
      Tail.interval_join G x (show x ≤ x+1 by omega) (by omega),one]
    simp [ho.loopless _ (mem_range.mpr hx)]
  have cases : x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 := by omega
  rcases cases with hz|hz|hz
  · have he : interval G x (3*(x/3)) x = 0 := by
      rw [show 3*(x/3) = x by omega]
      simp [interval]
    simp [hz,he,ht]
  · have hl : interval G x (3*(x/3)) x = 1 := by
      have he : x = 3*(x/3)+1 := by omega
      have hw := previous_win ho (x := 3*(x/3)) (by omega)
      conv_lhs => rhs; rw [he]
      rw [one,Bool.toNat_eq_one,decide_eq_true_eq]
      rwa [← he] at hw
    have hxr : x+1 < 3*m := by omega
    have hr := (ho.pair _ (mem_range.mpr hxr) _ (mem_range.mpr hx)
      (by omega)).mp (previous_win ho hxr)
    rw [show 3*(x/3+1) = (x+1)+1 by omega,one]
    simp [hl,hz,hr]
  have he : interval G x (x+1) (3*(x/3+1)) = 0 := by
    rw [show 3*(x/3+1) = x+1 by omega]
    simp [interval]
  simp [hz,he,ht]

theorem left_limit (ho : Ordered (3*m) G) (hx : x < 3*m) {a : ℕ} (ha : a < x) :
    x-a + (if isTie G x then 0 else 1) ≤ 2 * interval G x a x := by
  have h := ho.left x hx a ha.le
  split
  · exact h
  rename_i hn
  have he : x-a ≠ 2 * interval G x a x := fun e =>
    hn (decide_eq_true (show Tied G x from ⟨a,ha,e⟩))
  omega

theorem want_left (ho : Ordered (3*m) G) (hx : x < 3*m) (h : t < steps x true) :
    wantL x (internal G x) (isTie G x) t (collected G x true t) (read G x (block x true t)) := by
  let j := block x true t
  have hj : j+1+t = x/3 := by simp [j,block,steps] at *; omega
  have hw : interval G x (3*j+3) x =
      (if x%3 = 2 then internal G x else x%3) + collected G x true t := by
    rw [show 3*j+3 = 3*(x/3-t) by omega,
      Tail.interval_join G x (show 3*(x/3-t) ≤ 3*(x/3) by omega) (by omega),
      ← visited_wins G x (show x/3-t ≤ x/3 by omega),(own ho hx).1,Nat.add_comm]
    rfl
  have h1 := left_limit ho hx (show 3*j+2 < x by omega)
  have h2 := left_limit ho hx (show 3*j+1 < x by omega)
  have h3 := left_limit ho hx (show 3*j < x by omega)
  have he := Tail.interval_join G x (show 3*j+2 ≤ (3*j+2)+1 by omega) (show (3*j+2)+1 ≤ x by omega)
  rw [one,hw] at he
  rw [he] at h1
  rw [Tail.interval_join G x (show 3*j+1 ≤ (3*j+1)+1 by omega) (by omega),one,he] at h2
  rw [Tail.interval_join G x (show 3*j ≤ 3*j+3 by omega) (by omega),
    Tail.interval_triple,← read_k,hw] at h3
  change wantL _ _ _ _ _ (read G x j)
  dsimp only [wantL,read] at h3 ⊢
  omega

theorem want_right (ho : Ordered (3*m) G) (hm : 28 ≤ m) (hx : x < 3*m)
    (h : t < steps x false) :
    wantR x (internal G x) t (collected G x false t) (read G x (block x false t)) := by
  let j := block x false t
  have hj : j = x/3+1+t := rfl
  have hjm : j < 28 := by simp [steps] at h; omega
  have hw : interval G x (x+1) (3*j) =
      (if x%3 = 0 then internal G x else 0) + collected G x false t := by
    rw [Tail.interval_join G x (show x+1 ≤ 3*(x/3+1) by omega) (by omega),
      (own ho hx).2,← visited_wins G x (show x/3+1 ≤ j by omega)]
    rfl
  have h1 := ho.right x hx (3*j+1) (by omega)
  have h2 := ho.right x hx (3*j+2) (by omega)
  have h3 := ho.right x hx (3*j+3) (by omega)
  have he := Tail.interval_join G x (show x+1 ≤ 3*j by omega) (show 3*j ≤ 3*j+1 by omega)
  rw [hw,one] at he
  rw [he] at h1
  rw [Tail.interval_join G x (show x+1 ≤ 3*j+1 by omega) (by omega),he,one] at h2
  rw [Tail.interval_join G x (show x+1 ≤ 3*j by omega) (by omega),
    hw,Tail.interval_triple,← read_k] at h3
  change wantR _ _ _ _ (read G x j)
  dsimp only [wantR,read] at h3 ⊢
  omega

end MajorityTournament.Charge.WalkRow
