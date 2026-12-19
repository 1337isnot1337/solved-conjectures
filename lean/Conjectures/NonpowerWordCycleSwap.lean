import Conjectures.NonpowerWordDrift
import Conjectures.FerayWordCycleFixedSubsets

/-! Cycle count under a single cut, including fixed points. Reuse the original
Féray count of invariant subsets. Merging removes one independent binary choice,
and splitting is the inverse operation. -/

namespace FerayNonpower

open Equiv Equiv.Perm FerayConjugatePowerWord.Cycles
open scoped Classical Pointwise
noncomputable section

variable {V : Type*} [DecidableEq V] {P : Perm V} {u v : V}

def StableSet (P : Perm V) (s : Set V) : Prop := ∀ z, P z ∈ s ↔ z ∈ s

omit [DecidableEq V] in
theorem stable_iff_fixed (P : Perm V) (s : Set V) :
    StableSet P s ↔ s ∈ MulAction.fixedBy (Set V) P :=
  (MulAction.set_mem_fixedBy_iff s P).symm

theorem stable_swap {s : Set V} (he : u ∈ s ↔ v ∈ s) :
    StableSet (P * swap u v) s ↔ StableSet P s := by
  have e (x : V) : swap u v x ∈ s ↔ x ∈ s := by
    by_cases hx : x = u
    · rw [hx, swap_apply_left]; exact he.symm
    by_cases hy : x = v
    · rw [hy, swap_apply_right]; exact he
    rw [swap_apply_of_ne_of_ne hx hy]
  constructor
  · intro h x
    have hh := h (swap u v x)
    rwa [mul_apply, swap_apply_self, e] at hh
  · intro h x
    rw [mul_apply, h, e]

theorem stable_after_merge [Finite V] {s : Set V} (hd : ¬ P.SameCycle u v)
    (h : StableSet (P * swap u v) s) : u ∈ s ↔ v ∈ s := by
  have aux (k : ℕ) : (P ^ k) (P u) ∈ s ↔ P u ∈ s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply]
      by_cases hx : (P ^ k) (P u) = u
      · rw [hx]
      have hy : (P ^ k) (P u) ≠ v := by
        intro he
        apply hd
        rw [← he, sameCycle_pow_right, sameCycle_apply_right]
      have ht := h ((P ^ k) (P u))
      rw [mul_apply, swap_apply_of_ne_of_ne hx hy] at ht
      exact ht.trans ih
  have hc : P.SameCycle (P u) u := sameCycle_apply_left.mpr (SameCycle.refl _ _)
  obtain ⟨k,hk⟩ := hc.exists_nat_pow_eq
  have he := aux k
  rw [hk] at he
  have hv := h v
  rw [mul_apply, swap_apply_right] at hv
  exact he.trans hv

/-- Toggle precisely the cycle containing u. -/
def toggleCycle (P : Perm V) (u : V) (s : Set V) : Set V :=
  {x | if P.SameCycle u x then x ∉ s else x ∈ s}

omit [DecidableEq V] in
theorem toggle_involution (P : Perm V) (u : V) : Function.Involutive (toggleCycle P u) := by
  intro s
  ext x
  by_cases h : P.SameCycle u x <;> simp [toggleCycle, h]

omit [DecidableEq V] in
theorem toggle_stable {s : Set V} (h : StableSet P s) (u : V) :
    StableSet P (toggleCycle P u s) := by
  intro z
  simp only [toggleCycle, Set.mem_ofPred_eq, sameCycle_apply_right, h z]

omit [DecidableEq V] in
theorem toggle_agree {s : Set V} (hd : ¬ P.SameCycle u v) :
    (u ∈ toggleCycle P u s ↔ v ∈ toggleCycle P u s) ↔ ¬ (u ∈ s ↔ v ∈ s) := by
  simp only [toggleCycle, Set.mem_ofPred_eq, hd, SameCycle.refl, ite_true, ite_false]
  tauto

theorem merge_choices [Finite V] (hd : ¬ P.SameCycle u v) :
    Nonempty (({s // StableSet (P * swap u v) s} × Bool) ≃ {s // StableSet P s}) := by
  let A := {s // StableSet (P * swap u v) s}
  let B := {s // StableSet P s}
  have equal (s : A) := stable_after_merge hd s.property
  have stable (s : A) := (stable_swap (P := P) (equal s)).mp s.property
  let f : A × Bool → B := fun p =>
    if p.2 then ⟨toggleCycle P u p.1.val,toggle_stable (stable p.1) u⟩
    else ⟨p.1.val,stable p.1⟩
  have bit (s : A) (b : Bool) :
      ((u ∈ (f (s,b)).val ↔ v ∈ (f (s,b)).val) ↔ b = false) := by
    cases b
    · exact iff_of_true (equal s) rfl
    · exact iff_of_false (fun h => (toggle_agree hd).mp h (equal s)) (by decide)
  have hinj : Function.Injective f := by
    rintro ⟨s,b⟩ ⟨t,d⟩ he
    have heq := bit s b
    rw [he, bit t d] at heq
    have bd : b = d := by cases b <;> cases d <;> simp at heq ⊢
    subst d
    have ev := congrArg Subtype.val he
    have est : s = t := by
      apply Subtype.ext
      cases b
      · exact ev
      · exact (toggle_involution P u).injective ev
    rw [est]
  have hsurj : Function.Surjective f := by
    rintro ⟨s,hs⟩
    by_cases he : u ∈ s ↔ v ∈ s
    · exact ⟨(⟨s,(stable_swap he).mpr hs⟩,false),rfl⟩
    · have ht := (stable_swap ((toggle_agree hd).mpr he)).mpr (toggle_stable hs u)
      exact ⟨(⟨toggleCycle P u s,ht⟩,true), Subtype.ext (toggle_involution P u s)⟩
  exact ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩⟩

variable {N : ℕ}

theorem stable_count (P : Perm (Fin N)) :
    Nat.card {s // StableSet P s} = 2 ^ cycleCount P :=
  (Nat.card_congr (Equiv.subtypeEquivRight (stable_iff_fixed P))).trans (card_fixedSubsets P)

/-- A right switch on different cycles merges two cycles into one. -/
theorem cycle_merge {P : Perm (Fin N)} {u v : Fin N} (hd : ¬ P.SameCycle u v) :
    cycleCount (P * swap u v) + 1 = cycleCount P := by
  obtain ⟨e⟩ := merge_choices hd
  have h := Nat.card_congr e
  rw [Nat.card_prod, stable_count, stable_count,
    show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card], ← pow_succ] at h
  exact Nat.pow_right_injective (show 2 ≤ 2 from le_rfl) h

/-- When u and v are distinct on the same cycle, the switched orbit starting
at v follows the old arc from P u to v and can no longer reach u. -/
theorem split_separation [Finite V] (he : u ≠ v) (h : P.SameCycle u v) :
    ¬ (P * swap u v).SameCycle u v := by
  let k := Nat.find h.exists_nat_pow_eq
  have hk : (P ^ k) u = v := Nat.find_spec h.exists_nat_pow_eq
  have h0 : 0 < k := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, pow_zero, one_apply] at hk
    exact he hk
  have early {i : ℕ} (hi : i < k) : (P ^ i) u ≠ v :=
    Nat.find_min h.exists_nat_pow_eq hi
  have hu {i : ℕ} (hi : 0 < i) (hik : i ≤ k) : (P ^ i) u ≠ u := by
    intro hiu
    apply early (show k - i < k by omega)
    calc
      (P ^ (k - i)) u = (P ^ (k - i)) ((P ^ i) u) := by rw [hiu]
      _ = v := by rw [← mul_apply, ← pow_add, Nat.sub_add_cancel hik, hk]
  have arc (j : ℕ) : ∃ i : ℕ, 0 < i ∧ i ≤ k ∧ ((P * swap u v) ^ j) v = (P ^ i) u := by
    induction j with
    | zero => exact ⟨k,h0,le_rfl,by rw [pow_zero, one_apply, hk]⟩
    | succ j ih =>
      obtain ⟨i,hi,hik,hj⟩ := ih
      rw [pow_succ', mul_apply, hj, mul_apply]
      rcases hik.eq_or_lt with rfl | hlt
      · exact ⟨1,one_pos,h0,by rw [hk, swap_apply_right, pow_one]⟩
      · exact ⟨i+1, Nat.succ_pos _,hlt,by
          rw [swap_apply_of_ne_of_ne (hu hi hlt.le) (early hlt), pow_succ', mul_apply]⟩
  intro h'
  obtain ⟨j,hj⟩ := h'.symm.exists_nat_pow_eq
  obtain ⟨i,hi,hik,heq⟩ := arc j
  exact hu hi hik (heq.symm.trans hj)

theorem cycle_split {P : Perm (Fin N)} {u v : Fin N} (he : u ≠ v) (h : P.SameCycle u v) :
    cycleCount (P * swap u v) = cycleCount P + 1 := by
  have hs := cycle_merge (split_separation he h)
  rw [mul_swap_mul_self] at hs
  exact hs.symm

/-- The diagonal has drift zero, which matters for sampling with replacement. -/
theorem cycle_step (P : Perm (Fin N)) (u v : Fin N) :
    (cycleCount (P * swap u v) : ℝ) - cycleCount P =
      if u = v then 0 else if P.SameCycle u v then 1 else -1 := by
  by_cases he : u = v
  · subst v
    rw [ite_eq_left rfl, show swap u u = (1 : Perm (Fin N)) from swap_self u, mul_one, sub_self]
  rw [ite_eq_right he]
  by_cases h : P.SameCycle u v
  · rw [ite_eq_left h, cycle_split he h, Nat.cast_add, Nat.cast_one]
    ring
  · rw [ite_eq_right h, ← cycle_merge h, Nat.cast_add, Nat.cast_one]
    ring

open scoped Fin.NatCast

/-- Uniform bound even for loops and repeated endpoints in the switch stack. -/
theorem cycle_stack_bound {n : ℕ} [NeZero n] (w : Fin n → Bool) (b : Bool)
    (x y : Fin n → Fin N) (P : Perm (Fin N)) (k : ℕ) :
    |(cycleCount (P * switches w b x y k) : ℝ) - cycleCount P| ≤ k := by
  induction k generalizing P with
  | zero => simp [switches]
  | succ k ih =>
    rw [switches, ← mul_assoc, Nat.cast_succ]
    let t := if w (k : Fin n) = b then swap (x (k : Fin n)) (y (k : Fin n)) else (1 : Perm (Fin N))
    refine (abs_sub_le _ (cycleCount (P * t) : ℝ) _).trans (add_le_add (ih (P * t)) ?_)
    unfold t
    split
    · rw [cycle_step]
      split
      · norm_num
      · split <;> norm_num
    · simp

theorem cycles_bounded {n : ℕ} [NeZero n] (w : Fin n → Bool) (b : Bool) (N : ℕ) :
    BoundedChange w b n (fun P : Perm (Fin N) => (cycleCount P : ℝ)) := by
  intro P x y
  unfold cutChange
  convert cycle_stack_bound w b x y P n using 1
  congr!

end
end FerayNonpower
