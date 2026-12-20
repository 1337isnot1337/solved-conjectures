import Conjectures.PCFLowProtect
import Conjectures.PCFHallRounds

/-! Combining neighborhood restrictions and Hall designations
at a vertex of degree at most a quarter of the degree bound. -/

namespace PCF

open Finset

variable {V C : Type} [DecidableEq V] [DecidableEq C] {N : V → Finset V}
  {A : V → Finset C} {X Y : Finset V} {W : ↥Y → Finset V}
  {P : V → Finset (Option C)} {h Δ L : ℕ}

structure Ready (N : V → Finset V) (X Y : Finset V) (h : ℕ) (W : ↥Y → Finset V)
    (P : V → Finset (Option C)) (f : V → Option C) : Prop where
  fixed : ∀ x ∈ X, f x ≠ none
  safe : ∀ v, Protected h (N v) (P v) f
  designated : ∀ i : ↥Y, ∀ x ∈ W i, f x ∉ P i.val

theorem low_cost {d : ℕ} (room : 8*(L+h) ≤ Δ) (pos : 1 ≤ h) (low : 4*d ≤ Δ) :
    d + (h*d + L*(2*h)) ≤ h*Δ := by
  have a := Nat.mul_le_mul_left h low
  have b := Nat.mul_le_mul_left h (show 8*L ≤ Δ by omega)
  have c := Nat.le_mul_of_pos_left d pos
  nlinarith

variable [Fintype V]

theorem low_step (sn : Simple N) (pos : 1 ≤ h) (room : 8*(L+h) ≤ Δ)
    (lists : ∀ x, h*Δ < (A x).card)
    (hw : Designated N (high N Δ) Y h W) (cap : ∀ v ∈ Y, (P v).card ≤ L) :
    CanFill N A (Ready N (high N Δ) Y h W P) := by
  intro f ok x hole
  have low := low_degree (N := N) (Δ := Δ) (x := x) (fun hx => ok.fixed x hx hole)
  have ex := fun v => (ok.safe v).protect
  unfold Protects at ex
  choose D size step using ex
  let J := univ.filter fun i : ↥Y => x ∈ W i
  refine ⟨(N x).biUnion D ∪ J.biUnion (fun i => P i.val),?_,?_⟩
  · have left := union_bound (N x) D (fun i _ => size i)
    have right := union_bound J (fun i => P i.val) (fun i _ => cap _ i.property)
    have sum := (card_union_le _ _).trans (Nat.add_le_add left
      (right.trans (Nat.mul_le_mul_left L (hw.load x))))
    exact ((Nat.add_le_add_left sum _).trans (low_cost room pos low)).trans_lt (lists x)
  intro c free
  rw [mem_union,not_or] at free
  refine ⟨?_,fun v => step v x c hole (fun hv hD =>
    free.1 (mem_biUnion.mpr ⟨v,sn.symm hv,hD⟩)),?_⟩
  · intro z hz
    rw [add_keeps hole z (ok.fixed z hz)]
    exact ok.fixed z hz
  intro i z hz
  by_cases ne : z = x
  · subst z
    rw [add_self]
    exact fun bad => free.2 (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hz⟩,bad⟩)
  rw [add_other ne]
  exact ok.designated i z hz

end PCF
