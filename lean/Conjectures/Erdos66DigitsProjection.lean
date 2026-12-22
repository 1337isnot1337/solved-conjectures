module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsProjection.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteDecoder
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators

/-! Raw digits for the sixteen planes. The initial factor M includes
all slope indices and the buffer. No assumption on either summand being
in the accepted word set is needed for the borrow formula. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit.Raw
open Remote

def pos (p M f j : ℕ) := M * (p*f)^j

def tail (p M f x j : ℕ) := x / pos p M f j

def value (p M f x j : ℕ) : ZMod p := tail p M f x j

def proj (p M f x : ℕ) : Planes (ZMod p) :=
  fun i ↦ (value p M f x (2*i.val), value p M f x (2*i.val+1))

def carry (x y d : ℕ) : Bool := decide (d ≤ x % d + y % d)

def shifts (p : ℕ) : Finset (Planes (ZMod p)) :=
  (univ : Finset (Planes Bool)).image
    (fun b i ↦ (((b i).1.toNat : ZMod p), ((b i).2.toNat : ZMod p)))

theorem shifts_card (p : ℕ) : #(shifts p) ≤ 2^32 := by
  refine card_image_le.trans ?_
  change #(univ : Finset (Fin 16 → Bool × Bool)) ≤ 2^32
  rw [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  exact le_rfl

variable {p M f K Q : ℕ}

theorem pos_pos (hp : 0 < p) (hM : 0 < M) (hf : 0 < f) (j : ℕ) :
    0 < pos p M f j := Nat.mul_pos hM (pow_pos (Nat.mul_pos hp hf) _)

theorem div_add (x y : ℕ) {d : ℕ} (hd : 0 < d) :
    (x+y)/d = x/d+y/d+(carry x y d).toNat := by
  rw [Nat.add_div hd]
  by_cases h : d ≤ x%d + y%d <;> simp [carry, h]

theorem value_add (hp : 0 < p) (hM : 0 < M) (hf : 0 < f) (x y j : ℕ) :
    value p M f (x+y) j - value p M f y j - (carry x y (pos p M f j)).toNat =
      value p M f x j := by
  unfold value tail
  rw [div_add x y (pos_pos hp hM hf j), Nat.cast_add, Nat.cast_add, add_sub_right_comm,
    add_sub_cancel_right, add_sub_cancel_right]

theorem borrow (hp : 0 < p) (hM : 0 < M) (hf : 0 < f) (x y : ℕ) :
    ∃ h ∈ shifts p, proj p M f (x+y) - proj p M f y - h = proj p M f x := by
  let b : Planes Bool := fun i ↦ (carry x y (pos p M f (2*i.val)),
    carry x y (pos p M f (2*i.val+1)))
  refine ⟨_, mem_image_of_mem _ (mem_univ b), ?_⟩
  funext i
  exact Prod.ext (value_add hp hM hf x y (2*i.val))
    (value_add hp hM hf x y (2*i.val+1))

def fillers (p M f : ℕ) (hf : 0 < f) (x : ℕ) : Fin 32 → Fin f :=
  fun j ↦ ⟨(tail p M f x j.val / p) % f, Nat.mod_lt _ hf⟩

theorem tail_succ (p M f x j : ℕ) :
    tail p M f x (j+1) = tail p M f x j / p / f := by
  simp only [tail, pos, pow_succ, Nat.div_div_eq_div_mul, Nat.mul_assoc]

theorem value_eq {x y : ℕ} (he : proj p M f x = proj p M f y)
    {j : ℕ} (hj : j < 32) : value p M f x j = value p M f y j := by
  let i : Fin 16 := ⟨j/2, by omega⟩
  have H := congrFun he i
  rcases (show j = 2*i.val ∨ j = 2*i.val+1 by unfold i; simp; omega) with h | h
  · rw [h]
    exact congrArg Prod.fst H
  · rw [h]
    exact congrArg Prod.snd H

theorem eq_of_mod_div {a b d : ℕ} (hm : a%d = b%d) (hd : a/d = b/d) : a = b := by
  calc
    _ = a%d + d*(a/d) := (Nat.mod_add_div _ _).symm
    _ = b := by rw [hm, hd, Nat.mod_add_div]

theorem tail_eq (hf : 0 < f) {x y : ℕ} (he : proj p M f x = proj p M f y)
    (hfill : fillers p M f hf x = fillers p M f hf y)
    (ht : tail p M f x 32 = tail p M f y 32) :
    ∀ j ≤ 32, tail p M f x j = tail p M f y j := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | of_succ j hj ih =>
    rw [tail_succ, tail_succ] at ih
    have H : tail p M f x j % p = tail p M f y j % p :=
      (ZMod.natCast_eq_natCast_iff' _ _ p).mp (value_eq he hj)
    have hval := congrArg Fin.val (congrFun hfill ⟨j,hj⟩)
    exact eq_of_mod_div H (eq_of_mod_div hval ih)
  | self => exact ht

theorem size (hp : 0 < p) (hM : 0 < M) (hf : 0 < f)
    (hQ : Q ≤ K * pos p M f 32) (a : Planes (ZMod p)) :
    #((range Q).filter (fun x ↦ proj p M f x = a)) ≤ K * (M * f^32) := by
  let T := range K ×ˢ range M ×ˢ (univ : Finset (Fin 32 → Fin f))
  have hc : #T = K*(M*f^32) := by
    simp [T]
  rw [← hc]
  refine card_le_card_of_injOn (fun x ↦ (tail p M f x 32, x%M, fillers p M f hf x)) ?_ ?_
  · intro x hx
    have hlt := (mem_range.mp (mem_filter.mp hx).1).trans_le hQ
    exact mk_mem_product (mem_range.mpr ((Nat.div_lt_iff_lt_mul (pos_pos hp hM hf 32)).mpr hlt))
      (mk_mem_product (mem_range.mpr (Nat.mod_lt x hM)) (mem_univ _))
  · intro x hx y hy hxy
    have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have ht := tail_eq hf he (congrArg (fun t ↦ t.2.2) hxy) (congrArg Prod.fst hxy) 0
      (Nat.zero_le _)
    simp only [tail, pos, pow_zero, Nat.mul_one] at ht
    exact eq_of_mod_div (congrArg (fun t ↦ t.2.1) hxy) ht

def decoder (p M f K Q : ℕ) [hp : Fact p.Prime] (hM : 0 < M) (hf : 0 < f)
    (hQ : Q ≤ K * pos p M f 32) : Decoder (ZMod p) Q where
  π := proj p M f
  H := shifts p
  K := K * (M * f^32)
  borrow x _ y _ := borrow hp.out.pos hM hf x y
  size a := by
    refine le_trans (le_of_eq ?_) (size hp.out.pos hM hf hQ a)
    exact congrArg Finset.card (filter_congr_decidable (range Q) (fun x ↦ proj p M f x = a) _)

end Erdos66.Digit.Raw
