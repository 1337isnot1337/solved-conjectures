import Conjectures.PostageCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Postage
open Finset
noncomputable section

variable {h n m k r : ℕ} {pos : Bool} {A B : Finset ℤ} {x y : ℤ}

theorem Rep.cons (hx : x ∈ A) (hy : Rep A h y) : Rep A (h+1) (x+y) := by
  obtain ⟨f,hf,he⟩ := hy
  refine ⟨Fin.cons x f,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hx
    · simpa using hf j
  · rw [Fin.sum_univ_succ]
    simpa using congrArg (x + ·) he

def run (a : ℤ) (b r : ℕ) : Finset ℤ := (range r).image fun i => a + ↑(b*i)

theorem run_card (a : ℤ) (b r : ℕ) : (run a b r).card ≤ r :=
  card_image_le.trans (card_range _).le

theorem run_allowed (pos : Bool) {a : ℤ} (ha : 0 ≤ a) (b r : ℕ) :
    Allowed pos (run a b r) := by
  intro _ i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact add_nonneg ha (Int.natCast_nonneg _)

theorem run_mem {a : ℤ} {i b : ℕ} (hi : i < r) : a + ↑(b*i) ∈ run a b r :=
  mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩

def digits (r h : ℕ) := (range h).biUnion fun i => run 0 (r^i) r

theorem digits_card (r h : ℕ) : (digits r h).card ≤ h*r := by
  calc
    _ ≤ ∑ _ ∈ range h, r := card_biUnion_le.trans (sum_le_sum fun _ _ => run_card _ _ _)
    _ = _ := by simp

theorem digits_allowed (pos : Bool) (r h : ℕ) : Allowed pos (digits r h) := by
  intro hpos i hi
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
  exact run_allowed pos le_rfl _ _ hpos _ hj

theorem high_digit {x : ℤ} {q b t : ℕ} (h₁ : 0 < b) (h₂ : t < b*q)
    (hd : run x b q ⊆ A) (hc : Covers A h b) :
    Rep A (h+1) (x+t) := by
  have ht : t / b < q := (Nat.div_lt_iff_lt_mul h₁).mpr (by rwa [mul_comm])
  have hv := Rep.cons (hd (run_mem ht)) (hc _ (Nat.mod_lt t h₁))
  rw [add_assoc,← Nat.cast_add,add_comm (b*(t/b)),Nat.mod_add_div] at hv
  exact hv

theorem digits_cover (hr : 0 < r) (h : ℕ) : Covers (digits r h) h (r^h) := by
  induction h with
  | zero =>
    intro i hi
    rw [pow_zero] at hi
    exact ⟨Fin.elim0,fun j => Fin.elim0 j,by simp [show i = 0 by omega]⟩
  | succ h ih =>
    intro i hi
    rw [pow_succ] at hi
    have he : digits r (h+1) = run 0 (r^h) r ∪ digits r h := by
      rw [digits,range_add_one,biUnion_insert,digits]
    rw [he,← zero_add (i:ℤ)]
    exact high_digit (pow_pos hr _) hi subset_union_left (ih.mono subset_union_right le_rfl)

end
end Postage
