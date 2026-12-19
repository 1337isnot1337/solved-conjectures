import Conjectures.Asides.Xkcd2529Switch
import Conjectures.Asides.Xkcd2529Growth

/-! # How much can a switch change a pattern count?

Only a bounded number of starts touch the edited slots. In the intervening
stretch the summands shift by two, so their differences telescope.
-/

namespace MarbleWalk
noncomputable section
open Finset
open scoped Classical

def bit (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem bit_true {p : Prop} (h : p) : bit p = 1 := ite_eq_left h
@[simp] theorem bit_false {p : Prop} (h : ¬p) : bit p = 0 := ite_eq_right h

theorem bit_nonneg (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> norm_num
theorem bit_le (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> norm_num

theorem bit_and (p q : Prop) : bit (p ∧ q) = bit p * bit q := by
  unfold bit
  by_cases hp : p <;> simp [hp]

theorem bit_sum {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ x ∈ s, bit (p x)) = (s.filter p).card := by
  rw [← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : p x <;> simp [hx]

namespace Slots

def scan (w : Path) (f : Bool) (p q : ℕ) := ∑ r ∈ range q, bit (occurs w f (p+r))

theorem scan_nonneg (w : Path) (f : Bool) (p q : ℕ) : 0 ≤ scan w f p q :=
  sum_nonneg fun _ _ => bit_nonneg _

theorem scan_le (w : Path) (f : Bool) (p q : ℕ) : scan w f p q ≤ q := by
  calc
    _ ≤ ∑ _ ∈ range q, (1:ℝ) := sum_le_sum fun _ _ => bit_le _
    _ = _ := by simp

private def nearby (i m : ℕ) := Icc (i-20) (i+20) ∪ Icc (m-20) (m+20)

private theorem nearby_card (i m p q : ℕ) :
    ((range q).filter fun r => p+r ∈ nearby i m).card ≤ 82 := by
  have h : (nearby i m).card ≤ 82 := by
    refine (card_union_le _ _).trans ?_
    rw [Nat.card_Icc,Nat.card_Icc]
    omega
  apply le_trans _ h
  exact card_le_card_of_injOn (p+·) (fun _ hr => (mem_filter.mp hr).2)
    (fun _ _ _ _ e => Nat.add_left_cancel e)

private def flux (g : ℕ → ℝ) (i m t : ℕ) : ℝ :=
  if i+16 ≤ t ∧ t+18 ≤ m then g t + g (t+1) else 0

private theorem flux_bounds {g : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j ∧ g j ≤ 1) (i m t : ℕ) :
    0 ≤ flux g i m t ∧ flux g i m t ≤ 2 := by
  unfold flux
  split
  · constructor <;> linarith [hg t,hg (t+1)]
  · norm_num

private theorem residual {i m : ℕ} {w v : Path} (h : Switch i m w v)
    (f : Bool) (t : ℕ) :
    let a := fun j => bit (occurs w f j)
    let b := fun j => bit (occurs v f j)
    |a t - b t - (flux b i m (t+1) - flux b i m t)| ≤ 3 * bit (t ∈ nearby i m) := by
  intro a b
  by_cases ht : t ∈ nearby i m
  · rw [bit_true ht, mul_one, abs_le]
    have hb (j : ℕ) : 0 ≤ b j ∧ b j ≤ 1 := ⟨bit_nonneg _,bit_le _⟩
    have ha : 0 ≤ a t ∧ a t ≤ 1 := ⟨bit_nonneg _,bit_le _⟩
    constructor <;> linarith [hb t,flux_bounds hb i m t,flux_bounds hb i m (t+1)]
  rw [bit_false ht, mul_zero]
  simp only [nearby,mem_union,mem_Icc] at ht
  have hs : size f ≤ 18 := by cases f <;> decide
  by_cases hm : i+16 ≤ t ∧ t+18 ≤ m
  · have he : a t = b (t+2) := congrArg bit (propext (occurs_same (h.middle hm.1 (by omega))))
    rw [he,flux,flux,ite_eq_left (by omega),ite_eq_left hm]
    rw [show b (t+2) - b t - (b (t+1) + b (t+1+1) - (b t + b (t+1))) = 0 by ring,abs_zero]
  · have e : piece w t (size f) = piece v t (size f) := by
      rcases (show t+size f ≤ i ∨ m+18 ≤ t by omega) with e | e
      · exact h.before e
      · exact h.after e
    have he : a t = b t := congrArg bit (propext (occurs_same e))
    rw [he,flux,flux,ite_eq_right (by omega),ite_eq_right hm,sub_self,sub_self,sub_self,abs_zero]

theorem Switch.scan_bound {i m : ℕ} {w v : Path} (h : Switch i m w v)
    (f : Bool) (p q : ℕ) : |scan w f p q - scan v f p q| ≤ 250 := by
  let a := fun j => bit (occurs w f j)
  let b := fun j => bit (occurs v f j)
  let u := fun r => flux b i m (p+r)
  let e := fun r => a (p+r) - b (p+r) - (u (r+1)-u r)
  have hr : |∑ r ∈ range q, e r| ≤ 3 * (((range q).filter
      (fun r => p+r ∈ nearby i m)).card : ℝ) := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    rw [← bit_sum, mul_sum]
    apply sum_le_sum
    intro r _
    simpa only [e,u,a,b,add_assoc] using residual h f (p+r)
  have hc : (((range q).filter (fun r => p+r ∈ nearby i m)).card : ℝ) ≤ 82 :=
    by exact_mod_cast nearby_card i m p q
  have hu (r : ℕ) : 0 ≤ u r ∧ u r ≤ 2 := flux_bounds
    (g := b) (fun _ => ⟨bit_nonneg _,bit_le _⟩) i m (p+r)
  have he : ∑ r ∈ range q, e r = scan w f p q - scan v f p q - (u q - u 0) := by
    unfold e
    rw [sum_sub_distrib,sum_sub_distrib,sum_range_sub]
    rfl
  rw [he,abs_le] at hr
  rw [abs_le]
  constructor <;> linarith [hu 0,hu q]

end Slots
end
end MarbleWalk
