import Conjectures.Erdos866Labels
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
An explicit finite form of iterated intersections. In a short interval
a positive-density set has a positive-density self-intersection for some
shift outside any specified set of at most four forbidden shifts.
-/
namespace E866
open Finset

def pull (S : Finset ℕ) (d : ℕ) := S.filter fun x => x+d ∈ S

theorem mem_pull {S : Finset ℕ} {x d : ℕ} :
    x ∈ pull S d ↔ x ∈ S ∧ x+d ∈ S := mem_filter

def next (C : ℕ) := 100*C^2

private def pairs (S : Finset ℕ) (d : ℕ) := (pull S d).image fun x => (x,x+d)

private theorem cover {S : Finset ℕ} {t : ℕ} (small : ∀ x ∈ S, ∀ y ∈ S, y < x+10*t)
    (bad : Finset ℕ) :
    S.card^2 ≤ 2 * ((bad.biUnion (pairs S)).card +
      ((range (10*t) \ bad).biUnion (pairs S)).card) := by
  let M := (bad.biUnion (pairs S)) ∪ ((range (10*t) \ bad).biUnion (pairs S))
  have ok (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) (h : a ≤ b) : (a,b) ∈ M := by
    have ht := small a ha b hb
    have hh : (a,b) ∈ pairs S (b-a) := by
      exact mem_image.mpr ⟨a, mem_pull.mpr ⟨ha, by rwa [Nat.add_sub_of_le h]⟩,
        Prod.ext rfl (Nat.add_sub_of_le h)⟩
    by_cases hd : b-a ∈ bad
    · exact mem_union_left _ (mem_biUnion.mpr ⟨_,hd,hh⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨mem_range.mpr (by omega),hd⟩,hh⟩)
  have sub : S ×ˢ S ⊆ M ∪ M.image Prod.swap := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    rcases le_total a b with h|h
    · exact mem_union_left _ (ok a ha b hb h)
    exact mem_union_right _ (mem_image.mpr ⟨(b,a),ok b hb a ha h,rfl⟩)
  have h1 := (card_le_card sub).trans (card_union_le M (M.image Prod.swap))
  rw [card_product] at h1
  have h2 : (M.image Prod.swap).card ≤ M.card := card_image_le
  have h3 : M.card ≤ (bad.biUnion (pairs S)).card +
      ((range (10*t) \ bad).biUnion (pairs S)).card := card_union_le _ _
  rw [sq]
  omega

theorem shift {S : Finset ℕ} {t C : ℕ} (ht : 0 < t) (hh : next C ≤ t)
    (small : ∀ x ∈ S, ∀ y ∈ S, y < x+10*t)
    (hu : S.card ≤ t) (hl : t ≤ C*S.card) (bad : Finset ℕ) (hb : bad.card ≤ 4) :
    ∃ d, d ∉ bad ∧ t ≤ next C * (pull S d).card := by
  by_contra! h
  let G := range (10*t) \ bad
  have ha : (bad.biUnion (pairs S)).card ≤ 4*t := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ bad, t := by
        refine sum_le_sum (fun d _ => ?_)
        exact card_image_le.trans ((card_filter_le _ _).trans hu)
      _ ≤ _ := by rw [sum_const, smul_eq_mul]; gcongr
  have hg : next C * (G.biUnion (pairs S)).card ≤ (10*t)*t := by
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    calc
      _ ≤ ∑ _ ∈ G, t := by
        refine sum_le_sum (fun d hd => ?_)
        exact (Nat.mul_le_mul_left _ card_image_le).trans (h d (mem_sdiff.mp hd).2).le
      _ ≤ _ := by
        have hG : G.card ≤ 10*t := (card_le_card sdiff_subset).trans (card_range _).le
        rw [sum_const,smul_eq_mul]
        gcongr
  have hu' : next C * (bad.biUnion (pairs S)).card ≤ t*(4*t) := Nat.mul_le_mul hh ha
  have hcover := Nat.mul_le_mul_left (next C) (cover small bad)
  have hd := Nat.pow_le_pow_left hl 2
  rw [mul_pow] at hd
  unfold next at hg hu' hcover
  unfold G at hg
  nlinarith [Nat.mul_pos ht ht]

end E866
