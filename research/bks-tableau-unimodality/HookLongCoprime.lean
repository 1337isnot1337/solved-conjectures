import HookQuadratic

/-!
# Many pairs have no common factor

It suffices to exclude multiples of two and of odd integers at
least three. The odd-denominator estimate telescopes over ℕ.
-/

namespace HookAudit.Long
open Finset

def multiples (M h : ℕ) := (Icc 1 M).filter (fun x => h ∣ x)
def both (M h : ℕ) := multiples M h ×ˢ multiples M h

def pairs (t : ℕ) :=
  ((Ioc t (4*t)) ×ˢ (Ioc t (4*t))).filter fun x => Nat.Coprime x.1 x.2

theorem multiples_le (M : ℕ) {h : ℕ} (pos : 0 < h) :
    h*(multiples M h).card ≤ M := by
  have c : (multiples M h).card ≤ (Icc 1 (M/h)).card := by
    apply card_le_card_of_injOn (fun j => j/h)
    · intro j m
      obtain ⟨v,d⟩ := mem_filter.mp m
      have ⟨a,b⟩ := mem_Icc.mp v
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd a d) pos,Nat.div_le_div_right b⟩
    intro j hj k hk e
    change j/h = k/h at e
    have l := Nat.mul_div_cancel' (mem_filter.mp hj).2
    have r := Nat.mul_div_cancel' (mem_filter.mp hk).2
    rw [e,r] at l
    exact l.symm
  rw [Nat.card_Icc,Nat.add_sub_cancel] at c
  exact (Nat.mul_le_mul_left _ c).trans (Nat.mul_div_le _ _)

theorem both_le (M : ℕ) {h : ℕ} (pos : 0 < h) :
    h^2*(both M h).card ≤ M^2 := by
  rw [both,card_product,← sq,← mul_pow]
  exact Nat.pow_le_pow_left (multiples_le _ pos) _

theorem odds_le (M k : ℕ) :
    4*(k+1)*(∑ j ∈ range k, (both M (2*j+3)).card) ≤ k*M^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have l := both_le M (show 0 < 2*k+3 by omega)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k+1 by omega)
    nlinarith only [Nat.mul_le_mul_left (k+2) ih,l,Nat.zero_le (both M (2*k+3)).card]

def excluded (M : ℕ) :=
  both M 2 ∪ (range M).biUnion fun j => both M (2*j+3)

theorem excluded_le (M : ℕ) : 2*(excluded M).card ≤ M^2 := by
  have h : 4*(∑ j ∈ range M, (both M (2*j+3)).card) ≤ M^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < M+1 by omega)
    nlinarith only [odds_le M M,Nat.zero_le (M^2)]
  have small := both_le M (show 0 < 2 by decide)
  have u := card_biUnion_le (s := range M) (t := fun j => both M (2*j+3))
  unfold excluded
  refine (Nat.mul_le_mul_left _ (card_union_le _ _)).trans ?_
  norm_num at small
  omega

theorem noncoprime {x y M : ℕ} (a : 1 ≤ x) (b : x ≤ M) (c : 1 ≤ y) (d : y ≤ M)
    (bad : ¬Nat.Coprime x y) : (x,y) ∈ excluded M := by
  let g := x.gcd y
  have l : g ∣ x := Nat.gcd_dvd_left _ _
  have r : g ∣ y := Nat.gcd_dvd_right _ _
  have no : g ≠ 1 := bad
  have pos : 0 < g := Nat.gcd_pos_of_pos_left _ a
  have high := (Nat.le_of_dvd a l).trans b
  have ok (h : ℕ) (v : h ∣ g) : (x,y) ∈ both M h :=
    mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨a,b⟩,v.trans l⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨c,d⟩,v.trans r⟩⟩
  by_cases even : 2 ∣ g
  · exact mem_union.mpr (Or.inl (ok _ even))
  refine mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨(g-3)/2,mem_range.mpr (by omega),?_⟩))
  rw [show 2*((g-3)/2)+3 = g by omega]
  exact ok _ (dvd_refl _)

theorem pairs_many (t : ℕ) : t*t ≤ (pairs t).card := by
  let U := (Ioc t (4*t)) ×ˢ (Ioc t (4*t))
  have h : U ⊆ pairs t ∪ excluded (4*t) := by
    intro x m
    by_cases cop : Nat.Coprime x.1 x.2
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨m,cop⟩))
    obtain ⟨a,b⟩ := mem_product.mp m
    obtain ⟨l,r⟩ := mem_Ioc.mp a
    obtain ⟨s,u⟩ := mem_Ioc.mp b
    exact mem_union.mpr (Or.inr (noncoprime (by omega) r (by omega) u cop))
  have c := (card_le_card h).trans (card_union_le _ _)
  rw [show U.card = (4*t-t)*(4*t-t) by simp [U,Nat.card_Ioc],
    show 4*t-t = 3*t by omega] at c
  nlinarith only [c,excluded_le (4*t)]

end HookAudit.Long
